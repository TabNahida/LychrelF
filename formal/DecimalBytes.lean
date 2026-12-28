/-!
Two four-byte kernels for decimal reverse-and-add. One byte stores one
opposite sum in 0..18. The word is little-endian. In both statements
x, y, z, t are the column totals including the true incoming carries.

This file verifies the arithmetic, separately from GPU indexing, memory,
scheduling and host-side transcript checks.
-/
namespace DecimalBytes

def pack (a b c d : Nat) := a + 256*(b + 256*(c + 256*d))

-- Split a 32-bit mask into bytes. Use ordinary natural arithmetic
-- between explicit reductions modulo 2^32.
theorem decompose (x m : Nat) :
    x &&& m = pack ((x%256) &&& (m%256)) ((x/256%256) &&& (m/256%256))
     ((x/65536%256) &&& (m/65536%256)) ((x/16777216) &&& (m/16777216)) := by
  have base (a b : Nat) : a &&& b = ((a%256) &&& (b%256)) + 256*((a/256) &&& (b/256)) := by
    have u := @Nat.and_mod_two_pow a b 8
    have v := @Nat.and_div_two_pow a b 8
    change (a &&& b)%256 = _ at u
    change (a &&& b)/256 = _ at v
    rw [← u,← v,Nat.mod_add_div]
  conv => lhs; rw [base x m, base (x/256) (m/256), base (x/256/256) (m/256/256)]
  simp only [Nat.div_div_eq_div_mul]
  rfl

theorem extract {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (m : Nat) :
    pack a b c d &&& m = pack (a &&& m%256) (b &&& m/256%256)
    (c &&& m/65536%256) (d &&& m/16777216) := by
  rw [decompose]
  have aux (v w : Nat) (h : v < 256) : (v+256*w)/256 = w := by omega
  have u : pack a b c d /256 = b+256*(c+256*d) := aux _ _ ha
  have v : pack a b c d /65536 = c+256*d := by
    rw [show 65536 = 256*256 by decide,← Nat.div_div_eq_div_mul,u]
    exact aux _ _ hb
  have w : pack a b c d /16777216 = d := by
    rw [show 16777216 = 65536*256 by decide,← Nat.div_div_eq_div_mul,v]
    exact aux _ _ hc
  rw [w,v,u,show (c+256*d)%256=c by omega,show (b+256*(c+256*d))%256=b by omega,
      show pack a b c d%256=a by unfold pack; omega]

theorem low {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    pack a b c d &&& 0x0f0f0f0f = pack (a%16) (b%16) (c%16) (d%16) := by
  rw [extract ha hb hc]
  change pack (a &&& 2^4-1) (b &&& 2^4-1) (c &&& 2^4-1) (d &&& 2^4-1) = _
  simp only [Nat.and_two_pow_sub_one_eq_mod]


theorem high_byte (x : Nat) : x &&& 128 = x/128%2*128 := by
  have u := @Nat.and_mod_two_pow x 128 7
  have v := @Nat.and_div_two_pow x 128 7
  change (x &&& 128)%128 = _ &&& 0 at u
  change (x &&& 128)/128 = x/128 &&& 1 at v
  rw [Nat.and_one_is_mod] at v
  simp only [Nat.and_zero] at u
  omega

theorem high {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    pack a b c d / 128 &&& 0x01010101 = pack (a/128%2) (b/128%2) (c/128%2) (d/128%2) := by
  have e := @Nat.and_div_two_pow (pack a b c d) 0x80808080 7
  change (_ &&& 0x80808080) / 128 = pack a b c d /128 &&& 0x01010101 at e
  rw [← e, extract ha hb hc]
  change pack (a &&& 128) (b &&& 128) (c &&& 128) (d &&& 128) / 128 = _
  simp only [high_byte,pack]
  omega
-- Adding 246 forces a byte carry at total 10. The sign bit tells
-- which low nibbles still need correction.
def bcd (x e : Nat) :=
  let z := (x + 0xf6f6f6f6 + e) % 4294967296
  ((z &&& 0x0f0f0f0f) + ((z / 128 &&& 0x01010101) * 10)) &&& 0x0f0f0f0f

def recover (z : Nat) := (z%16 + z/128%2 * 10)%16

theorem recovery (a b c d : Nat) (ha : a < 256) (hb : b < 256)
    (hc : c < 256) :
    let z := pack a b c d
    ((z &&& 0x0f0f0f0f) + ((z / 128 &&& 0x01010101) * 10)) &&& 0x0f0f0f0f =
      pack (recover a) (recover b) (recover c) (recover d) := by
  dsimp
  rw [low ha hb hc,high ha hb hc]
  let f := fun t : Nat => t%16+t/128%2*10
  have u : pack (a%16) (b%16) (c%16) (d%16) +
      pack (a/128%2) (b/128%2) (c/128%2) (d/128%2)*10 =
      pack (f a) (f b) (f c) (f d) := by
    unfold pack f
    omega
  have bound (x : Nat) : f x < 256 := by unfold f; omega
  rw [u,low (bound a) (bound b) (bound c)]
  rfl

def raw (t : Nat) := (t+246)%256

theorem one {t : Nat} (ht : t ≤ 19) :
    t+246 = raw t + 256*(t/10) ∧ recover (raw t) = t%10 ∧ t/10 ≤ 1 := by
  unfold recover raw
  by_cases h : t < 10
  · have u : (t+246)%256 = t+246 := by omega
    rw [u]; omega
  · have u : (t+246)%256 = t-10 := by omega
    rw [u]; omega

theorem decimal (a b c d e : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hd : d ≤ 18) (he : e ≤ 1) :
    let x := a+e
    let y := b+x/10
    let z := c+y/10
    let t := d+z/10
    bcd (pack a b c d) e = pack (x%10) (y%10) (z%10) (t%10) := by
  intro x y z t
  obtain ⟨ax,dx,cx⟩ := one (t:=x) (by unfold x; omega)
  obtain ⟨ay,dy,cy⟩ := one (t:=y) (by unfold y; omega)
  obtain ⟨az,dz,cz⟩ := one (t:=z) (by unfold z; omega)
  obtain ⟨at',dt,ct⟩ := one (t:=t) (by unfold t; omega)
  have limit (w : Nat) : raw w < 256 := Nat.mod_lt _ (by decide)
  have full : pack a b c d + 0xf6f6f6f6 + e =
      pack (raw x) (raw y) (raw z) (raw t) + 4294967296*(t/10) := by
    unfold pack
    omega
  have lt : pack (raw x) (raw y) (raw z) (raw t) < 4294967296 := by
    unfold pack
    have := limit x
    have := limit y
    have := limit z
    have := limit t
    omega
  unfold bcd
  rw [full,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  exact (recovery _ _ _ _ (limit x) (limit y) (limit z)).trans (by rw [dx,dy,dz,dt])

theorem carry (a b c d e : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hd : d ≤ 18) (he : e ≤ 1) :
    let x := a+e
    let y := b+x/10
    let z := c+y/10
    let t := d+z/10
    t/10 = if 0x09090909 < pack a b c d + e then 1 else 0 := by
  unfold pack
  intro x y z t
  have hx : x ≤ 19 := by unfold x; omega
  have hy : y ≤ 19 := by unfold y; omega
  have hz : z ≤ 19 := by unfold z; omega
  split <;> omega

theorem propagate {w e : Nat} (ne : w ≠ 0x09090909) (he : e ≤ 1) :
    0x09090909 < w+e ↔ 0x09090909 < w := by omega

-- The full-digit path uses bit seven as a test, then sends that bit
-- into the next byte on each pass. "enters" is a wrapping left shift.
def enters (m : Nat) := (2*m)%4294967296

def update (w m : Nat) := (w + 0x76767676 + enters m) &&& 0x80808080

theorem shift (a b c d : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    enters (pack a b c d * 128) = pack 0 a b c := by
  unfold enters pack
  omega

theorem detect (t : Nat) (ht : t ≤ 19) : (t+118) &&& 128 = t/10*128 := by
  rw [high_byte,Nat.mod_eq_of_lt (show (t+118)/128 < 2 by omega)]
  by_cases h : t < 10 <;> omega

theorem iterate (a b c d e : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hd : d ≤ 18) (he : e ≤ 1)
    (p q r s : Nat) (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1) :
    update (pack a b c d + e) (pack p q r s * 128) =
    pack ((a+e)/10) ((b+p)/10) ((c+q)/10) ((d+r)/10) * 128 := by
  have u : pack a b c d + e + 0x76767676 + pack 0 p q r =
      pack (a+e+118) (b+p+118) (c+q+118) (d+r+118) := by unfold pack; omega
  unfold update
  rw [shift p q r s hp hq hr,u, extract (by omega) (by omega) (by omega)]
  change pack ((a+e+118) &&& 128) ((b+p+118) &&& 128)
     ((c+q+118) &&& 128) ((d+r+118) &&& 128) = _
  rw [detect _ (by omega), detect _ (by omega), detect _ (by omega), detect _ (by omega)]
  unfold pack
  omega

def literal (w e : Nat) :=
  let u := update (w+e)
  let h := u (u (u (u 0)))
  w + enters h + e - 10 * (h / 128)

theorem direct (a b c d e : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18) (hd : d ≤ 18) (he : e ≤ 1) :
    let x := a+e
    let y := b+x/10
    let z := c+y/10
    let t := d+z/10
    literal (pack a b c d) e = pack (x%10) (y%10) (z%10) (t%10) := by
  intro x y z t
  have step := iterate a b c d e ha hb hc hd he
  have hx : x/10 ≤ 1 := by unfold x; omega
  have hy : y/10 ≤ 1 := by unfold y; omega
  have hz : z/10 ≤ 1 := by unfold z; omega
  have start : update (pack a b c d + e) 0 =
        pack (x/10) (b/10) (c/10) (d/10)*128 :=
    step 0 0 0 0 (by decide) (by decide) (by decide)
  unfold literal
  dsimp
  rw [start, step _ _ _ _ hx (by omega) (by omega),
      step _ _ _ _ hx hy (by omega),
      step _ _ _ _ hx hy hz, shift _ _ _ _ hx hy hz]
  unfold pack
  omega

#print axioms direct
#print axioms decimal
#print axioms carry
#print axioms propagate
end DecimalBytes
