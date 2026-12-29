import OrbitLiteral

/-! A middle of known width enters the first image only through the sum
of its value and its reversal with leading zeros retained. -/
namespace CenterTransfer
open Coded RunCertificate Ordinary EndAgreement
variable {b w a c m : Nat}

def fill (b w a c m u : Nat) := (a*b^m+u)*b^w+c
def legal (b w a c : Nat) : Prop :=
  0 < w ∧ b^(w-1) ≤ a ∧ a < b^w ∧ c < b^w
def key (b d m u : Nat) := u+fixedReverse b d m u

/-- A single exterior gives one affine formula for every padded middle. -/
theorem affine (hb : 1 < b) (outside : legal b w a c)
    {d : Nat} (wide : m ≤ 2^d) :
    ∃ k, ∀ u, u < b^m → add hb (fill b w a c m u) = k + key b d m u*b^w := by
  obtain ⟨A,lA,vA⟩ := EndpointGrowth.fixed_width hb w a outside.2.2.1
  obtain ⟨B,lB,vB⟩ := EndpointGrowth.fixed_width hb w c outside.2.2.2
  let p : Pair b := ⟨A,B⟩
  have len : p.l.length = p.r.length := lA.trans lB.symm
  have head := leading hb A (by rw [lA]; exact outside.1) (by rw [lA,vA]; exact outside.2.1)
  have word (M : Word b) (h : M.length = m) :
      add hb (fill b w a c m (value M)) =
        (a+value B.reverse)*b^w*b^m + key b d m (value M)*b^w + c + value A.reverse := by
    have pos : 0 < lead (p.wrap M) := lead_append _ _ head
    have val : value (p.wrap M) = fill b w a c m (value M) := by
      rw [val_wrap _ _ len]
      simp only [p,fill,vA,lA,h,vB]
    rw [← val, add, (correct hb _ pos).2]
    change mirrorSum (p.wrap M) = _
    rw [sum_wrap _ _ len, key, fixed_correct hb wide M h]
    simp only [p,vA,vB,lA,h,mirrorSum]
  refine ⟨(a+value B.reverse)*b^w*b^m+c+value A.reverse, ?_⟩
  intro u small
  obtain ⟨U,lU,vU⟩ := EndpointGrowth.fixed_width hb m u small
  have f := word U lU
  rw [vU] at f
  omega

theorem firstImage (hb : 1 < b) (outside : legal b w a c)
    {d u v : Nat} (wide : m ≤ 2^d) (small : u < b^m) (other : v < b^m)
    (same : key b d m u = key b d m v) :
    add hb (fill b w a c m u) = add hb (fill b w a c m v) := by
  obtain ⟨_,f⟩ := affine hb outside wide
  rw [f u small,f v other,same]

/-- Transport a reference step with a known additive offset. -/
theorem shift (hb : 1 < b) (outside : legal b w a c)
    {d u v a' c' m' r : Nat} (wide : m ≤ 2^d) (small : u < b^m) (other : v < b^m)
    (ref : orbit b (fill b w a c m v) 1 = fill b w a' c' m' (r+key b d m v)) :
    orbit b (fill b w a c m u) 1 = fill b w a' c' m' (r+key b d m u) := by
  obtain ⟨_,f⟩ := affine hb outside wide
  rw [orbit_eq hb,iterate,iterate,f v other] at ref
  rw [orbit_eq hb,iterate,iterate,f u small]
  simp only [fill,Nat.add_mul] at ref ⊢
  omega

theorem injective {u v : Nat} (hb : 1 < b)
    (eq : fill b w a c m u = fill b w a c m v) : u = v := by
  have h := Nat.eq_of_mul_eq_mul_right
    (Nat.pow_pos (by omega : 0 < b) : 0 < b^w) (Nat.add_right_cancel eq)
  exact Nat.add_left_cancel h

theorem transfer (hb : 1 < b) (outside : legal b w a c)
    {d u v k : Nat} (wide : m ≤ 2^d) (small : u < b^m) (other : v < b^m)
    (same : key b d m u = key b d m v) (time : 0 < k) :
    orbit b (fill b w a c m u) k = orbit b (fill b w a c m v) k := by
  cases k with
  | zero => omega
  | succ t =>
    rw [orbit_eq hb,orbit_eq hb,iterate,iterate,firstImage hb outside wide small other same]

theorem later {x y i j t r s : Nat} (eq : orbit b x i = orbit b y j)
    (u : i+t = r) (v : j+t = s) : orbit b x r = orbit b y s := by
  rw [← u,← v]
  exact (OrbitLiteral.follow eq rfl).trans (OrbitLiteral.follow (b:=b)
    (x:=y) (n:=j) (t:=t) (y:=orbit b y j) rfl rfl).symm

theorem after {x y r t s : Nat} (h : orbit b x r = y) (j : r+t = s) :
    orbit b y t = orbit b x s := by
  rw [← j]
  exact (OrbitLiteral.follow h rfl).symm

/-- All four-place middles with a prescribed padded sum. -/
def Returns (w a c sig k seed : Nat) : Prop :=
  ∀ u, u < 10^4 → key 10 2 4 u = sig →
  let x := fill 10 w a c 4 u
  0 < x ∧ orbit 10 x k = orbit 10 seed 5 ∧
  Agree (by decide : 1 < 10) w x (orbit 10 x 53) ∧
  Agree (by decide : 1 < 10) w x (orbit 10 x 106)

theorem family {v sig k seed e f : Nat} (outside : legal 10 w a c)
    (small : v < 10^4 ∧ key 10 2 4 v = sig)
    (time : 0 < k ∧ k ≤ 5) (middle : e < 10^25 ∧ f < 10^46)
    (merge : orbit 10 (fill 10 w a c 4 v) k = orbit 10 seed 5)
    (one : orbit 10 seed (58-k) = fill 10 w a c 25 e)
    (two : orbit 10 seed (111-k) = fill 10 w a c 46 f) :
    Returns w a c sig k seed := by
  intro u hu h
  have same := transfer (by decide : 1 < 10) outside (d:=2) (by decide : 4 ≤ 2^2)
    hu small.1 (h.trans small.2.symm) time.1
  have join := same.trans merge
  have left := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 10)) outside.2.1
  have pos : 0 < fill 10 w a c 4 u :=
    Nat.add_pos_left (Nat.mul_pos (Nat.add_pos_left
      (Nat.mul_pos left (by decide)) _) (Nat.pow_pos (by decide))) _
  have f1 := later (t:=53-k) (r:=53) (s:=58-k) join (by omega) (by omega)
  have f2 := later (t:=106-k) (r:=106) (s:=111-k) join (by omega) (by omega)
  exact ⟨pos,join, common _ outside ⟨hu,middle.1⟩ rfl (f1.trans one).symm,
    common _ outside ⟨hu,middle.2⟩ rfl (f2.trans two).symm⟩

def decimal4 (i j k l : Nat) := 1000*i + 100*j + 10*k + l

theorem four {i j k l : Nat} (hi : i < 10) (hj : j < 10) (hk : k < 10) (hl : l < 10) :
    decimal4 i j k l < 10^4 ∧
    key 10 2 4 (decimal4 i j k l) = 1001*(i+l)+110*(j+k) := by
  let x : Word 10 := [⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩]
  have rev := fixed_correct (by decide : 1 < 10) (by decide : 4 ≤ 2^2) x rfl
  have val : value x = decimal4 i j k l := by
    simp [decimal4,x,value,fromLow]
    omega
  rw [val] at rev
  rw [key,rev]
  simp [decimal4,x,value,fromLow]
  omega

theorem unique {q r p t : Nat} (hr : r ≤ 18) (ht : t ≤ 18)
    (same : 1001*q+110*r = 1001*p+110*t) : q=p ∧ r=t := by
  omega

end CenterTransfer
