import SixSteps

/-!
Arbitrarily late first palindromes among five-digit ancestors of A.
Variables x, y, z encode (outside sum + 1, 2*b - inside sum, center + 1).
Both nonpalindromic stretches double this triple at every addition.
-/
namespace FiveDelay
open Ordinary PowerBases PowerAncestors EvenEntrance VanLandingham SixSteps
variable {b n x y z i j k m h t u v w p q : Nat}

def state (b n x y z : Nat) : Prop :=
  ∃ u v w p q, canonical b [u,v,w,p,q] ∧ n = read b [u,v,w,p,q] ∧
    u+q+1 = x ∧ v+p+y = 2*b ∧ w+1 = z

theorem bounds (hb : 1 < b) (s : state b n x y z) :
    b^4 ≤ n ∧ n < b^5 ∧ 2 ≤ x ∧ 2 ≤ y ∧ 1 ≤ z ∧ z ≤ b := by
  obtain ⟨u,v,w,p,q,ok,rfl,hx,hy,hz⟩ := s
  refine ⟨leading ok,(bound hb ok.1).1,?_⟩
  simp [canonical,allowed] at ok
  omega

theorem value (hb : 1 < b) (s : state b n x y z) :
    n + rev b n = (x-1)*(b^4+1)+(2*b-y)*(b^3+b)+2*(z-1)*b^2 := by
  obtain ⟨u,v,w,p,q,ok,rfl,hx,hy,hz⟩ := s
  rw [reverse hb ok,show x-1=u+q by omega,show 2*b-y=v+p by omega,show z-1=w by omega]
  simp [PowerBases.read]
  grind

local macro "digits_eq" : tactic =>
  `(tactic| (simp [PowerBases.read]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             grind))

theorem doubling (hb : 1 < b) (s : state b n x y z)
    (hx : x < b) (hy : y ≤ b) (hz : 2*z ≤ b) :
    let next := n + rev b n
    next ≠ rev b next ∧ state b next (2*x) (2*y) (2*z) := by
  have lim := bounds hb s
  let ds := [x,b-y,2*z-1,b-y,x-1]
  have ok : canonical b ds := by simp [ds,canonical,allowed]; omega
  have eq : n + rev b n = read b ds := by
    rw [value hb s]
    unfold ds
    digits_eq
  dsimp only
  rw [eq]
  refine ⟨fun pal => ?_,⟨_,_,_,_,_,ok,rfl,by omega,by omega,by omega⟩⟩
  have bad := flip hb ok pal
  simp [ds] at bad
  omega

theorem stretch (hb : 1 < b) (s : state b n x y z)
    (hx : x*2^k < b) (hy : y*2^k ≤ 2*b) (hz : z*2^k ≤ b) :
    clearPath b n k ∧ state b (orbit b n k) (x*2^k) (y*2^k) (z*2^k) := by
  induction k generalizing x y z n with
  | zero =>
    exact ⟨by intro i hi le; omega,by simpa [orbit] using s⟩
  | succ k ih =>
    simp only [Nat.pow_succ,← Nat.mul_assoc] at hx hy hz ⊢
    have xle := Nat.le_mul_of_pos_right x (Nat.two_pow_pos k)
    have yle := Nat.le_mul_of_pos_right y (Nat.two_pow_pos k)
    have zle := Nat.le_mul_of_pos_right z (Nat.two_pow_pos k)
    obtain ⟨diff,next⟩ := doubling hb s (by omega) (by omega) (by omega)
    have scale (a : Nat) : (2*a)*2^k = (a*2^k)*2 := by ac_rfl
    obtain ⟨clear,eq⟩ := ih next (by rw [scale]; omega) (by rw [scale]; omega) (by rw [scale]; omega)
    rw [shift,← scale,← scale,← scale]
    exact ⟨prepend rfl diff clear,eq⟩

theorem turn (hb : 1 < b) (s : state b n x y z)
    (hx : x < b) (hy : y ≤ b) (hz : b < 2*z) :
    let next := n + rev b n
    next ≠ rev b next ∧ state b next (2*x) (2*y-1) (2*z-b) := by
  have lim := bounds hb s
  let ds := [x,b-y+1,2*z-b-1,b-y,x-1]
  have ok : canonical b ds := by simp [ds,canonical,allowed]; omega
  have eq : n + rev b n = read b ds := by
    rw [value hb s]
    unfold ds
    digits_eq
  dsimp only
  rw [eq]
  refine ⟨fun pal => ?_,⟨_,_,_,_,_,ok,rfl,by omega,by omega,by omega⟩⟩
  have bad := flip hb ok pal
  simp [ds] at bad

theorem mirror (hb : 1 < b) (s : state b n x y z)
    (hx : x ≤ b) (hy : b < y) (hz : 2*z ≤ b+1) :
    let next := n + rev b n
    next = rev b next ∧ state b next (2*x-1) (2*y-2*b) (2*z-1) := by
  have lim := bounds hb s
  have le : y ≤ 2*b := by obtain ⟨_,_,_,_,_,_,_,_,hy,_⟩ := s; omega
  let ds := [x-1,2*b-y,2*z-2,2*b-y,x-1]
  have ok : canonical b ds := by simp [ds,canonical,allowed]; omega
  have eq : n + rev b n = read b ds := by
    rw [value hb s]
    unfold ds
    digits_eq
  dsimp only
  rw [eq]
  exact ⟨by rw [reverse hb ok]; rfl,⟨_,_,_,_,_,ok,rfl,by omega,by omega,by omega⟩⟩

/-- A last width increase gives the six-digit row A(x). -/
theorem exit_chain (hb : 1 < b) (s : state b n (b+x) (x+2) b)
    (pos : 0 < x) (le : x+2 ≤ b) (size : b+1 = 2*((x+1)*2^k)) :
    clearPath b n (k+3) ∧ orbit b n (k+3) = read b (start b) := by
  let ds := [1,x,b-x-1,b-1,b-x-1,x-1]
  have ok : canonical b ds := by simp [ds,canonical,allowed]; omega
  have eq : n + rev b n = read b ds := by
    rw [value hb s]
    unfold ds
    digits_eq
  have hit : orbit b (read b ds) (k+2) = read b (start b) :=
    Mersenne.chain_hit (d:=b/2) hb (by omega) ok pos (by omega) (by omega) (by omega) (by omega)
  have safe := (SixSteps.clear_iff hb ok hit).mpr (Or.inl (by omega))
  have diff : read b ds ≠ rev b (read b ds) := by
    intro pal
    have bad := flip hb ok pal
    simp [ds] at bad
    omega
  exact ⟨prepend eq diff safe,by rw [shift,eq]; exact hit⟩

theorem join_clear (hb : 1 < b) (a : clearPath b n i) (c : clearPath b (orbit b n i) j) :
    clearPath b n (i+j) := by
  intro u hu le
  by_cases early : u ≤ i
  · exact a u hu early
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ u)
  rw [append_at hb (rfl : orbit b n i = _)]
  exact c _ (by omega) (by omega)

theorem arrive (hb : 1 < b) (s : state b (orbit b n i) x y z)
    (safe : clearPath b n i) (hx : x ≤ b) (hy : b < y) (hz : 2*z ≤ b+1) :
    First b n (i+1) ∧ state b (orbit b n (i+1)) (2*x-1) (2*y-2*b) (2*z-1) := by
  obtain ⟨pal,st⟩ := mirror hb s hx hy hz
  exact ⟨⟨by omega,pal,fun j hj le => safe _ hj (by omega)⟩,st⟩

/-- Write h = 2^k, so that b = (2h-1)(8h²+1). -/
def radix (h : Nat) := (2*h-1)*(8*h^2+1)

def input (b h : Nat) := read b [1,b+1-8*h,8*h-3,b-1,0]

theorem scale (pos : 0 < h) (base : b = radix h) :
    1 < b ∧ h ≤ h^2 ∧ h^2 ≤ h^3 ∧ b+8*h^2+1 = 16*h^3+2*h := by
  have u := Nat.pow_le_pow_right pos (by decide : 1 ≤ 2)
  rw [Nat.pow_one] at u
  have v := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
  have eq : b+8*h^2+1 = 16*h^3+2*h := by
    rw [base,radix]
    have : 2*h-1+1 = 2*h := by omega
    grind
  exact ⟨by omega,u,v,eq⟩

theorem initial (pos : 0 < h) (base : b = radix h) :
    state b (input b h) 2 (8*h) (8*h-2) ∧ input b h ≠ rev b (input b h) := by
  obtain ⟨hb,u,v,eq⟩ := scale pos base
  have ok : canonical b [1,b+1-8*h,8*h-3,b-1,0] := by simp [canonical,allowed]; omega
  refine ⟨⟨_,_,_,_,_,ok,rfl,rfl,by omega,by omega⟩,?_⟩
  intro pal
  have bad := flip hb ok pal
  simp at bad

/-- First stretch, a carry from the center, then the first palindrome. -/
theorem first (power : h = 2^k) (base : b = radix h) (s : state b n 2 (8*h) (8*h-2)) :
    First b n (2*k+2) ∧
    state b (orbit b n (2*k+2)) (8*h^2-1) (16*h^2-4*h) (8*h^2-4*h+1) := by
  have pos : 0 < h := power.symm ▸ Nat.two_pow_pos k
  obtain ⟨hb,u,v,eq⟩ := scale pos base
  have sq : 2^(2*k) = h^2 := by rw [power,Nat.mul_comm 2 k,Nat.pow_mul]
  have y : (8*h)*2^(2*k) = 8*h^3 := by rw [sq]; grind
  have z : (8*h-2)*2^(2*k)+2*h^2 = 8*h^3 := by
    rw [sq]
    have : 8*h-2+2 = 8*h := by omega
    grind
  obtain ⟨path,row⟩ := stretch (k:=2*k) hb s (by omega) (by omega) (by omega)
  obtain ⟨diff,next⟩ := turn hb row (by omega) (by omega) (by omega)
  have clear : clearPath b n (2*k+1) := by
    apply join_clear hb path
    intro i hi le
    rw [show i=1 by omega]
    exact diff
  change state b (orbit b n (2*k+1)) _ _ _ at next
  obtain ⟨pal,st⟩ := arrive hb next clear (by omega) (by omega) (by omega)
  obtain ⟨_,_,_,_,_,ok,e,hx,hy,hz⟩ := st
  exact ⟨pal,⟨_,_,_,_,_,ok,e,by omega,by omega,by omega⟩⟩

/-- Second stretch starts at the first palindrome. -/
theorem second (power : h = 2^k) (base : b = radix h)
    (s : state b n (8*h^2-1) (16*h^2-4*h) (8*h^2-4*h+1)) :
    First b n (k+1) ∧
    state b (orbit b n (k+1)) (b+(8*h^2-4*h)) (8*h^2-4*h+2) b := by
  have pos : 0 < h := power.symm ▸ Nat.two_pow_pos k
  obtain ⟨hb,u,v,eq⟩ := scale pos base
  have x : (8*h^2-1)*2^k+h = 8*h^3 := by
    rw [← power]
    have : 8*h^2-1+1 = 8*h^2 := by omega
    grind
  have y : (16*h^2-4*h)*2^k+4*h^2 = 16*h^3 := by
    rw [← power]
    have : 16*h^2-4*h+4*h = 16*h^2 := by omega
    grind
  have z : (8*h^2-4*h+1)*2^k+4*h^2 = 8*h^3+h := by
    rw [← power]
    have : 8*h^2-4*h+4*h = 8*h^2 := by omega
    grind
  obtain ⟨path,row⟩ := stretch (k:=k) hb s (by omega) (by omega) (by omega)
  obtain ⟨pal,st⟩ := arrive hb row path (by omega) (by omega) (by omega)
  obtain ⟨_,_,_,_,_,ok,e,hx,hy,hz⟩ := st
  exact ⟨pal,⟨_,_,_,_,_,ok,e,by omega,by omega,by omega⟩⟩

/-- Valid for every split of the two reflected sums. The orbit
continues through both palindromes, reaching A after 4*k+6 steps. -/
theorem timing (power : h = 2^k) (base : b = radix h) (s : state b n 2 (8*h) (8*h-2)) :
    First b n (2*k+2) ∧ orbit b n (2*k+2) < b^5 ∧
    First b (orbit b n (2*k+2)) (k+1) ∧
    clearPath b (orbit b n (3*k+3)) (k+3) ∧
    orbit b n (4*k+6) = read b (start b) := by
  have pos : 0 < h := power.symm ▸ Nat.two_pow_pos k
  obtain ⟨hb,u,v,eq⟩ := scale pos base
  obtain ⟨p1,s1⟩ := first power base s
  obtain ⟨p2,s2⟩ := second power base s1
  have size : b+1 = 2*((8*h^2-4*h+1)*2^k) := by
    rw [← power]
    have : 8*h^2-4*h+4*h = 8*h^2 := by omega
    grind
  rw [← append_at hb (rfl : orbit b n (2*k+2) = _),show 2*k+2+(k+1) = 3*k+3 by omega] at s2
  obtain ⟨path,hit⟩ := exit_chain hb s2 (by omega) (by omega) size
  rw [← append_at hb (rfl : orbit b n (3*k+3) = _),show 3*k+3+(k+3) = 4*k+6 by omega] at hit
  exact ⟨p1,(bounds hb s1).2.1,p2,path,hit⟩

/-- Complete list of the palindromes through the target, including time zero. -/
theorem two_hits (power : h = 2^k) (base : b = radix h) :
    let n := input b h
    b^4 ≤ n ∧ n < b^5 ∧ orbit b n (4*k+6) = read b (start b) ∧
    ∀ i ≤ 4*k+6, orbit b n i = rev b (orbit b n i) ↔ i = 2*k+2 ∨ i = 3*k+3 := by
  have pos : 0 < h := power.symm ▸ Nat.two_pow_pos k
  have hb := (scale pos base).1
  obtain ⟨s,diff⟩ := initial pos base
  obtain ⟨p1,_,p2,path,hit⟩ := timing power base s
  let n := input b h
  refine ⟨(bounds hb s).1,(bounds hb s).2.1,hit,?_⟩
  intro i le
  constructor
  · intro pal
    by_cases low : i ≤ 2*k+2
    · by_cases zero : i = 0
      · subst i; exact False.elim (diff pal)
      by_cases early : i < 2*k+2
      · exact False.elim (p1.2.2 i (by omega) early pal)
      omega
    by_cases mid : i ≤ 3*k+3
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*k+2 ≤ i)
      rw [append_at hb (rfl : orbit b n (2*k+2) = _)] at pal
      by_cases early : t < k+1
      · exact False.elim (p2.2.2 t (by omega) early pal)
      omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3*k+3 ≤ i)
    rw [append_at hb (rfl : orbit b n (3*k+3) = _)] at pal
    exact False.elim (path t (by omega) (by omega) pal)
  · rintro (rfl|rfl)
    · exact p1.2.1
    rw [show 3*k+3 = 2*k+2+(k+1) by omega,append_at hb (rfl : orbit b n (2*k+2) = _)]
    exact p2.2.1

theorem monotone (hb : 1 < b) (hn : 0 < n) (le : i ≤ j) :
    orbit b n i ≤ orbit b n j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases last : i=j+1
    · rw [last]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (increasing hb hn j).2)

/-- Within one base we realize *every* positive first-hit time through
2*k+2, always starting from a nonpalindromic five-digit ancestor. -/
theorem all_times (power : h = 2^k) (base : b = radix h) (pos : 0 < t) (le : t ≤ 2*k+2) :
    ∃ n, b^4 ≤ n ∧ n < b^5 ∧ n ≠ rev b n ∧
      First b n t ∧ orbit b n (t+2*k+4) = read b (start b) := by
  have hp : 0 < h := power.symm ▸ Nat.two_pow_pos k
  have hb := (scale hp base).1
  obtain ⟨s,diff⟩ := initial hp base
  obtain ⟨p1,lim,_,_,hit⟩ := timing power base s
  let n := input b h
  have low : b^4 ≤ n := (bounds hb s).1
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low
  let i := 2*k+2-t
  have eq : i+t = 2*k+2 := Nat.sub_add_cancel le
  have below : n ≤ orbit b n i := monotone hb hn (Nat.zero_le i)
  have upper := monotone hb hn (by omega : i ≤ 2*k+2)
  have join (j : Nat) := append_at hb (rfl : orbit b n i = _) j
  refine ⟨orbit b n i, Nat.le_trans low below,Nat.lt_of_le_of_lt upper lim,?_,⟨pos,?_,?_⟩,?_⟩
  · by_cases zero : i=0
    · rw [zero]; exact diff
    exact p1.2.2 i (by omega) (by omega)
  · rw [← join,eq]
    exact p1.2.1
  · intro j hj lt
    rw [← join]
    exact p1.2.2 _ (by omega) (by omega)
  · rw [← join,show i+(t+2*k+4) = 4*k+6 by omega]
    exact hit

theorem unbounded (M : Nat) :
    ∃ b, 1 < b ∧ ∀ t, 0 < t → t ≤ M →
      ∃ n, b^4 ≤ n ∧ n < b^5 ∧ n ≠ rev b n ∧ visitsA b n ∧ First b n t := by
  let h := 2^M
  let b := radix h
  have hb : 1 < b := (scale (Nat.two_pow_pos M) rfl).1
  refine ⟨b,hb,?_⟩
  intro t pos le
  obtain ⟨n,low,high,diff,pal,hit⟩ :=
    all_times (rfl : h = 2^M) (rfl : b = radix h) pos (by omega)
  exact ⟨n,low,high,diff,⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low,_,hit⟩,pal⟩

#print axioms FiveDelay.stretch
#print axioms FiveDelay.exit_chain
#print axioms FiveDelay.timing
#print axioms FiveDelay.two_hits
#print axioms FiveDelay.all_times
#print axioms FiveDelay.unbounded

end FiveDelay
