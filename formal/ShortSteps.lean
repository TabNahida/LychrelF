import SixSteps

/-! Positive first-hit decisions for the three- and four-digit inputs. -/
namespace ShortSteps
open Ordinary PowerBases PowerAncestors EvenEntrance VanLandingham Mersenne SixSteps
variable {b d n u v w p q t : Nat}

/-- Whenever n arrives, its positive-time path through the target is clear. -/
def safeToA (b n : Nat) : Prop :=
  ∀ t, orbit b n t = read b (start b) → clearPath b n t

theorem transfer {xs ys : List Nat} (hb : 1 < b) (ok : canonical b xs) (valid : canonical b ys)
    (sum : read b xs + read b xs.reverse = read b ys) (diff : ys ≠ ys.reverse)
    (later : safeToA b (read b ys)) : safeToA b (read b xs) := by
  have eq : read b xs + rev b (read b xs) = read b ys := by rw [reverse hb ok,sum]
  rintro (_|t) hit
  · intro i hi le; omega
  rw [shift,eq] at hit
  exact prepend eq (fun h => diff (flip hb valid h)) (later t hit)

theorem immediate {xs ys : List Nat} (hb : 1 < b) (ok : canonical b xs) (valid : canonical b ys)
    (sum : read b xs + read b xs.reverse = read b ys) (pal : ys.reverse = ys) :
    First b (read b xs) 1 := by
  refine ⟨by decide,?_,by omega⟩
  rw [orbit,orbit,reverse hb ok,sum,reverse hb valid,pal]

local macro "digits_eq" : tactic =>
  `(tactic| (simp [PowerBases.read]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul]
             grind))

theorem top_safe (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p,q])
    (s0 : u+q = 2*d+1) (s1 : v+p = 2*d-1) (s2 : w = 2*d) :
    safeToA b (read b [u,v,w,p,q]) := by
  let next := [1,0,2*d,2*d-1,2*d,0]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  refine transfer hb ok valid ?_ (by simp [next]) ?_
  · calc
      _ = (u+q)*(b^4+1)+(v+p)*(b^3+b)+2*w*b^2 := by simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,s2,base]
        clear s0 s1 s2
        digits_eq
  · intro t hit
    exact (SixSteps.clear_iff hb valid hit).mpr (Or.inl (by omega))

theorem lower_safe (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p,q])
    (s0 : u+q = d) (s1 : v+p = 3*d) (s2 : w = 2*d) :
    safeToA b (read b [u,v,w,p,q]) := by
  let next := [d+1,d,2*d,d-1,d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  refine transfer hb ok valid ?_ (by simp [next]) (top_safe hb base valid (by omega) (by omega) rfl)
  calc
    _ = (u+q)*(b^4+1)+(v+p)*(b^3+b)+2*w*b^2 := by simp [PowerBases.read]; grind
    _ = read b next := by
      unfold next
      rw [s0,s1,s2,base]
      clear s0 s1 s2
      digits_eq

theorem four_mid (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p])
    (s0 : u+p = 2*d) (s1 : v+w = 4*d) : safeToA b (read b [u,v,w,p]) := by
  let next := [1,0,2*d,2*d-1,2*d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  refine transfer hb ok valid ?_ (by simp [next]; omega) (top_safe hb base valid (by omega) (by omega) rfl)
  calc
    _ = (u+p)*(b^3+1)+(v+w)*(b^2+b) := by simp [PowerBases.read]; grind
    _ = read b next := by
      unfold next
      rw [s0,s1,base]
      clear s0 s1
      digits_eq

theorem four_high (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p])
    (s0 : u+p = 3*d) (s1 : v+w = 4*d) : safeToA b (read b [u,v,w,p]) := by
  let next := [1,d,2*d,2*d,d-1]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  refine transfer hb ok valid ?_ (by simp [next]; omega)
    (lower_safe hb base valid (by omega) (by omega) rfl)
  calc
    _ = (u+p)*(b^3+1)+(v+w)*(b^2+b) := by simp [PowerBases.read]; grind
    _ = read b next := by
      unfold next
      rw [s0,s1,base]
      clear s0 s1
      digits_eq

theorem four_low (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p])
    (s0 : u+p = d) (s1 : v+w = 2*d) : First b (read b [u,v,w,p]) 1 := by
  let next := [d,2*d,2*d,d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  refine immediate hb ok valid ?_ rfl
  calc
    _ = (u+p)*(b^3+1)+(v+w)*(b^2+b) := by simp [PowerBases.read]; grind
    _ = read b next := by
      unfold next
      rw [s0,s1,base]
      clear s0 s1
      digits_eq

theorem three_low (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w])
    (s0 : u+w = 2*d) (s1 : v = d) : First b (read b [u,v,w]) 1 := by
  let next := [2*d,2*d,2*d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  refine immediate hb ok valid ?_ rfl
  calc
    _ = (u+w)*(b^2+1)+2*v*b := by simp [PowerBases.read]; grind
    _ = read b next := by
      unfold next
      rw [s0,s1,base]
      clear s0 s1
      digits_eq

theorem three_high (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w])
    (s0 : u+w = 4*d) (s1 : v = 2*d) :
    (b = 3 ∧ First b (read b [u,v,w]) 1) ∨
    (3 < b ∧ safeToA b (read b [u,v,w])) := by
  let next := [1,2*d,2*d,2*d-1]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have sum : read b [u,v,w] + read b [u,v,w].reverse = read b next := by
    calc
      _ = (u+w)*(b^2+1)+2*v*b := by simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,base]
        clear s0 s1
        digits_eq
  by_cases small : b = 3
  · exact Or.inl ⟨small,immediate hb ok valid sum (by simp [next]; omega)⟩
  exact Or.inr ⟨by omega,transfer hb ok valid sum (by simp [next]; omega)
    (four_mid hb base valid (by omega) (by omega))⟩

theorem decision (hb : 1 < b) (small : n < b^4) (meet : visitsA b n) :
    First b n 1 ∨ safeToA b n := by
  obtain ⟨⟨m,power⟩,forms⟩ := short_only hb small meet
  have base := split_base power
  rcases forms with ⟨u,v,w,ok,rfl,h|h⟩|⟨u,v,w,z,ok,rfl,h|h|h⟩
  · exact Or.inl (three_low hb base ok h.1 h.2)
  · rcases three_high hb base ok h.1 h.2 with early|safe
    · exact Or.inl early.2
    · exact Or.inr safe.2
  · exact Or.inl (four_low hb base ok h.1 h.2)
  · exact Or.inr (four_mid hb base ok h.1 h.2)
  · exact Or.inr (four_high hb base ok h.1 h.2)

theorem one_step (hb : 1 < b) (small : n < b^4) (hn : 0 < n)
    (hit : orbit b n t = read b (start b)) :
    clearPath b n t ↔ orbit b n 1 ≠ rev b (orbit b n 1) := by
  constructor
  · intro path
    apply path 1 (by decide)
    cases t with
    | zero =>
      have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
      have low : b^6 ≤ read b (start b) := leading valid
      have bound := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 4 ≤ 6)
      rw [orbit] at hit
      omega
    | succ t => omega
  · intro diff
    rcases decision hb small ⟨hn,t,hit⟩ with early|safe
    · exact False.elim (diff early.2.1)
    exact safe t hit

theorem survival (hb : 1 < b) (small : n < b^4) (meet : visitsA b n) :
    VanLandingham.Lychrel b n ↔
      orbit b n 1 ≠ rev b (orbit b n 1) ∧ Coded.Lychrel hb (read b (start b)) := by
  obtain ⟨hn,t,hit⟩ := meet
  rw [continue_iff hb hn hit,one_step hb small hn hit]

#print axioms ShortSteps.three_low
#print axioms ShortSteps.three_high
#print axioms ShortSteps.four_low
#print axioms ShortSteps.four_mid
#print axioms ShortSteps.four_high
#print axioms ShortSteps.one_step
#print axioms ShortSteps.survival

end ShortSteps
