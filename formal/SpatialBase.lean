import GuardReference

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

/-- A period need not divide the length. We always use the full width. -/
def Period (x d : Nat) : Prop :=
  0 < d ∧ ∀ i, i+d < width hb x → pair hb x (i+d) = pair hb x i

def Digits (x d : Nat) : Prop :=
  0 < d ∧ ∀ i, i+d < width hb x → low hb x (i+d) = low hb x i

theorem mirror (x : Nat) (h : i<width hb x) :
    pair hb x (width hb x-1-i)=pair hb x i := by
  rw [pair,pair,Guard.mirror hb x (by omega),Guard.mirror hb x h,
    show width hb x-1-(width hb x-1-i)=i by omega,Nat.add_comm]

theorem Digits.sums (h : Digits hb x p) : Period hb x p := by
  refine ⟨h.1,fun i hi => ?_⟩
  have z := h.2 (width hb x-1-(i+p)) (by omega)
  rw [show width hb x-1-(i+p)+p=width hb x-1-i by omega] at z
  rw [pair,pair,h.2 i hi,Guard.mirror hb x hi,Guard.mirror hb x (by omega),z]

theorem Period.multiple (h : Period hb x p) (d : Nat)
    (fit : i+d*p < width hb x) : pair hb x (i+d*p)=pair hb x i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at fit ⊢
    rw [h.2 _ fit,ih (by omega)]

theorem Period.position (h : Period hb x p) (hi : i < width hb x) :
    pair hb x i=pair hb x (i%p) := by
  have z := Nat.mod_add_div i p
  rw [Nat.mul_comm] at z
  exact (show pair hb x i=pair hb x (i%p+i/p*p) by rw [z]).trans
    (Period.multiple hb h (i/p) (by omega))

def Neutral (x i : Nat) := ∀ j, j<i → pair hb x j=b-1

theorem bitL (x i : Nat) : lower hb x i ≤ 1 := Middle.bit_bound hb _ _
theorem bitH (x i : Nat) : upper hb x i ≤ 1 := Middle.bit_bound hb _ _

theorem car (x i : Nat) :
    lower hb x (i+1) = (pair hb x i + lower hb x i)/b := rfl

theorem Neutral.zero (h : Neutral hb x i) : lower hb x i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [car,h i (by omega),ih (fun j hj => h j (by omega)),Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)

/-- Two carry streams a period apart coalesce at the first sum other than
b-1. Before then the unshifted stream is zero. -/
theorem carries (h : Period hb x p) (fit : i+p≤width hb x) :
    lower hb x (i+p)=lower hb x i ∨
      (lower hb x p=1 ∧ lower hb x (i+p)=1 ∧ Neutral hb x i) := by
  induction i with
  | zero =>
    have a : lower hb x 0=0 := rfl
    have l := bitL hb x p
    simp only [Nat.zero_add,a]
    by_cases z : lower hb x p=0
    · exact Or.inl z
    exact Or.inr ⟨by omega,by omega,fun _ f => by omega⟩
  | succ i ih =>
    rw [show i.succ+p=i+p+1 by omega]
    rcases ih (by omega) with eq|⟨u,v,a⟩
    · left
      rw [car,car,h.2 i (by omega),eq]
    by_cases t : pair hb x i=b-1
    · right
      refine ⟨u,?_,?_⟩
      · rw [car,h.2 i (by omega),t,v,Nat.sub_add_cancel (by omega),Nat.div_self (by omega)]
      intro j hj
      by_cases k : j=i
      · exact k.symm ▸ t
      exact a j (by omega)
    left
    have m := Middle.low_column hb x i
    have n := Middle.low_column hb x (i+p)
    have d : low hb (next b x) i < b := Middle.small hb _ _
    have f : low hb (next b x) (i+p)<b := Middle.small hb _ _
    rw [h.2 i (by omega),v] at n
    rw [Neutral.zero hb a] at m
    rcases Middle.either hb (n:=x) (j:=i+1) with g|g <;>
      rcases Middle.either hb (n:=x) (j:=i+p+1) with l|l <;>
      rw [g] at m <;> rw [l] at n <;> simp only [Nat.mul_one,Nat.mul_zero] at m n <;> omega

end Spatial
