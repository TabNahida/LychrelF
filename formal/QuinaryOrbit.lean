import QuinaryCycle

/-! Quinary returns with two independent parameters. -/
namespace QuinaryOrbit
open Coded RunShell QuinaryCycle
set_option maxHeartbeats 1200000

theorem hb : 1 < 5 := by decide
def slot (t : Nat) : Fin 22 := ⟨t%22, Nat.mod_lt _ (by decide)⟩
def start (n k : Nat) := (phase 0).num 5 n k

theorem trajectory (n k t : Nat) :
    iterate hb (start n k) t = (phase (slot t)).num 5 n (k+5*(t/22)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have next : slot (t+1) = slot t+1 := by
      apply Fin.ext
      change (t+1)%22 = (t%22+1)%22
      omega
    have index : k+5*(t/22)+jump (slot t) = k+5*((t+1)/22) := by
      change k+5*(t/22)+(if t%22 = 21 then 5 else 0) = _
      split <;> omega
    rw [iterate_sum,ih]
    change add hb _ = _
    rw [step hb (valid _).1 (valid _).2.1, index, next]

theorem families (n k : Nat) : Lychrel hb (start n k) := by
  refine ⟨(numeral hb (valid 0).1 n k).1,?_⟩
  intro t
  rw [trajectory]
  exact (numeral hb (valid _).1 _ _).2.2.1

theorem returns (n k : Nat) : iterate hb (start n k) 22 = start n (k+5) := by
  rw [trajectory]; rfl

theorem marker (n k t : Nat) : iterate hb (start n k) t % 25 = 15 ↔ t%22 = 0 := by
  rw [trajectory,Frame.num,Frame.slice]
  obtain ⟨le,eq⟩ := (valid (slot t)).2.2
  exact (congrArg (· = 15) (last_digits le 5 _)).to_iff.trans eq

theorem collision (n m k l t s : Nat) :
    iterate hb (start n k) t = iterate hb (start m l) s ↔ n=m ∧ 22*k+5*t=22*l+5*s := by
  constructor
  · intro eq
    have meet : iterate hb (start n k) (t+21*t) = iterate hb (start m l) (s+21*t) := by
      rw [iterate_sum,iterate_sum hb (start m l),eq]
    have u : (t+21*t)%22 = 0 := by omega
    have v : (s+21*t)%22 = 0 := (marker _ _ _).mp (by rw [← meet,marker];exact u)
    have a : slot (t+21*t) = 0 := Fin.ext u
    have d : slot (s+21*t) = 0 := Fin.ext v
    rw [trajectory,trajectory,a,d] at meet
    have h := RunShell.read hb (valid 0).1 readable _ _ _ _ meet
    exact ⟨h.1, by omega⟩
  · rintro ⟨rfl,e⟩
    have a : slot t = slot s := by
      apply Fin.ext
      change t%22 = s%22
      omega
    rw [trajectory,trajectory,a,show k+5*(t/22) = l+5*(s/22) by omega]

def offset (D : Nat) (j : Fin 5) : Fin 10 :=
  ⟨2*j.val + D%2, by omega⟩

def param (D n : Nat) (j : Fin 5) := (D-(1622+1452*n+2*j.val))/2
def seed (D n : Nat) (j : Fin 5) :=
  iterate hb (start n (param D n j)) (halt (offset D j)).val

theorem many (D n : Nat) (j : Fin 5) (fits : 1622+1452*n+2*j.val ≤ D) :
    Lychrel hb (seed D n j) ∧ (digits hb (seed D n j)).length = D := by
  let i := halt (offset D j)
  have eq : seed D n j = (phase i).num 5 n (param D n j) := by
    change iterate hb _ i.val = _
    rw [trajectory,show slot i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
        Nat.div_eq_of_lt i.isLt,Nat.mul_zero,Nat.add_zero]
  refine ⟨⟨eq.symm ▸ (numeral hb (valid i).1 n (param D n j)).1,?_⟩,?_⟩
  · intro t
    unfold seed
    rw [← iterate_sum]
    exact (families _ _).2 _
  · rw [eq,(numeral hb (valid i).1 n _).2.1,width]
    have z := sizes (offset D j)
    change 2*(phase i).edge.w + 2*(phase i).bridge.w + (phase i).core.w =
      1622+(offset D j).val ∧ (phase i).loop.w = 726 ∧ (phase i).pad.w = 1 at z
    rw [z.1,z.2.1,z.2.2]
    simp only [param,offset]
    omega

theorem distinct (D n m : Nat) (j r : Fin 5) (t s : Nat)
    (x : 1622+1452*n+2*j.val ≤ D) (y : 1622+1452*m+2*r.val ≤ D)
    (eq : iterate hb (seed D n j) t = iterate hb (seed D m r) s) : n=m ∧ j=r := by
  unfold seed at eq
  rw [← iterate_sum, ← iterate_sum,collision] at eq
  refine ⟨eq.1, Fin.ext ?_⟩
  simp only [param] at eq
  omega

#print axioms families
#print axioms collision
#print axioms many
#print axioms distinct

end QuinaryOrbit
