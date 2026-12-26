import QuinaryLead

/-! A shorter quinary entrance, with two arbitrary nonnegative parameters. -/
namespace QuinaryEntrance
open Coded RunShell QuinaryLead QuinaryOrbit
set_option maxHeartbeats 1500000

def early (n k : Nat) := (row 0).num 5 n k

theorem path (n k t : Nat) (h : t ≤ 23) :
    iterate hb (early n k) t = (row t).num 5 n k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_sum,ih (by omega)]
    have z := valid ⟨t,h⟩
    exact step hb z.1 z.2 n k

theorem arrival (n k : Nat) : iterate hb (early n k) 23 = start n k :=
  path n k 23 (by decide)

theorem families (n k : Nat) : Lychrel hb (early n k) := by
  refine ⟨(numeral hb (valid 0).1 n k).1,?_⟩
  intro t
  by_cases h : t < 23
  · rw [path n k t (by omega)]
    exact (numeral hb (valid ⟨t,h⟩).1 n k).2.2.1
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [iterate_sum,arrival]
    exact (QuinaryOrbit.families _ _).2 _

theorem small : Lychrel hb short := by
  rw [← equal]
  exact families 0 0

/-- The first 23 steps on either branch need not yet be on the recurring part. -/
theorem necessary (n m k l t s : Nat)
    (eq : iterate hb (early n k) t = iterate hb (early m l) s) :
    n=m ∧ 22*k+5*t=22*l+5*s := by
  apply (collision n m k l t s).mp
  rw [← arrival,← arrival,← iterate_sum,← iterate_sum,Nat.add_comm 23 t,
    Nat.add_comm 23 s,iterate_sum,iterate_sum hb (early m l),eq]

def offset (D : Nat) (j : Fin 5) : Fin 10 :=
  ⟨2*j.val + (D+1)%2, by omega⟩

def param (D n : Nat) (j : Fin 5) := (D-(1611+1452*n+2*j.val))/2
def seed (D n : Nat) (j : Fin 5) :=
  iterate hb (early n (param D n j)) (stopAt (offset D j)).val

theorem many (D n : Nat) (j : Fin 5) (fits : 1611+1452*n+2*j.val ≤ D) :
    Lychrel hb (seed D n j) ∧ (digits hb (seed D n j)).length = D := by
  let i := stopAt (offset D j)
  have eq : seed D n j = (row i.val).num 5 n (param D n j) :=
    path _ _ _ (Nat.le_of_lt i.isLt)
  refine ⟨⟨eq.symm ▸ (numeral hb (valid i).1 n (param D n j)).1,?_⟩,?_⟩
  · intro t
    unfold seed
    rw [← iterate_sum]
    exact (families _ _).2 _
  · rw [eq,(numeral hb (valid i).1 n _).2.1,width]
    have z := sizes (offset D j)
    change 2*(row i.val).edge.w + 2*(row i.val).bridge.w + (row i.val).core.w =
      1611+(offset D j).val ∧ (row i.val).loop.w = 726 ∧ (row i.val).pad.w = 1 at z
    rw [z.1,z.2.1,z.2.2]
    simp only [param,offset]
    omega

theorem distinct (D n m : Nat) (j r : Fin 5) (t s : Nat)
    (x : 1611+1452*n+2*j.val ≤ D) (y : 1611+1452*m+2*r.val ≤ D)
    (eq : iterate hb (seed D n j) t = iterate hb (seed D m r) s) : n=m ∧ j=r := by
  unfold seed at eq
  rw [← iterate_sum, ← iterate_sum] at eq
  have z := necessary _ _ _ _ _ _ eq
  refine ⟨z.1, Fin.ext ?_⟩
  simp only [param] at z
  omega

#print axioms small
#print axioms many
#print axioms distinct

end QuinaryEntrance
