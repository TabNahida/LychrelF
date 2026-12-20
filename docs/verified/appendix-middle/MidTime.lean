import MidCheck
import EarlyStream

/-! Equivalence of the count at the stated time and the indicated
short list of growth/visit plans, for arbitrary positive inputs. -/
namespace FourPhase.Middle
open Orbit Ordinary Early

def Bound (n t r : Nat) (A : List Plan) :=
    cap (view n) t ≤ r ∧ (Even (view n) → audit (view n) t r A = true)

theorem even_start {n : Nat} (e : hit n = 1) : Even (view n) := by
  unfold Even view Triple.read
  rw [symmetric e]
  dsimp
  omega

theorem exact_plan {n t r : Nat} {A : List Plan} (p : 0 < n) (l : t ≤ 10)
    (b : Bound n t r A)
    (enough : A.all (fun w => decide (w.length=t ∧ count w=r)) = true) :
    visits n t = r+1 ↔ hit n = 1 ∧ permits n A := by
  have hb := Nat.le_trans (upper checked p l) b.1
  have m : hit n ≤ 1 := by unfold hit; split <;> decide
  unfold Early.visits
  constructor
  · intro e
    have a : hit n = 1 := by omega
    exact ⟨a,enumerated checked p l (b.2 (even_start a)) (by omega)⟩
  · rintro ⟨e,w,u,v⟩
    obtain ⟨a,c⟩ := of_decide_eq_true (List.all_eq_true.mp enough w u)
    have h := contributes v
    rw [c,a] at h
    omega

theorem plans {n : Nat} (p : 0 < n) :
    (visits n 5 = 5 ↔ hit n = 1 ∧ permits n v5) ∧
    (visits n 7 = 6 ↔ hit n = 1 ∧ permits n v6) ∧
    (visits n 9 = 7 ↔ hit n = 1 ∧ permits n v7) ∧
    (visits n 10 = 8 ↔ hit n = 1 ∧ permits n v8) := by
  have row := checked_row checked (state p)
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true row.1.1
  have f (e : Even (view n)) :
      (audit (view n) 5 4 v5 = true ∧ audit (view n) 7 5 v6 = true) ∧
      (audit (view n) 9 6 v7 = true ∧ audit (view n) 10 7 v8 = true) := by
    have g := row.2
    simp only [Tests,e,ite_true,Bool.and_eq_true] at g
    exact g
  exact ⟨exact_plan (r:=4) p (by decide) ⟨a,fun e => (f e).1.1⟩ (by decide),
         exact_plan (r:=5) p (by decide) ⟨b,fun e => (f e).1.2⟩ (by decide),
         exact_plan (r:=6) p (by decide) ⟨c,fun e => (f e).2.1⟩ (by decide),
         exact_plan (r:=7) p (by decide) ⟨d,fun e => (f e).2.2⟩ (by decide)⟩

#print axioms FourPhase.Middle.exact_plan
#print axioms FourPhase.Middle.plans
end FourPhase.Middle
