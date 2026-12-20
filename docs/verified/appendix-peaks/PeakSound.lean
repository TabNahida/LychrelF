import PeakBytes
import DecimalWeights

/-! A table leaf covers both possible inner carries. A match on the
observed pairs can be a false positive, which is safe because the
question is how early the desired number of visits can occur. -/
namespace FourPhase.Prefix.Peaks
open Orbit Numeric

def cost (x : Nat) : Nat → Nat
  | 0 => 53
  | j+1 => lane x j

def Cheaper (x y : Nat) := ∀ i, i ≤ 12 → cost x i ≤ cost y i

theorem child {x y : Nat} (ok : below x y = true) : Cheaper y x := by
  intro i hi
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => exact down ok (by omega : i < 12)

theorem charged {p r : Nat} {b : Bool} (ok : paid p (advance r b) = true)
    {j : Nat} (lo : 0 < j) (hi : j ≤ 12) :
    cost r (j-b.toNat) ≤ cost p j + 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lo)
  have u := plus ok (by omega : i < 12)
  cases b with
  | false => exact u
  | true =>
    change lane (256*r+53) i ≤ lane p i + 1 at u
    change cost r (i+1-1) ≤ lane p i + 1
    rw [Nat.add_sub_cancel]
    cases i with
    | zero => rw [lane] at u; rw [cost]; omega
    | succ i =>
      rw [lane,show (256*r+53)/256=r by omega] at u
      exact u

theorem observe (n j k i : Nat) (t : Tree) (m : Bool) (hp : hit (next n) = 1 → m=true) :
    ∃ b : Bool, hit (next n) ≤ b.toNat ∧
      move k t (low (q n) j k + carry (dec n) j)
        (big (y (next n)) j (k+i)) (10^(k+i)) m =
      advance (read t (seg (q (next n)) j k)) b := by
  induction k generalizing j m t with
  | zero =>
    refine ⟨m,?_,by rw [move,seg,read]⟩
    by_cases a : hit (next n) = 1
    · rw [a,hp a]; exact Nat.le_refl _
    have v : hit (next n) = 0 := by
      by_cases r : next n = Ordinary.rev 10 (next n)
      · exact False.elim (a (ite_eq_left r))
      · exact ite_eq_right r
    rw [v]; exact Nat.zero_le _
  | succ k ih =>
    have a : q n j + carry (dec n) j = 10*carry (dec n) (j+1)+x (next n) j := column n j
    have d : x (next n) j < 10 := small _ _
    have e := take_digit (next n) j (k+i)
    rw [low,seg,read_go,move]
    rw [show (q n j+10*low (q n) (j+1) k+carry (dec n) j)%10=x (next n) j by omega,
        show (q n j+10*low (q n) (j+1) k+carry (dec n) j)/10=
          low (q n) (j+1) k+carry (dec n) (j+1) by omega,
        show k+1+i=k+i+1 by omega,Nat.pow_succ,Nat.mul_div_cancel _ (by decide),e.1,e.2]
    apply ih
    intro he
    rw [match_digit _ _ he,beq_self_eq_true,Bool.and_true]
    exact hp he

theorem projected {n : Nat} (pos : 0 < n) (root : Tree) (k : Nat) :
    ∃ b : Bool, hit (next n) ≤ b.toNat ∧
      target root k (low (q n) 0 k) (big (q n) 0 k + h n k) =
      advance (read root (seg (q (next n)) 0 k)) b := by
  have e := high_word pos k
  unfold target
  dsimp only
  rw [e.2,e.1]
  exact observe n 0 k (δ n) root true (fun _ => rfl)

variable {root t : Tree} {d n m : Nat} {u₀ l₀ r₀ : Nat} {f : Nat → Tree}

theorem split_node {p : Nat} (ok : scan root (d+1) (.fork p f) u₀ l₀ r₀ = true)
    (n j : Nat) :
    Cheaper (f (q n j)).cap p ∧
      scan root d (f (q n j)) (u₀+1) (l₀+10^u₀*q n j) (10*r₀+q n j) = true := by
  rw [scan] at ok
  have a := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (inside n j))
  exact ⟨child a.1,a.2⟩

theorem under (ok : scan root d t u₀ l₀ r₀ = true) (n j k : Nat) :
    Cheaper (read t (seg (q n) j k)) t.cap := by
  induction d generalizing t u₀ l₀ r₀ k j with
  | zero =>
    cases t with
    | leaf => rw [leaf_read]; exact fun _ _ => Nat.le_refl _
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf => rw [leaf_read]; exact fun _ _ => Nat.le_refl _
    | fork p f =>
      cases k with
      | zero => exact fun _ _ => Nat.le_refl _
      | succ k =>
        obtain ⟨u,v⟩ := split_node ok n j
        rw [seg,read]
        exact fun i hi => Nat.le_trans (ih v (j+1) k i hi) (u i hi)

theorem refine (ok : scan root d t u₀ l₀ r₀ = true) (n j k r : Nat) :
    Cheaper (read t (seg (q n) j (k+r))) (read t (seg (q n) j k)) := by
  induction d generalizing t u₀ l₀ r₀ j k with
  | zero =>
    cases t with
    | leaf => rw [leaf_read,leaf_read]; exact fun _ _ => Nat.le_refl _
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf => rw [leaf_read,leaf_read]; exact fun _ _ => Nat.le_refl _
    | fork p f =>
      cases k with
      | zero => exact under ok n j _
      | succ k =>
        rw [Nat.succ_add,seg,seg,read,read]
        exact ih (split_node ok n j).2 (j+1) k

#print axioms FourPhase.Prefix.Peaks.charged
#print axioms FourPhase.Prefix.Peaks.projected
#print axioms FourPhase.Prefix.Peaks.refine
end FourPhase.Prefix.Peaks
