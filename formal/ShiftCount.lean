import ShiftHalf

/-! Exact counting in every power-of-two base. The state records the
number of halves, the number with zero outer gap, and the earlier
totals, most recent first. -/
namespace Shift
open PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {k m n : Nat} {P Q T : Strip → Prop}

def Indexed (P : Strip → Prop) (m : Nat) :=
  ∃ f : Fin m → Strip, (∀ i, P (f i)) ∧ Function.Injective f ∧ ∀ x, P x → ∃ i, f i=x

theorem singleton (eq : ∀ x, P x ↔ x=tip 0) : Indexed P 1 := by
  refine ⟨fun _ => tip 0,fun i => (eq _).mpr rfl,fun i j _ => Fin.ext (by omega),?_⟩
  intro x p
  exact ⟨⟨0,by decide⟩,((eq _).mp p).symm⟩

theorem combine (x : Indexed P m) (y : Indexed Q n)
    (l r : Strip → Strip) (il : Function.Injective l) (ir : Function.Injective r)
    (diff : ∀ a b, P a → Q b → l a ≠ r b)
    (split : ∀ u, T u ↔ (∃ a, P a ∧ l a=u) ∨ (∃ b, Q b ∧ r b=u)) :
    Indexed T (m+n) := by
  obtain ⟨f,v,i,d⟩ := x
  obtain ⟨g,w,j,e⟩ := y
  let u := fun t : Fin (m+n) =>
    if h : t.val<m then l (f ⟨t.val,h⟩) else r (g ⟨t.val-m,by omega⟩)
  refine ⟨u,?_,?_,?_⟩
  · intro t
    apply (split _).mpr
    unfold u
    split
    · exact Or.inl ⟨_,v _,rfl⟩
    · exact Or.inr ⟨_,w _,rfl⟩
  · intro a b eq
    unfold u at eq
    split at eq <;> split at eq
    · have e := congrArg Fin.val (i (il eq))
      exact Fin.ext e
    · exact False.elim (diff _ _ (v _) (w _) eq)
    · exact False.elim (diff _ _ (v _) (w _) eq.symm)
    · have z := congrArg Fin.val (j (ir eq))
      change a.val-m=b.val-m at z
      exact Fin.ext (by omega)
  · intro a h
    rcases (split a).mp h with ⟨c,q,rfl⟩|⟨c,q,rfl⟩
    · obtain ⟨i,rfl⟩ := d c q
      exact ⟨⟨i.val,by omega⟩,by simp [u,i.isLt]⟩
    · obtain ⟨i,rfl⟩ := e c q
      exact ⟨⟨m+i.val,by omega⟩,by simp [u,show ¬m+i.val<m by omega]⟩

def fits (k n : Nat) (s : Strip) := cost k s ≤ n
def bare (k n : Nat) (s : Strip) := fits k n s ∧ s.gap=0

def gapUp : Strip → Strip
  | tip g => tip (g+1)
  | add g h s => add (g+1) h s

def highUp : Strip → Strip
  | tip g => tip g
  | add g h s => add g (h+1) s

theorem byGap (x : Indexed (fits k n) m) {p : Nat} (y : Indexed (bare k (n+1)) p) :
    Indexed (fits k (n+1)) (m+p) := by
  apply combine x y gapUp id
  · intro a b e; cases a <;> cases b <;> simp_all [gapUp]
  · exact fun _ _ e => e
  · intro a b _ h e
    have j := h.2
    rw [← show gapUp a=b from e] at j
    cases a <;> simp [gap,gapUp] at j
  intro s
  constructor
  · intro h
    cases s with
    | tip g =>
      cases g with
      | zero => exact Or.inr ⟨_,⟨h,rfl⟩,rfl⟩
      | succ g => exact Or.inl ⟨tip g,by simp_all [fits,cost],rfl⟩
    | add g d s =>
      cases g with
      | zero => exact Or.inr ⟨_,⟨h,rfl⟩,rfl⟩
      | succ g => exact Or.inl ⟨add g d s,by simp [fits,cost] at *; omega,rfl⟩
  · rintro (⟨a,p,rfl⟩|⟨a,p,rfl⟩)
    · cases a <;> simp [fits,cost,gapUp] at * <;> omega
    · exact p.1

theorem byHigh (x : Indexed (bare k n) m) {p : Nat} (ok : k+3 ≤ n+1)
    (y : Indexed (fits k (n+1-(k+3))) p) :
    Indexed (bare k (n+1)) (m+p) := by
  apply combine x y highUp (add 0 0)
  · intro a b e; cases a <;> cases b <;> simp_all [highUp]
  · intro a b e; exact (add.inj e).2.2
  · intro a b _ _; cases a <;> simp [highUp]
  intro s
  constructor
  · intro h
    cases s with
    | tip g => exact Or.inl ⟨tip g,by simp_all [bare,fits,cost,gap],rfl⟩
    | add g d s =>
      have e : g=0 := h.2
      subst g
      cases d with
      | zero => exact Or.inr ⟨s,by simp [bare,fits,cost] at *; omega,rfl⟩
      | succ d => exact Or.inl ⟨add 0 d s,by simp [bare,fits,cost,gap] at *; omega,rfl⟩
  · rintro (⟨a,p,rfl⟩|⟨a,p,rfl⟩)
    · cases a <;> simp [bare,fits,cost,gap,highUp] at * <;> omega
    · simp [bare,fits,cost,gap] at *; omega

def totals (k : Nat) : Nat → Nat × Nat × List Nat
  | 0 => (1,1,[])
  | n+1 =>
    let u := totals k n
    let d := u.2.1 + (u.2.2[k+1]?).getD 0
    (u.1+d,d,u.1::u.2.2)

def amount (k n : Nat) := (totals k n).1
def zeroGap (k n : Nat) := (totals k n).2.1

theorem past (k n j : Nat) : ((totals k n).2.2[j]?).getD 0 =
    if j < n then amount k (n-1-j) else 0 := by
  induction n generalizing j with
  | zero => simp [totals]
  | succ n ih =>
    cases j with
    | zero => simp [totals,amount]
    | succ j =>
      simp only [totals,List.getElem?_cons_succ,ih,Nat.succ_lt_succ_iff]
      rw [show n+1-1-(j+1)=n-1-j by omega]

theorem recursion (k n : Nat) :
    amount k (n+1)=amount k n+zeroGap k (n+1) ∧
    zeroGap k (n+1)=zeroGap k n+
      (if k+3≤n+1 then amount k (n+1-(k+3)) else 0) := by
  constructor
  · rfl
  · simp only [zeroGap,totals,past]
    rw [show n-1-(k+1)=n+1-(k+3) by omega]
    split <;> split <;> omega

theorem counts (k n : Nat) :
    Indexed (fits k n) (amount k n) ∧ Indexed (bare k n) (zeroGap k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      constructor <;> apply singleton <;> intro x <;> cases x <;>
        simp [bare,fits,cost,gap] <;> omega
    | succ n =>
      obtain ⟨a,d⟩ := ih n (by omega)
      obtain ⟨u,w⟩ := recursion k n
      have c : Indexed (bare k (n+1)) (zeroGap k (n+1)) := by
        rw [w]
        split
        · rename_i h
          exact byHigh d h (ih _ (by omega)).1
        · rw [Nat.add_zero]
          have small : zeroGap k n=1 := by
            clear a d u w
            -- Below the first inner pair the empty outer gap is unique.
            have flat (j : Nat) (h : j<k+3) : zeroGap k j=1 := by
              induction j with
              | zero => rfl
              | succ j h' => rw [(recursion k j).2,ite_eq_right (by omega),Nat.add_zero,h' (by omega)]
            exact flat n (by omega)
          rw [small]
          apply singleton
          intro x
          cases x <;> simp [bare,fits,cost,gap] <;> omega
      rw [u]
      exact ⟨byGap a c,c⟩

end Shift
