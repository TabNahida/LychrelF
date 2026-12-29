import CrowdRows

/-! Counting distinct images of single columns and rectangles. -/
namespace DecimalCrowds
open scoped Classical
variable {p q : Nat → Prop} {t n r m k : Nat}

theorem acc_eq {f g : Nat → Nat} (h : ∀ i, i<n → f i = g i) :
    acc n f = acc n g :=
  Nat.le_antisymm (acc_le fun i u => Nat.le_of_eq (h i u)) (acc_le fun i u => Nat.le_of_eq (h i u).symm)

theorem mark_le {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases e : P
  · rw [yes (h e)]; exact unit _
  rw [no e]
  omega

theorem limit (n) (p : Nat → Prop) : tally n p ≤ n := by
  have h := segment p (show 0 ≤ n by omega)
  rwa [empty,Nat.add_zero,Nat.zero_add] at h

theorem blank (h : ∀ i, i<n → ¬ p i) : tally n p = 0 := by
  rw [away (a:=0) (by omega) (fun i _ hi => h i hi),empty]

theorem single (h : k < n) : tally n (fun j => k=j) = 1 := by
  rw [away (a:=k+1) (by omega) (fun i lo _ => by omega),addone,
    blank (fun i hi => by omega),yes rfl]

theorem unique (h : ∀ i, i<n → p i → ∀ j, j<n → p j → i=j) : tally n p ≤ 1 := by
  by_cases a : ∃ i, i<n ∧ p i
  · obtain ⟨i,l,y⟩ := a
    rw [←single l]
    exact enlarge (h i l y)
  rw [blank (fun i hi e => a ⟨i,hi,e⟩)]
  omega

theorem inject (f : Nat → Nat) (bounds : ∀ i, i<n → p i → f i < m ∧ q (f i))
    (inj : ∀ i, i<n → p i → ∀ j, j<n → p j → f i=f j → i=j) :
    tally n p ≤ tally m q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [addone]
    by_cases z : p n
    · let v := fun j => q j ∧ j ≠ f n
      have a : tally n p ≤ tally m v := by
        apply ih (q:=v)
        · intro i lo e
          have b := bounds i (by omega) e
          exact ⟨b.1,b.2,fun g => (Nat.ne_of_lt lo) (inj i (by omega) e n (by omega) z g)⟩
        · exact fun i lo e j hi r => inj i (by omega) e j (by omega) r
      have u := bounds n (by omega) z
      rw [yes z,←single u.1]
      apply Nat.le_trans (Nat.add_le_add a (Nat.le_refl _))
      apply tally_add
      intro i
      by_cases e : f n=i
      · subst i
        rw [no (show ¬v (f n) from fun h => h.2 rfl),yes u.2,yes rfl]; omega
      rw [no e,Nat.add_zero]
      exact mark_le And.left
    rw [no z,Nat.add_zero]
    exact ih (fun i hi => bounds i (by omega)) (fun i lo e j hi => inj i (by omega) e j (by omega))

theorem place {P : Nat → Nat → Prop} (f : Nat → Nat → Nat)
    (bounds : ∀ i, i<t → ∀ a, a<r → P i a → f i a < m ∧ q (f i a))
    (inj : ∀ i, i<t → ∀ a, a<r → P i a →
      ∀ j, j<t → ∀ b, b<r → P j b → f i a=f j b → i=j ∧ a=b) :
    area t r P ≤ tally m q := by
  let image := fun i y => ∃ a, a<r ∧ P i a ∧ f i a=y
  have first : area t r P ≤ area t m image := by
    apply acc_le
    intro i hi
    apply inject (f i)
    · exact fun a ha h => ⟨(bounds i hi a ha h).1, a, ha,h,rfl⟩
    · exact fun a ha h b hb k e => (inj i hi a ha h i hi b hb k e).2
  apply Nat.le_trans first
  rw [transpose]
  apply acc_le
  intro y _
  by_cases c : q y
  · rw [yes c]
    apply unique
    rintro i hi ⟨a,ha,h,rfl⟩ j hj ⟨b,hb,k,e⟩
    exact (inj i hi a ha h j hj b hb k e.symm).1
  rw [blank]
  · omega
  rintro i hi ⟨a,ha,h,rfl⟩
  exact c (bounds i hi a ha h).2

end DecimalCrowds
