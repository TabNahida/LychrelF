import SetPowers

/-!
The ordinary middle unfolding has a set-intersection submatrix. We
prove its exact kernel without a field library. A sum has a fixed
parenthesization, and a two-sided zero is the only algebraic assumption.
Over a field this proves rank 2^m - 1 in every characteristic.
-/

namespace IntersectionMatrix
open Coded Intersection
open scoped Classical
abbrev Index (m : Nat) := Fin m → Bool
variable {m : Nat}

def empty (m : Nat) : Index m := fun _ => false

def push (i : Bool) (x : Index m) : Index (m+1) :=
  Fin.cases (motive := fun _ => Bool) i x

private theorem parts (x : Index (m+1)) :
    x = push (x 0) (fun i => x i.succ) := by
  funext i
  cases i using Fin.cases <;> simp [push]

private theorem meet (x y : Index m) (i j : Bool) :
    Common (push i x) (push j y) ↔ i = true ∧ j = true ∨ Common x y := by
  constructor
  · rintro ⟨k,hk⟩
    cases k using Fin.cases with
    | zero => exact Or.inl hk
    | succ l => exact Or.inr ⟨l,by simpa [push] using hk⟩
  · rintro (h|⟨k,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨k.succ,by simpa [push] using h⟩

private theorem nil (x : Index m) : ¬Common x (empty m) := by simp [Common,empty]

private theorem init : push false (empty m) = empty (m+1) := by
  funext i
  cases i using Fin.cases <;> simp [empty,push]

variable {G : Type} [Zero G] [Add G]

/-- Enumerate all rows in lexicographic order. -/
def total : (m : Nat) → (Index m → G) → G
  | 0, c => c (empty 0)
  | k+1, c => total k (c ∘ push false) + total k (c ∘ push true)

noncomputable def dot (M : Index m → Index m → Prop) (c : Index m → G) (y : Index m) :=
  total m (fun x => if M x y then c x else 0)

def Vanishes (M : Index m → Index m → Prop) (c : Index m → G) : Prop :=
  ∀ y, dot M c y = 0

def UnitLaws (G : Type) [Zero G] [Add G] : Prop :=
  (∀ x : G, x+0 = x) ∧ (∀ x : G, 0+x = x)

private theorem zeros (id : UnitLaws G) (m : Nat) : total m (fun _ => (0:G)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [total,Function.comp_def,ih,id.1]

private theorem against_empty (id : UnitLaws G) (c : Index m → G) :
    dot Common c (empty m) = 0 := by simp [dot,nil,zeros id]

private theorem halves (c : Index (m+1) → G) (y : Index m) :
    dot Common c (push false y) =
      dot Common (c ∘ push false) y + dot Common (c ∘ push true) y ∧
    dot Common c (push true y) =
      dot Common (c ∘ push false) y + total m (c ∘ push true) := by
  simp [dot,total,Function.comp_def,meet]

private theorem kernel (id : UnitLaws G) (c : Index m → G) (zero : Vanishes Common c) :
    (∀ x, x ≠ empty m → c x = 0) ∧ total m c = c (empty m) := by
  induction m with
  | zero =>
    refine ⟨fun x ne => (ne ?_).elim,rfl⟩
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    have right : total m (c ∘ push true) = 0 := by
      have h := zero (push true (empty m))
      rwa [(halves c _).2,against_empty id,id.2] at h
    have low : Vanishes Common (c ∘ push false) := by
      intro y
      have h := zero (push true y)
      rwa [(halves c _).2,right,id.1] at h
    have high : Vanishes Common (c ∘ push true) := by
      intro y
      have h := zero (push false y)
      rwa [(halves c _).1,low y,id.2] at h
    obtain ⟨lo,loSum⟩ := ih _ low
    obtain ⟨hi,hiSum⟩ := ih _ high
    constructor
    · intro x ne
      obtain ⟨i,y,rfl⟩ : ∃ (i : Bool) (y : Index m), x = push i y :=
        ⟨_,_,parts x⟩
      cases i with
      | false => exact lo y (fun e => ne (e ▸ init))
      | true =>
        by_cases e : y = empty m
        · subst y; exact hiSum.symm.trans right
        · exact hi y e
    · rw [total,right,id.1,loSum,Function.comp_apply,init]

theorem exact_kernel (id : UnitLaws G) (c : Index m → G) :
    Vanishes Common c ↔ ∀ x, x ≠ empty m → c x = 0 := by
  refine ⟨fun h => (kernel id c h).1,?_⟩
  intro h y
  have z : (fun x => if Common x y then c x else 0) = fun _ => 0 := by
    funext x
    by_cases e : x = empty m
    · subst x; simp [empty,Common]
    · simp [h x e]
  unfold dot
  rw [z,zeros id]

def Disjoint (x y : Index m) := ¬Common x y

private theorem complement (c : Index m → G) (y : Index m) :
    dot Disjoint c y = total m (fun x => if Common x y then 0 else c x) := by
  unfold dot
  congr 1
  funext x
  by_cases e : Common x y <;> simp [Disjoint,e]

private theorem split_disjoint (id : UnitLaws G) (c : Index (m+1) → G) (y : Index m) :
    dot Disjoint c (push false y) =
      dot Disjoint (c ∘ push false) y + dot Disjoint (c ∘ push true) y ∧
    dot Disjoint c (push true y) = dot Disjoint (c ∘ push false) y := by
  simp [complement,total,Function.comp_def,meet,zeros id,id.1]

theorem disjoint_kernel (id : UnitLaws G) (c : Index m → G) :
    Vanishes Disjoint c ↔ ∀ x, c x = 0 := by
  constructor
  · intro h
    induction m with
    | zero =>
      intro x
      have same : x = empty 0 := by funext i; exact Fin.elim0 i
      rw [same]
      simpa [dot,Disjoint,total,nil] using h (empty 0)
    | succ m ih =>
      have left : Vanishes Disjoint (c ∘ push false) := by
        intro y
        rw [← (split_disjoint id c y).2,h]
      have right : Vanishes Disjoint (c ∘ push true) := by
        intro y
        have e := h (push false y)
        rwa [(split_disjoint id c y).1,left y,id.2] at e
      intro x
      rw [parts x]
      cases x 0
      · exact ih _ left _
      · exact ih _ right _
  · intro h y
    simp [dot,h,zeros id]

/-- left and right are the fixed lengths before adding m variable tiles. -/
def widths : Nat → Nat × Nat × Nat
  | 1 => (16,17,9)
  | 2 => (13,14,8)
  | 3 => (30,31,8)
  | _ => (11,11,8)

variable {b j : Nat}

theorem middle (hb : 1 < b) (pow : b = 2^(j+1)) :
    let w := widths (j+1)
    Restriction hb w.1 w.2.1 w.2.2 := by
  match j with
  | 0 => subst b; exact SetBase2.cut
  | 1 => subst b; exact SetBase4.cut
  | 2 => subst b; exact SetBase8.cut
  | k+3 => exact SetPowers.large (j:=k) hb pow

theorem diagonal (hb : 1 < b) (pow : b = 2^(j+1)) :
    let w := widths (j+1)
    Diagonal hb w.1 w.2.1 w.2.2 := by
  match j with
  | 0 => subst b; exact SetBase2.difference
  | 1 => subst b; exact SetBase4.difference
  | 2 => subst b; exact SetBase8.difference
  | k+3 => exact SetPowers.difference (j:=k) hb pow

/-- Over any field the nonempty rows are independent. The complementary
matrix has no row relation at all. The same digit maps work for both tests. -/
theorem unfolding {hb : 1 < b} {l r h : Nat} (cut : Restriction hb l r h) (m : Nat) :
    ∃ hi lo : Index m → Word b,
      (∀ x, 0 < lead (hi x) ∧ (hi x).length = l+h*m ∧
        (lo x).length = r+h*m) ∧
      ∀ P : Nat → Prop, P = Lychrel hb ∨ P = VanLandingham.Lychrel b →
        ∀ (A : Type) [Zero A] [Add A], UnitLaws A → ∀ c : Index m → A,
          (Vanishes (fun x y => P (value (hi x ++ lo y))) c ↔
            ∀ x, x ≠ empty m → c x = 0) ∧
          (Vanishes (fun x y => ¬P (value (hi x ++ lo y))) c ↔ ∀ x, c x = 0) := by
  obtain ⟨hi,lo,sz,law⟩ := cut m
  refine ⟨hi,lo,sz,?_⟩
  intro P which A zero add id c
  have e : (fun x y => P (value (hi x ++ lo y))) = Common := by
    funext x y
    apply propext
    rcases which with rfl|rfl
    · exact (law x y).1
    · exact (law x y).2
  have f : (fun x y => ¬P (value (hi x ++ lo y))) = Disjoint := by
    funext x y
    exact congrArg Not (congrFun (congrFun e x) y)
  rw [e,f]
  exact ⟨exact_kernel id c,disjoint_kernel id c⟩

/-- A nondeterministic scan of the complement also needs at least 2^m
possible states at the cut. Here L and R are arbitrary relations on the
two halves, with a common witness in Fin n for each accepted pair. -/
theorem cover {hb : 1 < b} {l r h : Nat} (cut : Restriction hb l r h) {P : Nat → Prop}
    (which : P = Lychrel hb ∨ P = VanLandingham.Lychrel b)
    (m : Nat) {n : Nat} (L R : Word b → Fin n → Prop)
    (ok : ∀ u v : Word b, 0 < lead u → u.length = l+h*m →
            v.length = r+h*m →
            ((∃ i, L u i ∧ R v i) ↔ ¬P (value (u ++ v)))) : 2^m ≤ n := by
  obtain ⟨hi,lo,sz,law⟩ := cut m
  have rel (x y : Index m) : (∃ i, L (hi x) i ∧ R (lo y) i) ↔ ¬Common x y := by
    refine (ok _ _ (sz x).1 (sz x).2.1 (sz y).2.2).trans (not_congr ?_)
    rcases which with rfl|rfl
    · exact (law x y).1
    · exact (law x y).2
  let neg (x : Index m) (i : Fin m) := !(x i)
  have diag (x : Index m) : ∃ i, L (hi x) i ∧ R (lo (neg x)) i := by
    apply (rel x (neg x)).mpr
    rintro ⟨i,h,g⟩
    simp [neg,h] at g
  let f (x : Index m) := Classical.choose (diag x)
  have pair (x : Index m) : L (hi x) (f x) ∧ R (lo (neg x)) (f x) :=
    Classical.choose_spec (diag x)
  have le (x y : Index m) (e : f x = f y) (i : Fin m) (h : x i = true) : y i = true := by
    have none := (rel x (neg y)).mp ⟨f x,(pair x).1,by rw [e]; exact (pair y).2⟩
    cases g : y i
    · exact (none ⟨i,h,by simp [neg,g]⟩).elim
    · rfl
  have inj : Function.Injective f := by
    intro x y e
    funext i
    exact Bool.eq_iff_iff.mpr ⟨le x y e i,le y x e.symm i⟩
  obtain ⟨xs,nd,len⟩ := Intersection.many m
  have bound : (xs.map f).Nodup := List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) nd
  have size := bound.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map,List.length_finRange,len] using size

#print axioms IntersectionMatrix.exact_kernel
#print axioms IntersectionMatrix.disjoint_kernel
#print axioms IntersectionMatrix.middle
#print axioms IntersectionMatrix.diagonal
#print axioms IntersectionMatrix.unfolding
#print axioms IntersectionMatrix.cover
end IntersectionMatrix
