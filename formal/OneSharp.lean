import OneClock

/-! Sharp first-palindrome time and all extremizers, in any base b≥3. -/
namespace OneShift
open ColumnTape Ordinary
set_option maxHeartbeats 3200000
variable {b d e x j : Nat} {c a : Nat → Nat}

def First (b x j : Nat) := rev b (orbit b x j)=orbit b x j ∧
  ∀ i, i<j → rev b (orbit b x i)≠orbit b x i

def Quick (b t d : Nat) (c : Nat → Nat) :=
  ∀ i, i≤d → Fits b t (c i) (c (i+1)) (c (i+2)) (c (i+3))

theorem Mask.unique (h : Mask d c) (g : Mask e a) (hb : 2<b)
    (eq : seed b d c=seed b e a) : d=e ∧ ∀ i, i≤d+3 → c i=a i := by
  have z := (h.data hb).2.1
  rw [eq,(g.data hb).2.1] at z
  subst e
  have size := h.size
  have x := (exactDigits (by omega) (h.legal hb) (by rw [h.top]; decide)
    (by omega)).2
  have y := (exactDigits (by omega) (g.legal hb) (by rw [g.top]; decide)
    (by omega)).2
  unfold seed at eq
  rw [eq] at x
  refine ⟨rfl,?_⟩
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases p : i≤2
    · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact h.zero.trans g.zero.symm
      · exact h.one.trans g.one.symm
      · exact h.two.trans g.two.symm
    by_cases q : i=d+3
    · rw [q,h.last.2.2.2,g.last.2.2.2]
    obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    have u := ih (k+1) (by omega) (by omega)
    have v := ih (k+2) (by omega) (by omega)
    have r := (x k (by omega)).symm.trans (y k (by omega))
    change (b-2)*c (k+3)+flag c (k+1)=(b-2)*a (k+3)+flag a (k+1) at r
    have l := (h.flags (i:=k+1) (by omega)).2
    have m := (g.flags (i:=k+1) (by omega)).2
    simp only [Nat.add_assoc,Nat.reduceAdd] at l m
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<(b-2)+1)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul]
    omega

theorem before (hb : 2<b) (pos : 0<x) (hit : orbit b x 1=b*x) (fit : 2^j≤b)
    (i : Nat) (hi : i<j+1) : rev b (orbit b x i)≠orbit b x i := by
  apply lowerBound hb pos hit
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤j)) fit

theorem Mask.atBoundary (h : Mask d c) (hb : 2<b) (fit : 2^j≤b) (over : b<2^(j+1)) :
    First b (seed b d c) (j+1) ↔ Quick b (2^j) d c := by
  rw [Nat.pow_succ'] at over
  have lower := before hb (h.data hb).1 (h.realize hb) fit
  have z := h.boundary hb over fit
  rw [←h.reach hb fit] at z
  exact ⟨fun hit => z.mp hit.1,fun a => ⟨z.mpr a,lower⟩⟩

theorem extremizers (hb : 2<b) (pos : 0<x) (fit : 2^j≤b) (over : b<2^(j+1)) :
    (orbit b x 1=b*x ∧ First b x (j+1)) ↔
      ∃ d c, Mask d c ∧ seed b d c=x ∧ Quick b (2^j) d c := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨n,f,h,rfl⟩ := (all hb pos).mp u
    exact ⟨_,_,h,rfl,(h.atBoundary hb fit over).mp v⟩
  · rintro ⟨n,f,h,rfl,q⟩
    exact ⟨h.realize hb,(h.atBoundary hb fit over).mpr q⟩

def tiny (i : Nat) := if 3≤i ∧ i≤4 then 1 else 0

theorem tinyMask : Mask 4 tiny := by
  refine ⟨by decide,fun i => ?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · unfold tiny; split <;> decide
  · intro i hi
    unfold tiny; split <;> split <;> omega
  · intro i hi
    unfold smooth tiny
    split <;> split <;> split <;> omega

theorem tinyQuick (b t : Nat) : Quick b t 4 tiny := by
  intro i hi
  unfold Fits tiny
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega)
    with rfl|rfl|rfl|rfl|rfl <;> simp <;> split <;> decide

theorem sharp (hb : 2<b) (fit : 2^j≤b) (over : b<2^(j+1)) :
    ∃ x, 0<x ∧ width b x=4 ∧ orbit b x 1=b*x ∧ First b x (j+1) := by
  exact ⟨_,(tinyMask.data hb).1,(tinyMask.data hb).2.1,tinyMask.realize hb,
    (tinyMask.atBoundary hb fit over).mpr (tinyQuick _ _)⟩

#print axioms sharp
#print axioms extremizers
end OneShift
