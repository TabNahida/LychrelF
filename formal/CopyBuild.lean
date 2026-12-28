import CopyRows

/-! Build the two positive inputs with genuine canonical digits. -/
namespace Guard.Budget.Pattern
open Coded
open Middle (width low high pair next atPos)

def half (d : Nat) (a : Nat → Nat) : Word 10 :=
  List.ofFn fun i : Fin d => ⟨a i%10, by omega⟩

theorem point {d i : Nat} (a : Nat → Nat) (j : i < d) (b : a i < 10) :
    atPos (half d a) i = a i := by
  simp [atPos,half,j,Nat.mod_eq_of_lt b]

theorem create {d : Nat} (a b : Nat → Nat)
    (len : 0 < d) (first : 0 < a 0)
    (digitsA : ∀ i, a i < 10) (digitsB : ∀ i, b i < 10) :
    ∃ n, 0 < n ∧ width ten n = 2*d ∧
      ∀ i, i < d → high ten n i = a i ∧ low ten n i = b i := by
  let w := half d a ++ (half d b).reverse
  have u : (half d a).length = d := by simp [half]
  have v : (half d b).length = d := by simp [half]
  have outer : ∀ j, j < d → atPos w j = a j ∧ atPos w.reverse j = b j := by
    intro j lt
    unfold w atPos
    rw [List.getElem?_append_left (by omega),List.reverse_append,List.reverse_reverse,
       List.getElem?_append_left (by omega)]
    exact ⟨point a lt (digitsA _),point b lt (digitsB _)⟩
  have l : 0 < lead w := by
    have zero : atPos w 0 = lead w := by cases w <;> rfl
    rwa [←zero,(outer 0 len).1]
  have ok := correct ten w l
  have size : w.length = 2*d := by simp [w,u,v]; omega
  refine ⟨value w, by have := ok.1; omega, ?_, ?_⟩
  · rw [width,ok.2,List.length_reverse,size]
  intro j lt
  rw [high,low,ok.2,List.reverse_reverse]
  exact outer j lt

theorem reference {d : Nat} (pos : 0 < d) :
    ∃ n, 0 < n ∧ width ten n = 2*d ∧ Fits false 0 n 0 d := by
  let a := fun i => min 9 (q false 0 i)
  let b := fun i => q false 0 i-9
  have first : 0 < a 0 := by unfold a; decide +kernel
  obtain ⟨n,p,h,z⟩ := create a b pos first (by intro i; unfold a; omega)
    (by intro i; unfold b; have := (atCell false 0 i).1; omega)
  refine ⟨n,p,h,?_⟩
  intro j lt
  rw [Nat.zero_add,pair,(z j lt).1,(z j lt).2]
  unfold a b
  omega

def insert (x k : Nat) (f g : Nat → Nat) (i : Nat) : Nat :=
  if i < width ten x then f i else if i < width ten x+k then 0 else g (i-(width ten x+k))

theorem insertBound (x k : Nat) (f g : Nat → Nat)
    (a : ∀ i, f i < 10) (b : ∀ i, g i < 10) (i : Nat) :
    insert x k f g i < 10 := by
  unfold insert
  split
  · exact a i
  split
  · decide
  exact b _

theorem surround (k d : Nat) {v : Nat} (pos : 0 < v) :
    ∃ n, 0 < n ∧ width ten n = 2*(width ten v+k+d) ∧
      Copies ten n v k ∧ Fits true 0 n (width ten v+k) d := by
  let a := fun i => min 9 (q true 0 i)
  let b := fun i => q true 0 i-9
  have npos : 0 < width ten v := Middle.width_pos ten pos
  have lead : 0 < insert v k (high ten v) a 0 := by
    simpa [insert,npos] using Middle.leading ten pos
  obtain ⟨n,h,eq,z⟩ := create (d:=width ten v+k+d) (insert v k (high ten v) a)
    (insert v k (low ten v) b) (by omega) lead
    (insertBound v k _ a (by intro; exact Middle.small ten _ _) (by intro; unfold a; omega))
    (insertBound v k _ b (by intro; exact Middle.small ten _ _)
      (by intro i; unfold b; have := (atCell true 0 i).1; omega))
  refine ⟨n,h,eq,⟨pos,by omega,?_,?_⟩,?_⟩
  · intro j lt
    have t := z j (by omega)
    simp [insert,lt] at t
    exact t.symm
  · intro j lo hi
    rw [pair,(z j (by omega)).1,(z j (by omega)).2]
    simp [insert,Nat.not_lt.mpr lo,hi]
  intro j lt
  have z' := z (width ten v+k+j) (by omega)
  simp [insert,show ¬ width ten v+k+j < width ten v by omega,
    show ¬ width ten v+k+j < width ten v+k by omega] at z'
  rw [pair,z'.1,z'.2]
  unfold a b
  omega

#print axioms surround
end Guard.Budget.Pattern
