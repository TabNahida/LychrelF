import PalCharacter

/-! Exact enumeration by width, including the number of disjoint paths. -/
namespace TriplePal
open Ordinary Coded PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def cost (l : List Nat) := l.sum + 4*l.length
def build (n e : Nat) (l : List Nat) := l ++ (2*(n-cost l)+e)::l.reverse

theorem length (l : List Nat) (o : odd l) :
    width 2 (read (word l)) = cost l + 2 := by
  have span (u : List Nat) : (strip u).span = cost u + 1 := by
    induction u <;> simp_all [strip,Strip.span,cost] <;> omega
  have h := widthSeed o
  rw [span] at h
  omega

theorem split {l : List Nat} (o : odd l) (p : l.reverse=l) :
    ∃ u a, l = u ++ a :: u.reverse := by
  let n := l.length/2
  unfold odd at o
  have v : l.length-n=n+1 := by omega
  have u : l.drop n ≠ [] := by
    intro e
    have z := congrArg List.length e
    rw [List.length_drop,List.length_nil] at z
    omega
  cases e : l.drop n with
  | nil => exact False.elim (u e)
  | cons a z =>
    have f : (l.take n).reverse=z := by
      rw [List.reverse_take,p,v,← List.drop_drop,e]
      rfl
    exact ⟨l.take n,a,by rw [f,← e,List.take_append_drop]⟩

theorem constructed {n : Nat} (e : Nat) {l : List Nat} (h : cost l ≤ n) :
    odd (build n e l) ∧ (build n e l).reverse = build n e l ∧
      cost (build n e l)+2 = 2*n+6+e := by
  unfold cost at h
  simp [build,odd,cost,List.sum_append]
  omega

theorem symmetric {n e : Nat} (small : e ≤ 1) {l : List Nat} (o : odd l)
    (pal : l.reverse=l) (size : cost l+2=2*n+6+e) :
    ∃ u, cost u ≤ n ∧ l=build n e u := by
  obtain ⟨u,a,rfl⟩ := split o pal
  simp [cost,List.sum_append] at size
  refine ⟨u,by unfold cost; omega,?_⟩
  unfold build cost
  rw [show 2*(n-(u.sum+4*u.length))+e=a by omega]

theorem recoverHalf {n e : Nat} {l u : List Nat} (eq : build n e l=build n e u) : l=u := by
  have z := congrArg List.length eq
  simp [build] at z
  unfold build at eq
  exact List.append_inj_left eq (by omega)

def sizes4 : Nat → Nat × Nat × Nat × Nat
  | 0 => (1,1,1,1)
  | n+1 =>
    let (a,b,c,d) := sizes4 n
    (b,c,d,d+a)

def amount (n : Nat) := (sizes4 n).1

theorem recursion (n : Nat) : amount (n+4) = amount (n+3)+amount n := by
  obtain ⟨a,b,c,d,h⟩ : ∃ a b c d, sizes4 n=(a,b,c,d) := ⟨_,_,_,_,rfl⟩
  simp only [amount,sizes4,h]

structure Lists {m : Nat} (n : Nat) (f : Fin m → List Nat) : Prop where
  valid : ∀ i, cost (f i) ≤ n
  inject : Function.Injective f
  all : ∀ l, cost l ≤ n → ∃ i, f i=l

theorem inc (l : List Nat) : cost (bump l) ≤ cost l + 1 := by
  cases l <;> simp [cost,bump] <;> omega

theorem parts (a : Nat) (l : List Nat) : cost (a::l) = cost l+a+4 := by
  simp [cost]; omega

theorem indexStep {m n d : Nat} {f : Fin m → List Nat} {g : Fin n → List Nat}
    (s : Lists (d+3) f) (t : Lists d g) : ∃ u : Fin (m+n) → List Nat, Lists (d+4) u := by
  let u := fun i : Fin (m+n) =>
    if h : i.val < m then bump (f ⟨i.val,h⟩)
    else 0::g ⟨i.val-m,by omega⟩
  have diff (l z : List Nat) : bump l ≠ 0::z := by cases l <;> simp [bump]
  refine ⟨u,⟨?_,?_,?_⟩⟩
  · intro i
    unfold u
    split
    · exact Nat.le_trans (inc _) (Nat.add_le_add_right (s.valid _) 1)
    · rw [parts]
      exact Nat.add_le_add_right (t.valid _) 4
  · intro i j eq
    unfold u at eq
    split at eq <;> split at eq
    · have x := congrArg Fin.val (s.inject (bumpInj eq))
      exact Fin.ext x
    · exact False.elim (diff _ _ eq)
    · exact False.elim (diff _ _ eq.symm)
    · have z := congrArg Fin.val (t.inject (List.cons.inj eq).2)
      change i.val-m = j.val-m at z
      apply Fin.ext
      omega
  · have old (l : List Nat) (ok : cost l ≤ d+3) : ∃ i, u i = bump l := by
      obtain ⟨i,rfl⟩ := s.all l ok
      exact ⟨⟨i.val,by omega⟩,by simp [u,i.isLt]⟩
    intro l h
    match l with
    | [] => exact old [] (by simp [cost])
    | 0::l =>
      rw [parts] at h
      obtain ⟨i,e⟩ := t.all l (by omega)
      exact ⟨⟨m+i.val,by omega⟩,by simp [u,e,show ¬ m+i.val<m by omega]⟩
    | (a+1)::l =>
      rw [parts] at h
      exact old (a::l) (by rw [parts]; omega)

theorem enumeration (n : Nat) : ∃ u : Fin (amount n) → List Nat, Lists n u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 4
    · have x : amount n=1 := by
        rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with e|e|e|e <;> subst n <;> rfl
      rw [x]
      refine ⟨fun _ => [],⟨by simp [cost],fun i j _ => Fin.ext (by omega),?_⟩⟩
      intro l c
      cases l with
      | nil => exact ⟨0,rfl⟩
      | cons a l => rw [parts] at c; omega
    obtain ⟨i,rfl⟩ : ∃ i, n=i+4 := ⟨n-4,by omega⟩
    obtain ⟨_,s⟩ := ih (i+3) (by omega)
    obtain ⟨_,t⟩ := ih i (by omega)
    rw [recursion]
    exact indexStep s t

theorem wordInj {l u : List Nat} (o : odd l) (q : odd u) (e : read (word l)=read (word u)) :
    l=u := by
  have l1 := (canonical two (wordOK l).1 (starts o).1).2.2.1
  have l2 := (canonical two (wordOK u).1 (starts q).1).2.2.1
  unfold read at e
  rw [e,l2] at l1
  exact (injectBoth _ _).1 l1.symm

theorem census (n e : Nat) (small : e ≤ 1) :
    ∃ f : Fin (amount n) → Nat,
      (∀ i, VanLandingham.Lychrel 2 (f i)) ∧
      (∀ i j a b, orbit 2 (f i) a = orbit 2 (f j) b → i=j) ∧
      (∀ y, width 2 y=2*n+6+e ∧ belongs y ↔ ∃ i, f i=y) := by
  obtain ⟨g,h⟩ := enumeration n
  let f := fun i => read (word (build n e (g i)))
  have info i : width 2 (f i)=2*n+6+e ∧ belongs (f i) := by
    obtain ⟨o,p,c⟩ := constructed e (h.valid i)
    exact ⟨(length _ o).trans c,(characterization _).mpr ⟨_,o,p,rfl⟩⟩
  refine ⟨f,fun i => (original (info i).2).1,?_,?_⟩
  · intro i j a b eq
    have z := disjoint (info i).2 (info j).2 ((info i).1.trans (info j).1.symm) a b eq
    exact h.inject (recoverHalf (wordInj (constructed e (h.valid i)).1
      (constructed e (h.valid j)).1 z))
  · intro y
    constructor
    · rintro ⟨w,t⟩
      obtain ⟨l,o,p,rfl⟩ := (characterization _).mp t
      rw [length l o] at w
      obtain ⟨u,k,rfl⟩ := symmetric small o p w
      obtain ⟨i,rfl⟩ := h.all u k
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact info i

theorem atTwoHundred : amount 97 = 20659429692245 := by decide +kernel
theorem atOneThousand : amount 497 =
    2003043846023764817447973596732627070571924797511357529791603898672963 := by decide +kernel

#print axioms census
end TriplePal
