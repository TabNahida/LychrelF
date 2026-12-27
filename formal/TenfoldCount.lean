import TenfoldHalf
import CutCount

/-! Count the entire preimage of the decimal shift at each delay.
The two-step count uses the very same function as the cut orbit census. -/
namespace Tenfold
open PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def fib : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 => let (a,b) := fib n; (b,b+a)

def amount : Mode → Nat → Nat
  | .once, n => (fib n).1
  | .twice, n => count n

theorem step (p : Mode) (n : Nat) :
    amount p (n+p.part)=amount p (n+(p.part-1))+amount p n := by
  cases p with
  | once =>
    change (fib (n+2)).1 = (fib (n+1)).1 + (fib n).1
    obtain ⟨a,b,h⟩ : ∃ a b, fib n=(a,b) := ⟨_,_,rfl⟩
    simp only [fib,h]
  | twice => exact recurrence n

theorem initial (p : Mode) (n : Nat) (h : n < p.part) : amount p n=1 := by
  cases p with
  | once =>
    change n < 2 at h
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> rfl
  | twice =>
    change n < 7 at h
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

structure Lists (a n : Nat) {m : Nat} (f : Fin m → List Nat) : Prop where
  valid : ∀ i, cost a (f i) ≤ n
  inject : Function.Injective f
  all : ∀ l, cost a l ≤ n → ∃ i, f i=l

theorem inc (a : Nat) (l : List Nat) : cost a (bump l) ≤ cost a l + 1 := by
  cases l <;> simp [consCost,bump] <;> omega

theorem indexStep {m n d a : Nat} {f : Fin m → List Nat} {g : Fin n → List Nat}
    (ha : 0 < a) (s : Lists a (d+(a-1)) f) (t : Lists a d g) :
    ∃ u : Fin (m+n) → List Nat, Lists a (d+a) u := by
  let u := fun i : Fin (m+n) =>
    if h : i.val < m then bump (f ⟨i.val,h⟩)
    else 0::g ⟨i.val-m,by omega⟩
  have diff (l z : List Nat) : bump l ≠ 0::z := by cases l <;> simp [bump]
  refine ⟨u,⟨?_,?_,?_⟩⟩
  · intro i
    unfold u
    split
    · refine Nat.le_trans (inc _ _) ?_
      exact Nat.le_trans (Nat.add_le_add_right (s.valid _) 1) (by omega)
    · rw [consCost,Nat.zero_add,Nat.add_comm a]
      exact Nat.add_le_add_right (t.valid _) a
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
  · have old (l : List Nat) (ok : cost a l ≤ d+(a-1)) : ∃ i, u i = bump l := by
      obtain ⟨i,rfl⟩ := s.all l ok
      exact ⟨⟨i.val,by omega⟩,by simp [u,i.isLt]⟩
    intro l h
    match l with
    | [] => exact old [] (by simp [cost])
    | 0::l =>
      rw [consCost] at h
      obtain ⟨i,e⟩ := t.all l (by omega)
      exact ⟨⟨m+i.val,by omega⟩,by simp [u,e,show ¬ m+i.val<m by omega]⟩
    | (j+1)::l =>
      rw [consCost] at h
      exact old (j::l) (by rw [consCost]; omega)

theorem enumeration (p : Mode) (n : Nat) :
    ∃ u : Fin (amount p n) → List Nat, Lists p.part n u := by
  have ha : 0 < p.part := by cases p <;> decide
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < p.part
    · rw [initial p n h]
      refine ⟨fun _ => [],fun _ => by simp [cost],fun x y _ => Fin.ext (by omega),?_⟩
      intro l ok
      cases l with
      | nil => exact ⟨0,rfl⟩
      | cons j l => rw [consCost] at ok; omega
    obtain ⟨i,rfl⟩ : ∃ i, n=i+p.part := ⟨n-p.part,by omega⟩
    obtain ⟨_,s⟩ := ih (i+(p.part-1)) (by omega)
    obtain ⟨_,t⟩ := ih i (by omega)
    rw [step]
    exact indexStep ha s t

theorem census (p : Mode) (n e : Nat) (small : e≤1) :
    ∃ f : Fin (amount p n) → Nat, Function.Injective f ∧
      ∀ x, (0<x ∧ Ordinary.width 10 x=2*(p.part+n)+e ∧
        Ordinary.orbit 10 x (p.r+1)=10*x) ↔ ∃ i, f i=x := by
  obtain ⟨u,h⟩ := enumeration p n
  let s i := readParams (complete p.part n e (u i))
  have form (i) : params (s i) = complete p.part n e (u i) :=
    represented (fit (e:=e) (h.valid i)).1
  refine ⟨fun i => p.seed (s i),?_,?_⟩
  · intro i j eq
    have z := congrArg params (Mode.inject p eq)
    rw [form,form] at z
    exact h.inject (halfUnique z)
  · intro x
    constructor
    · rintro ⟨pos,w,hit⟩
      obtain ⟨q,t,delay,rev,rfl⟩ := (Mode.classify pos _).mp hit
      have : q=p := by cases q <;> cases p <;> simp [Mode.r] at delay ⊢ <;> contradiction
      subst q
      rw [(Mode.data p t).2.1] at w
      obtain ⟨l,ok,d⟩ := split small rev w
      obtain ⟨i,rfl⟩ := h.all l ok
      have eq := congrArg readParams d
      rw [readId] at eq
      exact ⟨i,congrArg p.seed eq.symm⟩
    · rintro ⟨i,rfl⟩
      have r := fit (e:=e) (h.valid i)
      have rev := turn (s i)
      rw [form,r.2.1,←form] at rev
      have t := congrArg readParams rev
      rw [readId,readId] at t
      have pos := (Mode.data p (s i)).1
      refine ⟨pos,?_,(Mode.classify pos _).mpr ⟨p,s i,rfl,t,rfl⟩⟩
      rw [(Mode.data p _).2.1,width,form]
      exact r.2.2

theorem atTwoHundred : amount .once 98=218922995834555169026 ∧
    amount .twice 93=693388850 := by decide +kernel

theorem atFourHundred : amount .twice 193=5247838801737110643 :=
  PowerCuts.Strip.atTwoHundred

#print axioms census
end Tenfold
