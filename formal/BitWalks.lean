import BitPhased

/-! Count words, then use the uniqueness of the odd lift to
identify the count with a sum of diagonal entries. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def ways (g : Machine) (test : Nat → Bool) : Nat → Nat → Nat
  | 0,s => (test s).toNat
  | n+1,s => ways g test n (g s 0)+ways g test n (g s 1)

def Good (g : Machine) (test : Nat → Bool) (n s : Nat) (xs : List Nat) :=
  BinaryWord n xs ∧ test (run g s xs)=true

theorem accepted (g : Machine) (f : Nat → Bool) (n s : Nat) :
    Card (Good g f n s) (ways g f n s) := by
  induction n generalizing s with
  | zero =>
    cases e : f s with
    | false =>
      rw [ways,e]
      apply Card.empty;intro x;cases x <;>
      simp [Good,BinaryWord,run,e]
    | true =>
      rw [ways,e]
      apply Card.singleton []
      intro x;cases x <;> simp [Good,BinaryWord,run,e]
  | succ n ih =>
    have a := (ih (g s 0)).image (List.cons 0) (by simp)
    have b := (ih (g s 1)).image (List.cons 1) (by simp)
    rw [ways]
    apply (a.union b (by rintro _ ⟨_,_,rfl⟩ ⟨_,_,h⟩;simp at h)).change
    intro w
    cases w with
    | nil => simp [Good,BinaryWord]
    | cons x xs =>
      simp only [List.cons.injEq,exists_eq_right_right,Good,BinaryWord,List.length_cons,
                 Nat.succ.injEq,List.forall_mem_cons,run]
      by_cases h : x<2
      · rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> simp
      have a : 0≠x := by omega
      have b : 1≠x := by omega
      simp [a,b,h]

def walks (n s t : Nat) := ways move (fun p => p==t) n s

def diag (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => diag n t+walks n t t

theorem cycles (odd : v%2=1) (l : t≤16) :
    Card (fun xs => ∃ s,s<t ∧ LoopAt move v s xs) (diag v t) := by
  induction t with
  | zero => exact Card.empty (by simp)
  | succ t ih =>
    have m := ih (by omega)
    have h : Card (LoopAt move v t) (walks v t t) := by
      apply (accepted move (fun p => p==t) v t).change
      intro xs;simp [Good,LoopAt]
    rw [diag]
    refine (m.union h ?_).change ?_
    · rintro _ ⟨s,c,e⟩ d
      have := unique odd (by omega : s<16) (by omega : t<16) e d
      omega
    intro xs
    constructor
    · rintro (⟨s,hs,g⟩|h)
      · exact ⟨s,by omega,g⟩
      exact ⟨t,by omega,h⟩
    rintro ⟨s,c,e⟩
    by_cases p : s=t
    · subst s;exact .inr e
    exact .inl ⟨_,by omega,e⟩

theorem trace (odd : v%2=1) : Card (Allows v) (diag v 16) :=
  (cycles odd (by decide : 16≤16)).change (fun _ => (oddLoop odd).symm)

#print axioms trace
end Ribbon.Binary.Loop
