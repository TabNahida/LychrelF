import LanguageTrace

namespace DecimalLanguage
open Coded
open DecimalStrip (Gate Cell ten W O cut factor)
set_option maxHeartbeats 1600000
variable {d i j k m n x : Nat} {s t : Gate}

variable {target good : Flags} {out : Prop}

def word (x i : Nat) : Word10 := digits ten (O x i)
def rows (x j : Nat) : Rows := fun i => core (word x i) j
def pairs (x j : Nat) : PairDigits :=
  ⟨fun i => atD (word x i) j,fun i => atD (word x i).reverse j⟩
def labels (x j : Nat) : Cuts := fun i => cut (O x i) j
def scales (x : Nat) : Scale := fun i => factor (O x i)

theorem exterior (p : 0<x) : labels x 0 = initial := by
  funext i
  have a := DecimalStrip.pos p i
  have b := (Middle.grows ten (O x i) a).2
  have h : (cut (O x i) 0).a=1 := by
    have r := Middle.bit ten (n:=O x i) (j:=0)
    unfold cut
    dsimp only
    split
    · next hh => rw [b hh];omega
    omega
  unfold labels initial
  exact congrArg (fun v : Nat => Gate.mk v 0) h

theorem actual (p : describes x n target) :
    Real n target (scales x) (labels x 0) empty True (rows x 0) := by
  have h := p.1
  rw [exterior h]
  have z : rows x 0=word x := by funext i;simp [rows,outer]
  rw [z]
  refine ⟨?_,?_,?_⟩
  · intro _ i _
    have eq (w : Word10) : lead w=Middle.atPos w 0 := by cases w <;> rfl
    rw [eq]
    exact Middle.leading ten (DecimalStrip.pos h i)
  · intro i hi
    have r := DecimalStrip.pos h i
    constructor
    · change 10^W (Middle.next 10 (O x i)) = factor (O x i)*10^W (O x i)
      unfold W
      rw [(Middle.grows ten _ r).1,Nat.pow_add,Nat.mul_comm]
      have b := Middle.bit ten (n:=O x i) (j:=0)
      rcases b with t|t <;> simp [factor,t]
    · simp only [word,initial,Nat.add_zero,Nat.one_mul,
          (EndpointGrowth.standard_form ten _).1]
      change O x i + value (digits ten (O x i)) + _ =
        O x i + Ordinary.rev 10 (O x i) + _
      rw [Ordinary.reversal ten]
  · intro i hi
    rw [p.2 i hi,Ordinary.palindrome ten]
    simp [word,empty]

theorem legal (p : 0<x) (n j : Nat) :
    (pairs x j).fit n (scales x) (labels x j) (labels x (j+1)) :=
  fun i _ => DecimalStrip.full_cell (DecimalStrip.pos p i) j

theorem reach (p : 0<x) (head : out → j=0)
    (r : Real n target (scales x) (labels x j) good out (rows x j)) :
    Path n target (scales x) (labels x j) good out := by
  suffices ∀ k j (good : Flags) (out : Prop), W x-2*j=k →
      (out → j=0) → Real n target (scales x) (labels x j) good out (rows x j) →
      Path n target (scales x) (labels x j) good out by
    exact this _ _ _ _ rfl head r
  clear r head
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j good out hk hd h
    by_cases e : k≤1
    · apply Path.center h
      rw [rows,core_len]
      change W x-2*j≤1
      omega
    have fst : out → ∀ i, i≤n → 0<((pairs x j).hi i).val := by
      intro q i _
      rw [hd q]
      exact Middle.leading ten (DecimalStrip.pos p i)
    have eq : rows x j=(pairs x j).put (rows x (j+1)) := by
      funext i
      have a := DecimalStrip.room p i
      exact unfold_core _ (show 2*j+2≤W (O x i) by omega)
    rw [eq] at h
    have f := legal p n j
    have u := (trim_iff f fst).mp h
    exact Path.column (pairs x j) fst (fun i _ => DecimalStrip.valid _ _) f
      (fun i b v => ((u.test i b).mp v).1)
      (ih (W x-2*(j+1)) (by omega) _ _ _ rfl False.elim u)

theorem exact_language (n : Nat) (bits : Flags) :
    (∃ x, describes x n bits) ↔
    ∃ d, (∀ i, d i=1 ∨ d i=10) ∧ Path n bits d initial empty True := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨scales x,fun i => DecimalStrip.factor_cases _,?_⟩
    have r := reach h.1 (fun _ => rfl) (actual h)
    rw [exterior h.1] at r
    exact r
  rintro ⟨_,_,p⟩
  exact realizes p

end DecimalLanguage
