import StripRead
import ExtensionBlock

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open Coded
open DecimalSignal (Calm Aligned)

/-- Letters A through Z, represented by 0 through 25. -/
def radix (z : Nat) : Nat := if z<4 then 1 else 10
def gate (z : Nat) : Gate := ⟨(if z<4 then z else z-4)/2,z%2⟩

def atCut (x j z : Nat) := factor x=radix z ∧ cut x j=gate z

/-- A single letter on the left. The optional second letter specifies
the neighbouring cut. The flag asks for a witness at depth 3 or 9. -/
structure Request where
  left : Nat
  right : Option Nat := none
  flag : Bool := false

def holds (a : Request) (x j : Nat) :=
  atCut x j a.left ∧
  (∀ z, a.right=some z → atCut x (j+1) z) ∧
  (a.flag=true → ¬Calm x 3 ∨ ¬Calm x 9)

def traces (x j : Nat) (r : Nat → Request) (n : Nat) :=
  ∀ i, i<n → holds (r i) (O x i) j

namespace Read

def size (x : Nat) := if x < 10^512 then DecimalStrip.Fast.measure x 10 0 else W x

theorem size_eq (x : Nat) : W x=size x := by
  unfold size
  split
  · rename_i h
    have b : W x≤512 := Middle.length_limit ten h
    exact (DecimalStrip.Fast.correct 10 0 (Nat.zero_le _) (by change W x<1024; omega)).symm
  · rfl

def advance (x : Nat) :=
  if size x ≤ 512 then x+RunCertificate.fixedReverse 10 9 (size x) x else next 10 x

theorem advance_eq (x : Nat) : next 10 x=advance x := by
  unfold advance
  split
  · rename_i h
    have e : (digits ten x).reverse.length=size x := by
      rw [List.length_reverse,←size_eq]; rfl
    have v : value (digits ten x).reverse=x := by
      rw [value,List.reverse_reverse]
      exact (EndpointGrowth.standard_form ten x).1
    have r := RunCertificate.fixed_correct ten (d:=9) (w:=size x) h _ e
    rw [v,List.reverse_reverse] at r
    unfold next
    rw [r,Ordinary.reversal ten]
  · rfl

def carry (x j : Nat) :=
  let y := advance x
  y/10^j - (x/10^j+(y-x)/10^j)

def mode (x : Nat) := if carry x (size x)=1 then 10 else 1

def see (x j : Nat) : Gate :=
  let n := size x
  let y := advance x
  ⟨(if carry x n=1 then (advance y-y)/10^j%10 else 0)+1-carry x (n-j), carry x j⟩

theorem readings (x j : Nat) : factor x=mode x ∧ cut x j=see x j := by
  rw [DecimalStrip.Fast.gate_eq]
  simp only [factor,Middle.upper,Nat.sub_zero,DecimalStrip.Fast.bit_eq,
    mode,see,carry,DecimalStrip.Fast.bit,DecimalStrip.Fast.gate,
    ← DecimalStrip.Fast.advance_eq,← advance_eq,← DecimalStrip.Fast.size_eq,
    ← size_eq, W]
  trivial

instance (d : Nat) (s : Gate) : Decidable (Aligned d s) := by
  unfold Aligned
  infer_instance

def agrees (x j z : Nat) :=
  decide (mode x=radix z ∧ see x j=gate z)

theorem agrees_iff : agrees x j p=true ↔ atCut x j p := by
  rw [agrees,decide_eq_true_eq,atCut,(readings x j).1,(readings x j).2]

def ok (a : Request) (x j : Nat) :=
  agrees x j a.left &&
    (match a.right with | none => true | some z => agrees x (j+1) z) &&
    (!a.flag || decide (¬Aligned (mode x) (see x 3) ∨ ¬Aligned (mode x) (see x 9)))

theorem hold (a : Request) (h : ok a x j=true) : holds a x j := by
  simp only [ok,Bool.and_eq_true,agrees_iff] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro z g
    have l := h.1.2
    rw [g] at l
    exact agrees_iff.mp l
  intro f
  have v := h.2
  simp only [f,Bool.not_true,Bool.false_or,decide_eq_true_eq] at v
  rw [Calm,Calm,(readings x 3).1,(readings x 3).2,(readings x 9).2]
  exact v

def scan (r : Nat → Request) (j : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,t,x => ok (r t) x j && scan r j n (t+1) (advance x)

theorem shift (x t i : Nat) : O x (t+i)=O (O x t) i := Middle.shift 10 x t i

theorem read {R : Nat → Request} (h : scan R j n t x=true) (e : i<n) :
    holds (R (t+i)) (O x i) j := by
  induction n generalizing t x i with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    cases i with
    | zero => exact hold _ h.1
    | succ i =>
      have m := ih h.2 (Nat.lt_of_succ_lt_succ e)
      rw [←advance_eq,show next 10 x=O x 1 from rfl,←shift,
        show t+1+i=t+i.succ by omega,show 1+i=i.succ by omega] at m
      exact m

theorem certify {R : Nat → Request} (h : scan R j n 0 x=true) : traces x j R n :=
  fun _ e => by simpa using read h e

end Read

theorem marked {R : Nat → Request} (a : traces x j R n) (h : 0<x) (l : i<n)
    (m : (R i).flag=true) : DecimalExtension.avoids x i := by
  intro bad
  have c := (DecimalPanel.palindrome (DecimalStrip.pos h i)).mp bad
  have all (k : Nat) : Calm (O x i) k := by
    by_cases e : k≤W (O x i)
    · exact c k e
    exact Or.inl (by rw [DecimalStrip.past_cut (DecimalStrip.pos h i) (by omega)]
                     exact ⟨rfl,rfl⟩)
  exact (a i l).2.2 m |>.elim (fun q => q (all 3)) (fun q => q (all 9))

end DecimalSeam
