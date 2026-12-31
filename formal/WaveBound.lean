import WaveLift
import RefineGraph

/-! From finite entry checks, a single local transfer and six terminal
graphs to an unbounded family of finite guarantees. The graph enumerations
and sets of tails in the hypotheses are audited outside Lean. -/
namespace DecimalRead.Wave
open Guard.Budget (ten)
open Middle (pair)
open Refinement (Word Graph read Shrinking Sound)
set_option maxHeartbeats 4000000

def entries : List (Nat × Nat) := [
    (4, 98), (5, 105), (3, 115), (3, 123), (6, 128), (0, 134), (3, 139), (2, 148),
    (3, 155), (1, 157), (1, 165), (7, 175), (1, 181), (3, 187), (5, 193), (7, 199),
    (6, 208), (7, 223), (5, 233), (5, 241), (0, 246), (2, 252), (5, 257), (4, 266),
    (5, 273), (3, 275), (3, 283), (7, 287), (3, 291), (5, 297), (3, 307), (5, 313)]

def entry (i : Nat) := entries[i]?.getD (0,0)

theorem entry_cost (i : Nat) (h : i<32) :
    (entry i).1<8 ∧ ((entry i).1+(entry i).2)%8=6 ∧
    57*(73+i)/8 ≤ (entry i).2+429 := by
  have a : ∀ i : Fin 32, (entry i.val).1<8 ∧
      ((entry i.val).1+(entry i.val).2)%8=6 ∧
      57*(73+i.val)/8 ≤ (entry i.val).2+429 := by decide +kernel
  exact a ⟨i,h⟩

def seed (a b : Nat) : Word :=
  fun i => if i<57 then q 6 i else if i=57 then a else if i=58 then b else 0

/-- Only graphs obtained from the empty graph by valid finite passes. -/
inductive Passes (u : Word) : Graph → Prop
  | start : Passes u Refinement.empty
  | next {g : Graph} (d : Nat → Nat) (earlier : Passes u g)
      (first : d 0=59) (deeper : ∀ t, g.depth t≤d t)
      (shorter : ∀ t, d (t+1)≤d t) :
      Passes u (Refinement.pass g d u 381)

theorem Passes.sound {u : Word} {g : Graph} (h : Passes u g) : Sound g 59 u 381 := by
  induction h with
  | start => exact Refinement.initial _ _ _
  | next _ _ a b c ih => exact ih.pass_valid a b c

def Clear (u : Word) :=
  ∃ g, Passes u g ∧ ∀ i, i<381 → ∀ w b, b<2 → ¬g.mark i w b

def beginAt (d : Nat) : Frame := ⟨d,0,fun _ => True⟩
def transfer : Frame := ⟨89,2,fun w => Allowed (w 0) (w 1)⟩

structure Checks : Prop where
  start : ∀ i, i<32 → Segment (entry i).1 (entry i).2 (beginAt (73+i))
  transfer_ok : Segment 2 228 transfer
  finish : ∀ a b, Allowed a b → Clear (seed a b)

variable {x n m t r d : Nat}

theorem Avoid.append (a : Avoid x n) (b : Avoid (O x n) m) : Avoid x (n+m) := by
  intro i l
  by_cases h : i<n
  · exact a i h
  · have v := b (i-n) (by omega)
    rw [shift,show n+(i-n+1)=i+1 by omega] at v
    exact v

theorem terminal (c : Checks) (p : 0<x) (h : Gate 0 x) : Avoid x 381 := by
  let a := pair ten x 57
  let b := pair ten x 58
  obtain ⟨g,s,u⟩ := c.finish a b h.2
  have z : read x 59 = seed a b := by
    funext i
    by_cases l : i<57
    · rw [Refinement.inside x (by omega),seed,ite_eq_left l]
      exact h.1 i l
    by_cases t : i=57
    · subst i
      rw [Refinement.inside x (by decide)]
      rfl
    by_cases w : i=58
    · subst i
      rw [Refinement.inside x (by decide)]
      rfl
    simp only [Refinement.read,Refinement.trim,seed,ite_eq_right l,ite_eq_right t,ite_eq_right w,
      ite_eq_right (show ¬i<59 by omega)]
  exact fun _ l => Refinement.exclude s.sound u p z l

theorem recur (c : Checks) (p : 0<x) (h : Gate r x) : Avoid x (228*r+381) := by
  induction r generalizing x with
  | zero => exact terminal c p h
  | succ r ih =>
    have a : Fits (2+4*r) (transfer.more r) x := by
      let w := fun i => pair ten x (89+32*r+i)
      refine ⟨w,?_,?_⟩
      · change Allowed (w 0) (w 1)
        unfold w
        rw [show 89+32*r+0=57+32*r.succ by omega, show 89+32*r+1=58+32*r.succ by omega]
        exact h.2
      · intro i _
        by_cases l : i<(transfer.more r).m
        · rw [Frame.word,ite_eq_left l]
          change i<89+32*r at l
          rw [h.1 i (by omega)]
          exact q_phase (by omega) _
        rw [Frame.word,ite_eq_right l]
        change ¬i<89+32*r at l
        exact congrArg (pair ten x) (show i=89+32*r+(i-(89+32*r)) by omega)
    obtain ⟨safe,_,z⟩ := c.transfer_ok.run r p a
    rw [show 228*r.succ+381=228+(228*r+381) by omega]
    exact safe.append (ih (at_pos p 228) z)

theorem initial (h : Known t d x) (l : 12≤d) : x ≠ Ordinary.rev 10 x := by
  obtain ⟨j,w⟩ := (head t).2.2.2.2.1
  intro pal
  have eq : Middle.low ten x j.val = Middle.high ten x j.val :=
    congrArg (fun v => Middle.atPos v j.val) ((Ordinary.palindrome ten _).mp pal)
  rw [←h _ (by omega),pair,eq] at w
  omega

def phase (d : Nat) :=
  (entry ((d-73)%32)).1 + 4*((d-73)/32)

/-- In particular the last term checked is included, and there is no
condition on the middle. The finite input checks are explicit hypotheses. -/
theorem uniform (c : Checks) (p : 0<x) (l : 73≤d)
    (h : Known (phase d) d x) :
    x ≠ Ordinary.rev 10 x ∧ Avoid x (57*d/8-48) := by
  let i := (d-73)%32
  let r := (d-73)/32
  have k : i<32 := by unfold i; omega
  have split : d=73+i+32*r := by unfold i r; omega
  have a : Fits ((entry i).1+4*r) ((beginAt (73+i)).more r) x := by
    refine ⟨fun _ => 0,True.intro,?_⟩
    intro j z
    change j<73+i+32*r+0 at z
    have u : j<((beginAt (73+i)).more r).m := z
    rw [Frame.word,ite_eq_left u]
    exact h j (by omega)
  obtain ⟨safe,_,v⟩ := (c.start i k).run r p a
  have b := safe.append (recur c (at_pos p _) v)
  have price := (entry_cost i k).2.2
  exact ⟨initial h (by omega),fun j u => b j (by omega)⟩

theorem seven (c : Checks) (p : 0<x) (l : 384≤d) (h : Known (phase d) d x) :
    Avoid x (7*d) :=
  fun i u => (uniform c p (by omega) h).2 i (by omega)

end DecimalRead.Wave
