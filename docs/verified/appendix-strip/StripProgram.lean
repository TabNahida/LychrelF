import StripProbe

/-! Read a binary prefix starting at one of three boundaries.
0 and 1 begin a block, 2 skips an additional zero. -/
namespace FourPhase.Strip
open Middle Early
def plan : Plan := [1,1,1,2,1,2,0,3,1,1,1,2,0,2,1,2,1,0,2,0,0,2,0,2,0,2,
   0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,0,2,0,2,0,2,1]

def mode (m : Nat) :=
  if m=0 then 12225200525928988842857374782860044099760787544481160732246468907725268540364338070338142208
  else if m=1 then 14372144937510037777042159948109869666474456747473310828436951895973038088967444652514344960
  else 0

def letter (m : Nat) := if m=2 then 0 else 1
def run (m d : Nat) :=
  if m=2 then [0] else [1,0,0,0,1] ++ List.replicate (if d=1 then 19 else 21) 0

def allowed (m d : Nat) := m<3 ∧ d<3 ∧ (m=2 → d≠1)
instance (m d : Nat) : Decidable (allowed m d) := by unfold allowed; infer_instance

def sums (xs : List Nat) := xs.map (2*·)
def boxes (xs : List Nat) := (sums xs).map point

def test (m d : Nat) (xs : List Nat) : Bool :=
  if d=3 then probe plan (mode m) 0 false (boxes xs) [] else
  let k := (run m d).length
  decide (allowed m d ∧ xs.take (k+1) = run m d ++ [letter d]) &&
    probe plan (mode m) (mode d) true (boxes (xs.take k)) (boxes (xs.drop k))

inductive Cover where
  | leaf : Nat → Cover
  | branch : Cover → Cover → Cover

def check (m : Nat) (xs : List Nat) : Cover → Bool
  | .leaf d => test m d xs
  | .branch u v => check m (xs++[0]) u && check m (xs++[1]) v

noncomputable instance ready (w : Plan) (a : Nat) : Decidable (Ready w a) := by
  induction w generalizing a with
  | nil => exact isTrue trivial
  | cons t w ih =>
    rw [Ready]
    letI := ih (a/64)
    infer_instance

set_option maxRecDepth 12000
theorem basic :
    mode 0 = Middle.outside plan ∧ mode 2 = 0 ∧ plan.all (· < 4) = true ∧
    Ready plan (mode 0) ∧ Ready plan (mode 1) ∧ Ready plan (mode 2) := by decide +kernel

#print axioms FourPhase.Strip.basic
end FourPhase.Strip
