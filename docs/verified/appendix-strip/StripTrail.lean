import StripPieces
import StripPaths

/-! Converting between the column path and a finite list of blocks,
ending in the all-zero padding of a decimal expansion. -/
namespace FourPhase.Strip
open Middle Prefix Early

def ZeroFrom (f : Seq) (i : Nat) := ∀ j, i ≤ j → f j=0

inductive Trail (f : Seq) : Nat → Nat → Prop where
  | done {i} : ZeroFrom f i → Trail f 2 i
  | push {m d i} : allowed m d → Matches f i (run m d) →
      Trail f d (i+(run m d).length) → Trail f m i

def Complete := ∀ m, m < 3 → ∃ c, check m [letter m] c = true

variable {f u : Seq} {i j k m d a b : Nat}

theorem necessary (complete : Complete) (h : Reads u f) (b : Bits f)
    (z : ZeroFrom f k) (s : u i = mode m) (g : m < 3) (p : f i = letter m) :
    Trail f m i := by
  suffices ∀ l j r, k ≤ j+l → u j = mode r → r < 3 → f j = letter r → Trail f r j from
    this k i m (by omega) s g p
  intro l
  induction l with
  | zero =>
    intro j r e _ _ a
    have x := z j e
    have y : r=2 := by unfold letter at a; split at a <;> omega
    rw [y]
    exact Trail.done (fun t v => z t (by omega))
  | succ l ih =>
    intro j r e v d a
    obtain ⟨c,ok⟩ := complete r d
    have w : Matches f j [letter r] := by unfold Matches; simp [seg,a]
    obtain ⟨q,m,o,s,u⟩ := covered h b v d w (by simp) ok
    have : 0 < (run r q).length := by unfold run; split <;> simp
    exact Trail.push m o (ih _ _ (by omega) s m.2.1 u)

def PathFrom (f : Seq) (i a : Nat) :=
  Spells (Middle.advance plan) a 0 (fun j => 2*f (i+j))

theorem prepend (e : b ∈ Middle.advance plan a (2*f i)) (u : PathFrom f (i+1) b) :
    PathFrom f i a := by
  obtain ⟨s,g,⟨r,p⟩,q⟩ := u
  let w : Seq := fun j => match j with
    | 0 => a
    | j+1 => s j
  refine ⟨w,rfl,⟨r+1,?_⟩,?_⟩
  · intro j h
    cases j with
    | zero => omega
    | succ j => exact p _ (by omega)
  · intro j
    cases j with
    | zero =>
      change s 0 ∈ Middle.advance plan a (2*f i)
      rw [g]; exact e
    | succ j =>
      have z := q j
      change s (j+1) ∈ Middle.advance plan (s j) (2*f (i+1+j)) at z
      rw [show i+1+j=i+j.succ by omega] at z
      exact z

theorem attach (q : Chain plan a (sums (seg f i k)) b) (s : PathFrom f (i+k) b) :
    PathFrom f i a := by
  induction k generalizing i a with
  | zero => rw [show a=b from q]; exact s
  | succ k ih =>
    rw [seg,sums,List.map_cons,Chain] at q
    obtain ⟨v,e,u⟩ := q
    rw [show i+(k+1)=i+1+k by omega] at s
    exact prepend e (ih u s)

theorem sufficient (t : Trail f m i) : PathFrom f i (mode m) := by
  induction t with
  | @done i z =>
    refine ⟨fun _ => 0,rfl,⟨0,fun _ _ => rfl⟩,?_⟩
    intro j
    dsimp only
    rw [z _ (by omega)]
    exact pair_sound (w:=plan) (a:=0) (b:=0) (x:=0) (by decide +kernel)
  | @push m d i l h _ ih =>
    have br := all_paths l
    apply attach _ ih
    rw [show seg f i (run m d).length = run m d from h]
    exact br

#print axioms FourPhase.Strip.necessary
#print axioms FourPhase.Strip.attach
#print axioms FourPhase.Strip.sufficient
end FourPhase.Strip
