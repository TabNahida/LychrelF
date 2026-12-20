import MidTime

/-!
Across the successive columns of a word the boundary data are the
low carry, the high carry and (on a growth step) one high output digit.
One base-64 digit stores all three. Each step of advance traverses
the entire schedule, emitting the boundary for the next column.
-/
namespace FourPhase.Middle
open Orbit Prefix Early

def bot (a : Nat) := a%2
def top (a : Nat) := a/2%2
def hold (a : Nat) := a/4%16
def encode (l h d i : Nat) := l+2*h+4*d+64*i

theorem decode {l h d : Nat} (i : Nat) (a : l ≤ 1) (b : h ≤ 1) (c : d < 16) :
    bot (encode l h d i) = l ∧ top (encode l h d i) = h ∧
    hold (encode l h d i) = d ∧ encode l h d i / 64 = i := by
  unfold bot top hold encode
  omega

def outside : Plan → Nat
  | [] => 0
  | t::w => encode 0 (t/2) (t/2) (outside w)

def lo (a s : Nat) := (s+bot a)%10
def hi (t a s e : Nat) := if t/2=0 then (s+e)%10 else hold a
def store (t s e : Nat) := if t/2=0 then 0 else (s+e)%10
def good (t a s e : Nat) :=
  (s+e)/10 = top a ∧ (t%2 ≤ 0 ∨ lo a s = hi t a s e)
instance (t a s e : Nat) : Decidable (good t a s e) := by unfold good; infer_instance

def advance : Plan → Nat → Nat → List Nat
  | [], _, _ => [0]
  | t::w, a, s =>
    [0,1].flatMap fun e =>
      if good t a s e then
        (advance w (a/64) (lo a s + hi t a s e)).map (encode ((s+bot a)/10) e (store t s e))
      else []

theorem arc {t a s b : Nat} {w : Plan} (lim : s ≤ 18) :
    b ∈ advance (t::w) a s ↔
    good t a s (top b) ∧ bot b = (s+bot a)/10 ∧ hold b = store t s (top b) ∧
    b/64 ∈ advance w (a/64) (lo a s + hi t a s (top b)) := by
  rw [advance,List.mem_flatMap]
  constructor
  · rintro ⟨e,u,r⟩
    have h : e ≤ 1 := by simp at u; omega
    have l : (s+bot a)/10 ≤ 1 := by unfold bot; omega
    have d : store t s e < 16 := by unfold store; split <;> omega
    split at r
    · rename_i v
      obtain ⟨i,j,rfl⟩ := List.mem_map.mp r
      obtain ⟨y,z,c,k⟩ := decode i l h d
      rw [z,k]
      exact ⟨v,y,c,j⟩
    · contradiction
  · rintro ⟨e,h,m,l⟩
    refine ⟨top b, bit (by unfold top; omega), ?_⟩
    rw [ite_eq_left e]
    apply List.mem_map.mpr
    refine ⟨b/64,l,?_⟩
    rw [← h,← m]
    unfold encode bot top hold
    omega

abbrev Machine := Nat → Nat → List Nat
def Spells (E : Machine) (start finish : Nat) (f : Seq) :=
  ∃ u : Seq, u 0 = start ∧ (∃ k, ∀ j, k ≤ j → u j = finish) ∧
    ∀ j, u (j+1) ∈ E (u j) (f j)

def Path (w : Plan) (n : Nat) := Spells (advance w) (outside w) 0 (q n)

theorem max_sum (n j : Nat) : q n j ≤ 18 := by
  have : x n j < 10 := small _ _
  have : y n j < 10 := small _ _
  unfold q; omega

#print axioms FourPhase.Middle.decode
#print axioms FourPhase.Middle.arc
end FourPhase.Middle
