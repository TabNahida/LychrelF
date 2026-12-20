import EarlyLocal

/-! A run boundary at either end has value six, a deep interior
position has value one, and all other positions have value zero.
Only a collision of two sixes can force a carry in the tenth visit. -/
namespace FourPhase.Early
open Orbit Prefix

def total (a b c : Nat) := 14*(b%2) + 8*(b/2) + a/2 + c/2
def live (f : Seq) : Seq := fun j => min 1 (counts f j)
def band (f : Seq) : Seq :=
  fun j => total (D (counts f) j) (counts f j) (counts f (j+1)) - 9*live f j

theorem values {a b c : Nat} (h : Local a b c) :
    let z := total a b c
    let d := min 1 b
    (z+min 1 a)/10=d ∧ (z+min 1 c)/10=d ∧ 9*d ≤ z ∧
    ((b=1 ∧ z-9*d=6) ∨ (b≠1 ∧ z-9*d≤1 ∧ (z-9*d=1 → a=2 ∧ c=2))) := by
  unfold total
  dsimp only
  rcases h with ⟨rfl,_,_⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> omega

theorem pair_values {f : Seq} (w : Wide f) (j : Nat) :
    let v := adj (band f) (j+1)
    (v<10 ↔ ¬(counts f j=1 ∧ counts f (j+1)=1)) ∧
    (v<10 → v≤2 ∨ v=6) := by
  have a := (values (neighbourhood w j)).2.2.2
  have b := (values (neighbourhood w (j+1))).2.2.2
  change (_ ∧ band f j = 6) ∨ (_ ∧ band f j ≤ 1 ∧ (band f j = 1 → _)) at a
  change (_ ∧ band f (j+1) = 6) ∨
    (_ ∧ band f (j+1) ≤ 1 ∧ (band f (j+1) = 1 → counts f j=2 ∧ _)) at b
  change (band f (j+1)+band f j < 10 ↔ _) ∧
    (band f (j+1)+band f j < 10 → band f (j+1)+band f j ≤ 2 ∨ band f (j+1)+band f j = 6)
  omega

theorem first_band {f : Seq} (w : Wide f) (a : f 0 = 1) : adj (band f) 0 = 6 := by
  have t := (values (neighbourhood w 0)).2.2.2
  have b : counts f 0 = 1 := a
  change (_ ∧ band f 0 = 6) ∨ (_ ∧ band f 0 ≤ 1 ∧ _) at t
  exact (t.resolve_right (fun h => h.1 b)).2

theorem free {f : Seq} (w : Wide f) (a : f 0 = 1) :
    (∀ j, adj (band f) j < 10) ↔ NoFive f := by
  rw [spaced w]
  constructor
  · exact fun h j => (pair_values w j).1.mp (h _)
  intro h j
  cases j with
  | zero => rw [first_band w a]; decide
  | succ j => exact (pair_values w j).1.mpr (h j)

theorem digits_band {f : Seq} (w : Wide f) (a : f 0 = 1) (h : NoFive f) (j : Nat) :
    adj (band f) j ≤ 2 ∨ adj (band f) j = 6 := by
  cases j with
  | zero => exact Or.inr (first_band w a)
  | succ j => exact (pair_values w j).2 ((free w a).mpr h _)

variable {n : Nat} {f : Seq}

theorem fourteen (p : 0 < n) (w : Wide f) (z : f 0 = 1)
    (e : q n = scale 7 (counts f)) (j : Nat) :
    q (next n) j = total (D (counts f) j) (counts f j) (counts f (j+1)) := by
  let d : Seq := fun j => counts f j / 2
  have b (i : Nat) : counts f i ≤ 2 := by
    have := (positions f i).1
    have := w i
    have : D (quad f) i ≤ 1 := delayed w i
    omega
  have v := fixed (n:=n) (d:=d) (fun i => by have := b i; unfold d; omega)
    (fun i => by rw [e]; unfold d scale; have := b i; omega)
  have g : δ n = 0 := by
    rw [v.growth p]; change f 0 / 2 = 0; rw [z]
  have r := v.sides j
  have k : delay d j = D (counts f) j / 2 := by cases j; simp [D,delay]; rfl
  rw [e,g,Nat.add_zero j,k] at r
  dsimp only [d,scale] at r
  unfold q total
  omega

theorem fifteen (p : 0 < n) (w : Wide f) (z : f 0 = 1)
    (e : q n = scale 7 (counts f)) : q (n2 n) = adj (band f) := by
  have r := fourteen p w z e
  have v : Valid (next n) (live f) := by
    refine ⟨fun _ => Nat.min_le_left ..,?_,?_⟩
    · intro j
      have y : delay (live f) j = min 1 (D (counts f) j) := by cases j <;> rfl
      rw [r,y]
      exact (values (neighbourhood w j)).1
    · intro j
      rw [r]
      exact (values (neighbourhood w j)).2.1
  apply v.shift (later p) (by change min 1 (f 0)=1; rw [z]; decide)
  intro j
  rw [r,band]
  have h := (values (neighbourhood w j)).2.2.1
  unfold live
  omega

#print axioms FourPhase.Early.pair_values
#print axioms FourPhase.Early.free
#print axioms FourPhase.Early.digits_band
#print axioms FourPhase.Early.fourteen
#print axioms FourPhase.Early.fifteen
end FourPhase.Early
