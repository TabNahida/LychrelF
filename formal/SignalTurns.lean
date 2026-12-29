import SignalPulse

namespace DecimalSignal
open DecimalStrip (O W ten cut)
set_option maxHeartbeats 1400000
set_option maxRecDepth 131072
variable {i j x y n r b : Nat} {u v : Nat → Nat} {m : Int}

open Middle (next high low pair)

/-- A neutral cut on a real growing input fixes the incoming low carry
one time later. This statement uses the outer boundary. -/
theorem turns (p : 0<x) (r : j≤W x) (g : DecimalStrip.factor x=10)
    (c : cut x j=neutral 10 b) : Middle.lower ten (next 10 x) j+b=1 := by
  induction j with
  | zero =>
    have y := edge p
    unfold Calm Aligned at y
    simp only [g,c,neutral] at y
    omega
  | succ j ih =>
    have e : j<W x := by omega
    have a := DecimalStrip.at_cell e
    rw [g,c] at a
    have q := before a
    obtain ⟨_,_,_,h,l⟩ := a
    have y := DecimalStrip.valid x j
    rw [g] at y
    obtain ⟨m,n⟩ := y
    have h' : high ten (next 10 x) j≤9 :=
      Nat.le_of_lt_succ (Middle.small ten _ _)
    have l' : low ten (next 10 x) j≤9 :=
      Nat.le_of_lt_succ (Middle.small ten _ _)
    have t := Middle.low_column ten (next 10 x) j
    have r₀ := Middle.either ten (n:=next 10 x) (j:=j)
    have r₁ := Middle.either ten (n:=next 10 x) (j:=j+1)
    have d : low ten (next 10 (next 10 x)) j≤9 := Nat.le_of_lt_succ (Middle.small ten _ _)
    unfold pair at t
    simp only [neutral] at h l
    by_cases k : (cut x j).a=10*b
    · have eq : cut x j=neutral 10 b :=
        DecimalStrip.equal_gate k (show (cut x j).c=b by omega)
      have w := ih (by omega) eq
      omega
    omega

def Turns (n : Nat) (u : Nat → Nat) :=
  ∀ i, i+1<53*n → mode n i=10 → u (i+1)+u i=1

theorem real_turns (p : 0<x) (r : j≤W x) (t : Observes n x j u v) : Turns n u := by
  intro i h g
  obtain ⟨d,a,_⟩ := t i (by omega)
  have l := DecimalStrip.room p i
  rw [g] at d a
  have y := turns (DecimalStrip.pos p i) (by omega) d a
  have b := congrArg DecimalStrip.Gate.c (t (i+1) h).2.1
  change Middle.lower ten (next 10 (O x i)) j = u (i+1) at b
  rwa [←b]

theorem crossings_turn :
    Turns 2 left ∧ Turns 2 right := by
  obtain ⟨a,b,s,t⟩ := sizes
  exact ⟨real_turns a (by rw [s];decide) first_reading,
    real_turns b (by rw [t];decide) second_reading⟩

end DecimalSignal
