import MidMachine

/-! If an automaton path becomes identically zero at sufficiently
distant columns, its high carries coincide with the real ones by
backward induction. This includes all lengths shorter than the plan. -/
namespace FourPhase.Middle
open Orbit Prefix Early
variable {t n : Nat} {u : Seq}

theorem backward {P : Nat → Prop} (tail : ∃ k, ∀ j, k ≤ j → P j)
    (step : ∀ j, P (j+1) → P j) (j : Nat) : P j := by
  obtain ⟨k,z⟩ := tail
  suffices ∀ d i, k ≤ i+d → P i from this k j (by omega)
  intro d
  induction d with
  | zero => exact z
  | succ d ih =>
    intro i b
    exact step i (ih _ (by omega))

theorem end_top (n j : Nat) (b : size n ≤ j) : h n j = 0 := by
  unfold h; rw [show size n - j = 0 by omega]; rfl

theorem read_low (s : bot (u 0) = 0)
    (step : ∀ j, bot (u (j+1)) = (q n j+bot (u j))/10) (j : Nat) :
    bot (u j) = carry (dec n) j := by
  induction j with
  | zero => exact s
  | succ j ih =>
    rw [step,ih]
    have := low_eq n j
    have : x (next n) j < 10 := small ..
    omega

theorem read_top (tail : ∃ k, ∀ j, k ≤ j → u j = 0)
    (step : ∀ j, (q n j+top (u (j+1)))/10 = top (u j)) (j : Nat) :
    top (u j) = h n j := by
  apply backward (P:=fun i => top (u i) = h n i) _ _ j
  · obtain ⟨k,z⟩ := tail
    exact ⟨k+size n,fun i a => by rw [z i (by omega),end_top _ _ (by omega)]; rfl⟩
  · intro i ih
    have m := high_all n i
    have : y (next n) (i+δ n) < 10 := small ..
    rw [← step,ih]; omega

def saved (t n j : Nat) := if t/2=0 then 0 else y (next n) j

theorem keep (e : t/2 = δ n) (j : Nat) :
    saved t n (j+1) = store t (q n j) (h n (j+1)) := by
  have m := high_all n j
  have d : y (next n) (j+δ n) < 10 := small ..
  have g : δ n ≤ 1 := by have := size_step n; unfold δ; omega
  unfold saved store
  split
  · rfl
  · rw [show δ n=1 by omega] at m d; omega

theorem actual {a b j : Nat} (e : t/2 = δ n) (l : bot a = carry (dec n) j)
    (r : top b = h n (j+1)) (m : hold a = saved t n j) :
    lo a (q n j) = x (next n) j ∧ hi t a (q n j) (top b) = y (next n) j := by
  have k := low_eq n j
  have z := high_all n j
  have : x (next n) j < 10 := small ..
  have : y (next n) (j+δ n) < 10 := small ..
  unfold lo hi
  rw [l,r,m,saved]
  split
  · rw [show j+δ n=j by omega] at z this
    omega
  · exact ⟨by omega,rfl⟩

theorem read_path {w : Plan} (p : 0 < n) (d : t < 4) (f : Path (t::w) n) :
    t/2 = δ n ∧ t%2 ≤ hit (next n) ∧ Path w (next n) := by
  obtain ⟨u,a,b,c⟩ := f
  rw [outside] at a
  have start := decode (outside w) (show 0 ≤ 1 by decide) (show t/2 ≤ 1 by omega)
      (show t/2 < 16 by omega)
  have z (j : Nat) := (arc (max_sum n j)).mp (c j)
  have L := read_low (n:=n) (u:=u) (by rw [a]; exact start.1) (fun j => (z j).2.1)
  have H := read_top (n:=n) b (fun j => (z j).1.1)
  have e : t/2 = δ n := by
    have g := H 0
    rw [a,start.2.1,(end_carry p).1] at g
    exact g
  have R (j : Nat) : hold (u j) = saved t n j := by
    cases j with
    | zero =>
      rw [a,start.2.2.1,saved]
      split
      · assumption
      · have u : δ n = 1 := by have := size_step n; unfold δ at *; omega
        rw [(end_carry p).2 u]; omega
    | succ j => rw [(z j).2.2.1,H,keep e]
  have out (j : Nat) := actual e (L j) (H (j+1)) (R j)
  refine ⟨e,?_,fun j => u j / 64,by dsimp only; rw [a]; exact start.2.2.2,?_,?_⟩
  · by_cases h : t%2 = 0
    · omega
    have hit' : hit (next n) = 1 := by
      apply digits_eq
      intro j
      rw [← (out j).1,← (out j).2]
      exact (z j).1.2.resolve_left (by omega)
    omega
  · obtain ⟨k,B⟩ := b
    exact ⟨k,fun j e => by dsimp only; rw [B _ e]⟩
  · intro j
    have a := (z j).2.2.2
    rw [(out j).1,(out j).2] at a
    exact a

#print axioms FourPhase.Middle.read_top
#print axioms FourPhase.Middle.actual
#print axioms FourPhase.Middle.read_path
end FourPhase.Middle
