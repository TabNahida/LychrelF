import DecimalProject

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

variable {p q₁ q₂ : Nat → Nat}

theorem monotone_score (e : Alphabet w) (g : ∀ i, i<w.length → 0≤x i ∧ x i≤1) :
    0≤score w x ∧ score w x ≤ score w (fun _ => 1) := by
  induction w generalizing x with
  | nil => simp [score]
  | cons d w ih =>
    have h := e d List.mem_cons_self
    have t : Alphabet w := fun i p => e i (List.mem_cons_of_mem _ p)
    have v := ih t (x:=rest x) (fun i p => g (i+1) (by simpa using p))
    have u := g 0 (by simp)
    have l := products t
    have r : 0≤H w*x 0 ∧ H w*x 0≤H w := by
      rcases (show x 0=0 ∨ x 0=1 from by omega) with p|p <;> rw [p] <;>
        simp only [Int.mul_zero,Int.mul_one] <;> omega
    rw [score,score,Int.mul_one]
    change 0≤_ ∧ _≤ d*(H w+score w (fun _ => 1))
    rcases h with rfl|rfl <;> omega

def label (p : Nat → Nat) := score block (fun i => (p i : Int))/(5*C)

theorem scaling (x : Nat → Int) : 5*C ∣ score block x := by
  have g := block_smooth x
  have e : 5∣score block x := by
    change 5∣score (10::block.tail) x
    rw [score]
    exact Int.dvd_mul_of_dvd_left (by decide)
  change 2097152∣score block x at g
  change 10485760∣score block x
  omega

theorem intact (p : Nat → Nat) : 5*C*label p=score block (fun i => (p i : Int)) :=
  Int.mul_ediv_cancel' (scaling _)

theorem compressed (g : Tape 1 p) : 0≤label p ∧ 2*label p < A-B := by
  have t := monotone_score block_safe.modes (x:=fun i => (p i : Int))
    (fun i h => ⟨by omega,by have := g i h; omega⟩)
  have h : 2*score block (fun _ => 1) < (5*C)*(A-B) := by decide +kernel
  rw [←intact] at t
  rw [show 5*C=10485760 by decide] at h t
  omega

theorem label_exact (a : Tape 1 q₁) (b : Tape 1 q₂) :
    label q₁=label q₂ ↔ Matches 1 q₁ q₂ := by
  constructor
  · intro h
    apply (injective (by decide) a b).mp
    have e := congrArg (fun i => 5*C*i) h
    rw [intact,intact] at e
    simp only [potential,rounds,List.append_nil,e]
  intro h
  have e : Silent block (diff q₁ q₂) := by
    intro i r
    simp [diff,h i r]
  have g := zero_score e
  unfold diff at g
  rw [difference,←intact,←intact] at g
  rw [show 5*C=10485760 by decide] at g
  omega

end DecimalSignal
