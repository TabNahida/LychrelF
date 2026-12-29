import SignalPrimes
import SignalMirror

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

theorem Bez.cancel (p : Bez a b) (t : b ∣ a*c) : b ∣ c := by
  obtain ⟨x,y,v⟩ := p
  obtain ⟨r,e⟩ := t
  exact ⟨r*x+c*y,by grind⟩

theorem primitive (p : 0<n) : Bez 11 (N n) := by
  have l : Bez (A^n) (N n) := by
    have u := ((base.pow n).sym.pow n)
    obtain ⟨x,y,m⟩ := u
    exact ⟨x+y,-x,by unfold N;grind⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [Int.pow_succ] at l
    exact l.of_dvd (Int.dvd_trans (show (11:Int) ∣ A by decide) (Int.dvd_mul_left _ _))

theorem charge {u v : Nat → Nat} (w : List Int) :
    score w (forcing u v)=11*score w (diff u v) := by
  suffices e : ∀ x, score w (fun i => 11*x i)=11*score w x from e _
  induction w with
  | nil => intro x; simp [score]
  | cons d w ih =>
    intro x
    rw [score,score,show rest (fun i => 11*x i)=(fun i => 11*rest x i) from rfl,ih]
    grind

variable {u v : Nat → Nat}

theorem projection (p : 0<n) (l : passes n (N n) u v) : Test n u v := by
  obtain ⟨t,w⟩ := l
  obtain ⟨k,e⟩ := w.transfer
  apply (primitive p).cancel
  rw [charge] at e
  have y := det n
  exact ⟨-k-C^n*t,by grind⟩

theorem zero_flow {z : Nat → Int} (e : Silent w z) : Flow m w z 0 0 := by
  induction w generalizing z with
  | nil => rfl
  | cons d w ih =>
    have h : z 0=0 := e 0 (by simp)
    exact ⟨0,by simp [h],ih (fun i t => e (i+1) (by simpa using t))⟩

theorem constant_flow (e : Matches n u v) : passes n m u v := by
  refine ⟨0,zero_flow ?_⟩
  intro i h; rw [len] at h
  simp [forcing,diff,e i h]

/-- The cyclic arithmetic obstruction at the odd divisor is necessary
and sufficient for a digit-valid open join in the neutral sector. -/
theorem complete (p : 0<n) (a : Tape n u) (b : Tape n v) :
    passes n (N n) u v ↔ ∃ q, Stripe n u v q :=
  ⟨fun l => (join_iff p a b).mp (projection p l),
    fun ⟨_,h⟩ => constant_flow (identical p h).1⟩

theorem equivalent (p : 0<n) (a : Tape n u) (b : Tape n v) :
    passes n (N n) u v ↔ ∀ m, passes n m u v := by
  refine ⟨?_,fun h => h _⟩
  intro h m
  exact constant_flow ((exact_test p a b).mp (projection p h))

/-- One family for all dyadic levels. Its digit-validity test fails,
but the closed integer equations modulo every older determinant power
can be solved, as can every power of every sufficiently small modulus. -/
theorem obstruction (e : Nat) :
    (∀ i : Nat, 0<i → i≤2*2^e → ∀ j : Nat, crossed (2^e) ((i : Int)^j)) ∧
    (∀ i : Nat, 0<i → i<2*2^e → ∀ j : Nat,
      crossed (2^e) ((H (rounds i)-D (rounds i))^j)) ∧
    ¬ crossed (2^e) (N (2*2^e)) := by
  obtain ⟨a,b,c⟩ := missed e
  have bits (k n : Nat) : Tape n (bit k) := by
    intro i _; unfold bit; split <;> omega
  exact ⟨a,b,fun l => c ((complete (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (bits 0 _) (bits _ _)).mp l)⟩

theorem bridge {d s t q r : Nat} (p : Joined d s t q r) :
    (d : Int)*(r-9 : Int) =
      ((d : Int)+1)*(q-9 : Int)+d*(11*((s : Int)-t)) := by
  obtain ⟨mode,_,_,_,_,⟨_,_,_,h,l⟩,e⟩ := p
  rcases mode with rfl|rfl <;> simp only [neutral,Nat.one_mul] at h l <;> omega

def potential (u : Nat → Nat) (n : Nat) :=
  score (rounds n) (fun j => (u j : Int)) % N n

theorem difference {w : List Int} (x y : Nat → Int) :
    score w (fun j => x j-y j) = score w x - score w y := by
  induction w generalizing x y with
  | nil => simp [score]
  | cons d w ih =>
    rw [score,score,score,show rest (fun j => x j-y j)=
      (fun j => rest x j-rest y j) from rfl,ih]; grind

/-- Distinct binary histories have distinct residues in the odd quotient. -/
theorem injective (p : 0<n) (a : Tape n u) (b : Tape n v) :
    potential u n=potential v n ↔ Matches n u v := by
  rw [←exact_test p a b,Test,potential,potential,
    Int.emod_eq_emod_iff_emod_sub_eq_zero,←difference]
  exact ⟨Int.dvd_of_emod_eq_zero,Int.emod_eq_zero_of_dvd⟩

end DecimalSignal
