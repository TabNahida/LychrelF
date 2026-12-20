import MidRead

/-! Construct each accepted path from the arithmetic of its columns. -/
namespace FourPhase.Middle
open Orbit Prefix Early
variable {t n : Nat}

theorem end_bot (n j : Nat) (b : size n + 1 ≤ j) : carry (dec n) j = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    have a := low_eq n j
    have d : (dec n).length ≤ j := by unfold size at b; omega
    unfold q x y at a
    rw [padded _ _ d,padded _ _ (by rw [List.length_reverse]; exact d)] at a
    have := bit_bound (dec n) j
    omega

theorem end_saved (t n j : Nat) (b : size (next n) ≤ j) : saved t n j = 0 := by
  unfold saved y
  rw [padded _ j (by rw [List.length_reverse]; exact b)]
  split <;> rfl

theorem saved_zero (p : 0 < n) (g : t/2 = δ n) : saved t n 0 = t/2 := by
  unfold saved
  split
  · omega
  · have e : δ n = 1 := by have := size_step n; unfold δ at *; omega
    rw [(end_carry p).2 e]; omega

theorem write_path {w : Plan} (p : 0 < n) (g : t/2 = δ n)
    (m : t%2 ≤ hit (next n)) (f : Path w (next n)) : Path (t::w) n := by
  obtain ⟨u,a,⟨k,b⟩,c⟩ := f
  let v (j : Nat) := encode (carry (dec n) j) (h n j) (saved t n j) (u j)
  have z (j : Nat) := decode (u j) (bit_bound (dec n) j) (show h n j ≤ 1 from bit_bound ..)
      (show saved t n j < 16 by
        have : y (next n) j < 10 := small ..
        unfold saved; split <;> omega)
  have out (j : Nat) := actual (a:=v j) (b:=v (j+1)) g (z j).1 (z (j+1)).2.1 (z j).2.2.1
  refine ⟨v,?_,⟨k+size n+size (next n)+1,?_⟩,?_⟩
  · unfold v
    rw [a,outside,(end_carry p).1,saved_zero p g,g]
    rfl
  · intro j d
    unfold v
    rw [b j (by omega),end_bot n j (by omega),end_top n j (by omega),end_saved t n j (by omega)]
    rfl
  · intro j
    apply (arc (max_sum n j)).mpr
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
    · rw [(z j).2.1,(z (j+1)).2.1]
      have := high_all n j
      have : y (next n) (j+δ n) < 10 := small ..
      omega
    · rw [(out j).1,(out j).2]
      by_cases e : hit (next n) = 1
      · right; rw [symmetric e]
      · left
        have : hit (next n) ≤ 1 := by unfold hit; split <;> decide
        omega
    · rw [(z j).1,(z (j+1)).1]
      have := low_eq n j
      have : x (next n) j < 10 := small ..
      omega
    · rw [(z (j+1)).2.2.1,(z (j+1)).2.1,keep g]
    · rw [(out j).1,(out j).2,(z j).2.2.2,(z (j+1)).2.2.2]
      exact c j

theorem path_iff {w : Plan} (p : 0 < n) (d : w.all (· < 4) = true) :
    Path w n ↔ Plays n w := by
  induction w generalizing n with
  | nil =>
    exact ⟨fun _ => trivial,fun _ => ⟨fun _ => 0,rfl,⟨0,fun _ _ => rfl⟩,fun _ => by simp [advance]⟩⟩
  | cons t w ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at d
    have i := ih (n:=next n) (by unfold next; omega) d.2
    rw [Plays,← i]
    exact ⟨read_path p d.1,fun ⟨g,m,f⟩ => write_path p g m f⟩

#print axioms FourPhase.Middle.write_path
#print axioms FourPhase.Middle.path_iff
end FourPhase.Middle
