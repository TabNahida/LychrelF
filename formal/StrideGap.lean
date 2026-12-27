import PalEntrance

/-!
A certificate that a padded seed lies strictly between two consecutive
terms on the other trajectory at every round. In particular, equal
residues of two independent clocks are not required for separation.
-/

namespace StrideGap
open Coded Ordinary RunCertificate PalEntrance

variable {b x y t s : Nat}

def Below (p q : Quad) : Prop :=
  p.low < q.low ∧ p.mid ≤ q.mid ∧ p.high ≤ q.high

instance (p q : Quad) : Decidable (Below p q) := by
  unfold Below
  infer_instance

theorem below_eval {p q : Quad} (h : Below p q) (u : Nat) : p.eval u < q.eval u := by
  have h1 := Nat.mul_le_mul_right u h.2.1
  have h2 := Nat.mul_le_mul_right u (Nat.mul_le_mul_right u h.2.2)
  unfold Quad.eval
  have := h.1
  omega

theorem monotone (hb : 1 < b) (pos : 0 < x) (h : t ≤ s) :
    iterate hb x t ≤ iterate hb x s := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction r with
  | zero => exact Nat.le_refl _
  | succ u ih =>
    have lt := (increasing hb pos (t+u)).2
    rw [orbit_eq hb,orbit_eq hb] at lt
    exact Nat.le_trans ih (Nat.le_of_lt lt)

theorem no_hit (hb : 1 < b) (pos : 0 < x)
    (left : iterate hb x t < y) (right : y < iterate hb x (t+1)) :
    iterate hb x s ≠ y := by
  rcases Nat.lt_or_ge t s with lt | le
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le right (monotone hb pos lt))
  · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (monotone hb pos le) left)

theorem pull (hb : 1 < b) {u v : Nat} (hx : orbit b x t = u) (hy : orbit b y s = v)
    (split : ∀ i j, iterate hb u i ≠ iterate hb v j) :
    ∀ i j, iterate hb x i ≠ iterate hb y j := by
  rw [orbit_eq hb] at hx hy
  intro i j eq
  apply split (i+s) (j+t)
  rw [← hx,← hy,← iterate_sum,← iterate_sum,
      show t+(i+s) = i+(t+s) by omega,show s+(j+t) = j+(t+s) by omega,
      iterate_sum,iterate_sum hb y,eq]

variable {first : Row} {xs : List Row}

theorem rounds (hb : 1 < b) (path : chain b 2 first first xs = true) (k n : Nat) :
    iterate hb (first.num b k) ((xs.length+1)*n) = first.num b (k+2*n) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [Nat.mul_succ,iterate_sum,ih,(traverse hb (legal path) path _).1,
        Nat.mul_succ,Nat.add_assoc]

theorem separate (hb : 1 < b) (path : chain b 2 first first xs = true)
    (j : Nat) (hj : j+1 ≤ xs.length)
    (left : Below ((phase first xs j).poly b) ((first.poly b).shift b 1))
    (right : Below ((first.poly b).shift b 1) ((phase first xs (j+1)).poly b)) :
    ∀ u v, iterate hb (first.num b 0) u ≠ iterate hb (first.num b 1) v := by
  intro u v eq
  let p := xs.length+1
  have le : v ≤ p*v := Nat.le_mul_of_pos_left _ (by unfold p; omega)
  have hit : iterate hb (first.num b 0) (u+(p*v-v)) = first.num b (2*v+1) := by
    rw [iterate_sum,eq,← iterate_sum,Nat.add_sub_of_le le,Nat.add_comm (2*v) 1]
    exact rounds hb path _ _
  let k := 2*v
  obtain ⟨l,ol⟩ := along hb path k j (by omega)
  obtain ⟨r,oright⟩ := along hb path k (j+1) hj
  have la := below_eval left (b^k-1)
  have ra := below_eval right (b^k-1)
  rw [Quad.shift_eval _ hb,(meaning hb (legal path) _).2.2.1,
      (meaning hb ol _).2.2.1] at la
  rw [Quad.shift_eval _ hb,(meaning hb (legal path) _).2.2.1,
      (meaning hb oright _).2.2.1] at ra
  have ll : (phase first xs j).num b k < first.num b (k+1) :=
    Nat.lt_of_mul_lt_mul_left la
  have rr : first.num b (k+1) < (phase first xs (j+1)).num b k :=
    Nat.lt_of_mul_lt_mul_left ra
  have base : iterate hb (first.num b 0) (p*v) = first.num b k := by
    simpa [k,p] using rounds hb path 0 v
  have low : iterate hb (first.num b 0) (p*v+j) < first.num b (k+1) := by
    rw [iterate_sum,base,l]
    exact ll
  have high : first.num b (k+1) < iterate hb (first.num b 0) (p*v+j+1) := by
    rw [Nat.add_assoc,iterate_sum,base,r]
    exact rr
  exact no_hit hb (checked hb path 0).1 low high hit

end StrideGap
