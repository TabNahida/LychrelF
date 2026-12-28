import UniformPeriods

/-! Packing points distinguished by the next few bits.  In a single
colour class distances on the grid expand by the whole multiplier A. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3800000
variable {m : Int} {n q A D c b : Nat} {x y : Nat → Int}

namespace Grid

theorem distance (G : Grid m n q x) (band : ∀ i j, (D:Int)*(x i-x j) ≤ m)
    (i j : Nat) :
    (D:Int)*(index m n x i-index m n x j) ≤ n := by
  apply Int.le_of_mul_le_mul_left _ G.modulus
  rw [Int.mul_left_comm,G.values,Int.mul_left_comm,Int.mul_comm m]
  exact Int.mul_le_mul_of_nonneg_left (band i j) (Int.natCast_nonneg _)

theorem amplify (G : Grid m n q x) (H : Grid m n q y)
    (i j : Nat) (e : y i-y j=(A:Int)*(x i-x j)) :
    index m n y i-index m n y j=(A:Int)*(index m n x i-index m n x j) := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt G.modulus)
  rw [H.values,e,Int.mul_left_comm m,G.values,Int.mul_left_comm]

theorem colours (G : Grid m n q x) (H : Grid m n q y)
    (band : ∀ i j, (D:Int)*(y i-y j) ≤ m)
    (tag : Nat → Nat) (bound : ∀ i, tag i < c)
    (expand : ∀ i j, tag i=tag j → y i-y j=(A:Int)*(x i-x j))
    (pa : 0<A) (few : c*b<q) : D*A*b ≤ n := by
  apply Nat.le_of_not_gt
  intro short
  let f := index m n y
  obtain ⟨j,_,low⟩ := minimum f (show 0<q by omega)
  let slot (i : Nat) := (f i-f j)/(A:Int)
  have nonneg (i : Nat) (hi : i<q) : 0 ≤ slot i :=
    Int.ediv_nonneg (by have := low i hi; omega) (Int.natCast_nonneg _)
  have size (i : Nat) : slot i < (b:Int) := by
    apply Int.ediv_lt_of_lt_mul (by omega)
    apply Int.lt_of_mul_lt_mul_left _ (Int.natCast_nonneg D)
    have e : (n:Int) < D*((b:Int)*A) := by
      have h := Int.ofNat_lt.mpr short
      rw [Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_comm (A:Int)] at h
      exact h
    exact Int.lt_of_le_of_lt (H.distance band i j) e
  have unique (i k : Nat) (hi : i<q) (hk : k<q)
      (same : tag i=tag k) (eq : (slot i).toNat=(slot k).toNat) : i=k := by
    have e := G.amplify H i k (expand i k same)
    let r := index m n x i-index m n x k
    have he : slot i=slot k+r := by
      have u : f i-f j=f k-f j+(A:Int)*r := by
        unfold f r
        omega
      unfold slot
      rw [u,Int.add_mul_ediv_left _ _ (by omega)]
    have := nonneg i hi
    have := nonneg k hk
    have hr : r=0 := by omega
    exact G.inject i k hi hk (Int.sub_eq_zero.mp hr)
  have lim : q ≤ c*b := by
    apply card (fun i => c*(slot (i%q)).toNat+tag (i%q))
    · intro i
      have h : (slot (i%q)).toNat < b := by
        have := size (i%q)
        have := nonneg _ (Nat.mod_lt i (by omega))
        omega
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (bound _) _)
        (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
    · intro i k hi hk h
      rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] at h
      have sm : (slot i).toNat = (slot k).toNat := by
        rcases Nat.lt_trichotomy (slot i).toNat (slot k).toNat with lo|eq|lo
        · have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt lo)
          rw [Nat.mul_succ] at this
          have := bound i
          omega
        · exact eq
        · have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt lo)
          rw [Nat.mul_succ] at this
          have := bound k
          omega
      rw [sm] at h
      exact unique i k hi hk (by omega) sm
  omega

end Grid
end Cadence.Uniform
