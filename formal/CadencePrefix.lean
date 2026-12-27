import CadenceCode

/-! The certified bound for an arbitrary finite prefix. -/
namespace Cadence
set_option maxHeartbeats 2400000

variable {m : Int}

def index (m : Int) (x : Nat → Int) : Nat → Nat
  | 0 => 0
  | i+1 => (x i % m).toNat + m.toNat * index m x i

theorem packed (p : 0 < m) (x : Nat → Int) (n : Nat) :
    index m x n < m.toNat^n := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    have lo := (Int.toNat_lt_toNat p).mpr (Int.emod_lt_of_pos (x n) p)
    have hi := Nat.mul_le_mul_left m.toNat ih
    rw [Nat.mul_succ] at hi
    rw [index,Nat.pow_succ,Nat.mul_comm (m.toNat^n)]
    omega

theorem unpack {x y : Nat → Int} {n : Nat} (p : 0 < m)
    (h : index m x n = index m y n) (i : Nat) (hi : i < n) : m ∣ x i - y i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [index,index] at h
    have e := congrArg (· % m.toNat) h
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ((Int.toNat_lt_toNat p).mpr (Int.emod_lt_of_pos _ p)),
        Nat.mod_eq_of_lt ((Int.toNat_lt_toNat p).mpr (Int.emod_lt_of_pos _ p))] at e
    by_cases t : i = n
    · subst i
      have l := Int.emod_nonneg (x n) (Int.ne_of_gt p)
      have r := Int.emod_nonneg (y n) (Int.ne_of_gt p)
      have xx := Int.emod_add_mul_ediv (x n) m
      have yy := Int.emod_add_mul_ediv (y n) m
      refine ⟨x n / m - y n / m,?_⟩
      rw [Int.mul_sub]
      omega
    · apply ih _ (by omega)
      rw [e] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)

theorem card {a b : Nat} (f : Nat → Nat) (lt : ∀ x, f x < b)
    (sep : ∀ x y, x < a → y < a → f x = f y → x = y) : a ≤ b := by
  have nd : ((List.range a).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j u v h w
    exact (Nat.ne_of_lt h) (sep i j (List.mem_range.mp u) (List.mem_range.mp v) w)
  have sub : (List.range a).map f ⊆ List.range b := by
    intro z h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (lt i)
  simpa using nd.length_le_of_subset sub

variable {g d : Nat} {R : Rhythm g} {L : Nat}

theorem Contrast.bound (z : Contrast R m d) (o : z.OrderAtLeast L) (p : 0 < L) :
    L^d ≤ m.toNat^g := by
  apply card (fun n => index m (z.code L d n 0) g) (fun _ => packed z.gap _ _)
  intro n k a b h
  apply z.separate o p (Nat.le_refl d) a b
  intro i
  apply Vanish.of_dvd
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < g
    · exact unpack z.gap h i hi
    · have pg := R.pos
      have q := ih (i-g) (by omega)
      rw [show i=i-g+g by omega,z.periodic,z.periodic]
      exact q

namespace Readout
variable {u : Record R} {b c : Int} (p : Readout u b d) (q : Readout u c d)

include p q

theorem gap (h : c < b) (e : 0 < d) : 2^d ≤ (b-c).toNat^g :=
  (p.diff q h e).bound (p.diff q h e).two (by decide)

theorem spread (h : c < b) (e : 0 < d) {i : Nat} (a : 2*(L:Int) ≤ R.a i)
    (l : 0 < L) : L^d ≤ (b-c).toNat^g :=
  (p.diff q h e).bound ((p.diff q h e).wide a) l

/-- Any prior interval of width w is narrow enough once 2^d > w^g. -/
theorem identify {w : Nat} (h : b-c ≤ w) (k : c-b ≤ w)
    (e : 0 < d) (wide : w^g < 2^d) : b = c := by
  by_cases bc : c < b
  · have q1 := p.gap q bc e
    have q2 := Nat.pow_le_pow_left (show (b-c).toNat ≤ w by omega) g
    omega
  by_cases cb : b < c
  · have q1 := q.gap p cb e
    have q2 := Nat.pow_le_pow_left (show (c-b).toNat ≤ w by omega) g
    omega
  omega

end Readout
end Cadence
