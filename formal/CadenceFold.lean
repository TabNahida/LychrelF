import CadenceMultiple

/-! Follow the scaled numerator around the time cycle. -/
namespace Cadence.Record
open Pascal
set_option maxHeartbeats 3500000

variable {g : Nat} {R : Rhythm g} (u : Record R)

def line (i : Nat) := fun j => u.num (j+1) i

theorem along (k n i : Nat) :
    R.D^(n+1) ∣ (2:Int)^R.total i k * run R.D (u.line i) k n - u.line (i+k) n := by
  induction k generalizing n with
  | zero => simp [Rhythm.total,run]
  | succ k ih =>
    have fac : (2:Int)^R.total i (k+1) = R.a (i+k)*2^R.total i k := by
      rw [Rhythm.total,Int.pow_add,Int.mul_comm]
      rfl
    have step (n : Nat) : u.line (i+(k+1)) n =
        R.a (i+k)*(u.line (i+k) n + R.D*prev (u.line (i+k)) n) -
          R.D^(n+1)*u.L n ((i+k)%g) := by
      rw [←Nat.add_assoc]
      cases n with
      | zero =>
        simpa only [line,prev,num] using u.next 0 (i+k)
      | succ n => exact u.next (n+1) (i+k)
    have sp : R.D^n ∣ (2:Int)^R.total i k * prev (run R.D (u.line i) k) n -
        prev (u.line (i+k)) n := by
      cases n with
      | zero => simp [prev]
      | succ n => exact ih n
    obtain ⟨x,hx⟩ := ih n
    obtain ⟨y,hy⟩ := sp
    refine ⟨R.a (i+k)*(x+y)+u.L n ((i+k)%g),?_⟩
    rw [fac,run,step]
    rw [Int.pow_succ] at hx ⊢
    grind

theorem folded (n i : Nat) :
    ∃ z : Int, R.D*u.line i n + R.B*(run R.D (u.line i) g n - u.line i n) =
      R.D^(n+1)*z := by
  have a := u.along g n i
  have e : u.line (i+g) n = u.line i n := u.recur _ _
  rw [R.common,e] at a
  obtain ⟨z,h⟩ := a
  refine ⟨z,?_⟩
  unfold Rhythm.D
  unfold Rhythm.D at h
  grind

end Cadence.Record

namespace Cadence.Pascal
set_option maxHeartbeats 4500000

variable {p G J r S : Int} {n g : Nat} {x : Row}

theorem residue (near : Near p S G g) (hg : (g:Int) = G*r)
    (x : Row) (n : Nat) :
    ∃ a : Int, run S x g (n+1) - x (n+1) =
      G*S*(r*x n + p*a) := by
  obtain ⟨a,h⟩ := near x (n+1)
  simp only [prev,hg] at h
  exact ⟨a, by grind⟩

theorem leading (near : Near p S G g) (hg : (g:Int) = G*r)
    (w : Row) (agree : ∀ j, j ≤ n → x j = J*G^j * w j) :
    ∃ a : Int, run (G*S) x g (n+1) - x (n+1) =
        G*S*(J*G^(n+1))*(r*w n + p*a) := by
  have f := transfer (G*S) x (fun j => G^j * w j) J g n
    (by intro j l; rw [agree j l,Int.mul_assoc])
  obtain ⟨a,h⟩ := residue near hg w n
  refine ⟨a,?_⟩
  rw [f,scale,←Int.mul_sub,h]
  ac_rfl

end Cadence.Pascal
