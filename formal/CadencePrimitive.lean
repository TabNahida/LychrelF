import CadenceFactors

/-! Uniform recovery for schedules with distinct rotations. -/
namespace Cadence
set_option maxHeartbeats 4000000
variable {g d : Nat} {R : Rhythm g}

namespace Rhythm
variable (R : Rhythm g)

theorem oddFactor {p : Nat} (hp : (p:Int) ∣ R.D) :
    ∃ z : Int, (p:Int) = 2*z+1 := by
  have odd : ¬ (2:Int) ∣ R.D := by
    have h := R.large
    unfold D B at *
    match k : R.total 0 g with
    | 0 => rw [k] at h; simp at h
    | i+1 => rw [Int.pow_succ]; omega
  have keep : ¬ (2:Int) ∣ p := fun v => odd (Int.dvd_trans v hp)
  exact ⟨(p:Int)/2,by omega⟩

theorem witness (prim : R.Primitive) :
    ∃ p h u, 3 ≤ p ∧ Gain R p h u (u+1) := by
  have pos := R.large
  have init := (R.Aband 0).1
  have miss : ¬ R.D.toNat ∣ g*(R.A 0).toNat := by
    intro e
    have v := Int.ofNat_dvd.mpr e
    rw [Int.toNat_of_nonneg (by omega),Int.natCast_mul,Int.toNat_of_nonneg (by omega)] at v
    exact R.missing prim v
  obtain ⟨p,h,u,v,w,gt,gv,uv,aw,uw,dv⟩ :=
    Arithmetic.detect (by omega) R.pos (by omega) miss
  have den := Int.ofNat_dvd.mpr dv
  rw [Int.natCast_pow,Int.toNat_of_nonneg (by omega)] at den
  have div : (p:Int) ∣ R.D := by
    rw [←Nat.add_assoc,Int.pow_succ] at den
    exact Int.dvd_trans (Int.dvd_mul_left _ _) den
  have odd := R.oddFactor div
  have first : R.A 0 = (p:Int)^u*w := by
    have x := congrArg Int.ofNat aw
    change ((R.A 0).toNat:Int) = ((p^u*w:Nat):Int) at x
    rwa [Int.toNat_of_nonneg (by omega),Int.natCast_mul,Int.natCast_pow] at x
  refine ⟨p,h,u,?_,gt,odd,⟨v,gv,uv⟩,den,⟨w,first,uw⟩,by omega⟩
  obtain ⟨z,e⟩ := odd
  omega

end Rhythm

namespace Readout
variable {b c : Int} {u : Record R} (l : Readout u b d) (r : Readout u c d)
include l r

theorem power (prim : R.Primitive) : ∃ p : Nat, 3 ≤ p ∧ (p:Int)^d ∣ b-c := by
  obtain ⟨p,h,a,lo,gain⟩ := R.witness prim
  refine ⟨p,lo,?_⟩
  cases d with
  | zero => simp
  | succ n =>
    have div := gain.spacing l r
    have e : h+(a+1-a)+(a+1)*n = h+a*n+(n+1) := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    rw [e,Int.pow_add] at div
    exact Int.dvd_trans (Int.dvd_mul_left _ _) div

theorem primitive (prim : R.Primitive) (lt : c < b) : (3:Int)^d ≤ b-c := by
  obtain ⟨p,h,dv⟩ := l.power r prim
  have high := Int.le_of_dvd (show 0 < b-c by omega) dv
  have lower : (3:Int)^d ≤ (p:Int)^d := by
    have v := Nat.pow_le_pow_left h d
    have q := Int.ofNat_le.mpr v
    rw [Int.natCast_pow,Int.natCast_pow] at q
    exact q
  exact Int.le_trans lower high

end Readout

namespace Columns
variable {b c : Int} {s : Sheet R} (l : Columns s b d) (r : Columns s c d)
include l r

theorem primitive (prim : R.Primitive) (lt : c < b) : (3:Int)^d ≤ b-c :=
  l.read.primitive r.read prim lt

theorem narrow (prim : R.Primitive) (lo : c-b < (3:Int)^d)
    (hi : b-c < (3:Int)^d) : b = c := by
  by_cases a : c < b
  · have := l.primitive r prim a
    omega
  by_cases a : b < c
  · have := r.primitive l prim a
    omega
  omega

end Columns
end Cadence
