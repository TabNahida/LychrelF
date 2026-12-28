import UniformPrimes

/-! Find the first layer that can distinguish a prime number of rotations. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 3600000
variable {a g d j l u t q n p : Nat} {m : Int}

namespace Flow
variable (F : Flow a g d m)

def delta (l t i : Nat) := F.x l (i+t) - F.x l i

theorem move (dep : j < d) (old : F.Turn j t) (i r : Nat) :
    Cong m (F.delta (j+1) t (i+r)) ((a:Int)^r*F.delta (j+1) t i) := by
  induction r with
  | zero => simp [Cong]
  | succ r ih =>
    have v := ((F.step j (i+r+t) dep).sub (F.step j (i+r) dep))
    have w := (old j (i+r) (Nat.le_refl _)).sub (Cong.id m (F.x j (i+r)))
    rw [Int.sub_self] at w
    have h := (ih.add w).scale a
    rw [Int.pow_succ]
    rw [delta,show i+r.succ+t=i+r+t+1 by omega,←Nat.add_assoc]
    apply v.trans
    apply h.adjust
    · unfold delta; grind
    · grind

theorem scalar {s : Nat} (dep : j < d) (old : F.Turn j t)
    (den : Den m (F.delta (j+1) t) s) (i : Nat) :
    Order m (F.delta (j+1) t i) s := by
  refine ⟨den.pos,fun _ => den.kill _,?_⟩
  intro r h
  apply den.least
  intro k
  have roll (y : Nat) : F.delta (j+1) t (k+g*y) = F.delta (j+1) t k := by
    induction y with
    | zero => simp
    | succ y ih =>
      unfold delta at ih ⊢
      rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_right_comm _ g t,
          F.cyclic _ _ dep,F.cyclic _ _ dep,ih]
  have hi := Nat.mul_le_mul_right i F.groups
  have le : i ≤ k+g*i := by omega
  rw [←roll i,←Nat.add_sub_of_le le]
  apply ((F.move dep old i _).scale r).pass
  rw [Int.mul_left_comm]
  exact Int.dvd_mul_of_dvd_right (h 0)

theorem geometric (dep : j < d) (old : F.Turn j t) (i r : Nat) :
    Cong m (F.delta (j+1) (t*r) i)
      ((series (a^t) r:Int)*F.delta (j+1) t i) := by
  induction r with
  | zero => simp [delta,series,Cong]
  | succ r ih =>
    have h := ((F.move dep old i (t*r)).add ih)
    apply h.adjust
    · rw [Nat.mul_succ]
      unfold delta
      rw [←Nat.add_assoc]
      grind
    · have e : series (a^t) r.succ = a^(t*r)+series (a^t) r := by
        simpa [series,Nat.pow_mul,Nat.add_comm] using seriesAdd (a^t) 1 r
      rw [e,Int.natCast_add,Int.natCast_pow]
      grind

end Flow

/-- The layer j+1 changes under a shift by t groups. It repeats
after t*q groups, q prime. All shallower layers repeat after t. -/
structure Split (F : Flow a g d m) (l j t q n : Nat) : Prop where
  depth : l ≤ d
  active : j < l
  pos : 0<t
  prime : Simple q
  top : ∀ z, Simple z → z ∣ t*q → z ≤ q
  full : F.Turn l (t*q)
  old : F.Turn j t
  large : 1<n
  order : ∀ i, Order m (F.delta (j+1) t i) n

namespace Flow
variable (F : Flow a g d m)

theorem initial (t : Nat) : F.Turn 1 t := by
  intro h i hi
  apply Cong.of_eq
  rcases (show h=0 ∨ h=1 by omega) with e|e
  · simp [e,F.empty]
  · rw [e]
    apply Int.eq_of_mul_eq_mul_left (show (a:Int)-1 ≠0 by have := F.large; omega)
    rw [F.first,F.first]

theorem split (hl : l ≤ d) (no : ¬F.Turn l 1) :
    ∃ j t q n, Split F l j t q n := by
  obtain ⟨u,hu⟩ := Uniform.first (f:=F.Turn l) F.groups (F.around hl)
  have ul : 1<u := by
    by_cases e : u=1
    · exact False.elim (no (e ▸ hu.hit))
    · have := hu.pos; omega
  obtain ⟨q,sq,dq,top⟩ := largest ul
  obtain ⟨t,et⟩ := dq
  rw [Nat.mul_comm] at et
  subst u
  have tq := sq.1
  have pt : 0<t := by by_cases e : t=0; simp [e] at ul; omega
  have short : ¬F.Turn l t := by
    intro h
    have := hu.least t pt h
    have := Nat.mul_le_mul_left t (show 2 ≤ q from tq)
    omega
  let bad (k : Nat) := ¬F.Turn k t
  have pl : 0<l := by
    by_cases e : l=0
    · exact False.elim (short (fun h i hi => F.initial t h i (by omega)))
    · omega
  obtain ⟨w,hw⟩ := Uniform.first (f:=bad) pl short
  cases w with
  | zero => exact False.elim (Nat.not_lt_zero _ hw.pos)
  | succ j =>
    have jl := hw.least l pl short
    have old : F.Turn j t := by
      by_cases z : j=0
      · exact fun h i hi => F.initial t h i (by omega)
      · apply Classical.byContradiction
        intro h
        have := hw.least j (by omega) h
        omega
    obtain ⟨n,den⟩ := denominator F.pos (F.delta (j+1) t)
    have big : 1<n := by
      by_cases z : n=1
      · apply False.elim
        apply hw.hit
        intro h i hi
        by_cases e : h=j+1
        · rw [e]
          have := den.kill i
          simpa only [z,Int.natCast_one,Int.one_mul,Flow.delta,Cong] using this
        · exact old h i (by omega)
      · have := den.pos; omega
    exact ⟨j,t,q,n,hl,jl,pt,sq,top,hu.hit,old,big,F.scalar (by omega) old den⟩

end Flow

namespace Split
variable {F : Flow a g d m} (s : Split F l j t q n)
include s
theorem lower : 0<j := by
  by_cases e : j=0
  · have w := s.order 0
    rw [e] at w
    have h := w.divides (r:=1) (by
      rw [Int.natCast_one,Int.one_mul]
      exact F.initial t 1 0 (by omega))
    have := Nat.dvd_one.mp h
    have := s.large
    omega
  · omega

theorem closes : n ∣ series (a^t) q := by
  have e := F.geometric (show j<d by have := s.active; have := s.depth; omega) s.old 0 q
  exact (s.order 0).divides (e.same (s.full (j+1) 0 s.active))

theorem separated (i u v : Nat) (uv : u<v) (vq : v<q) :
    ¬ Cong m (F.x (j+1) (i+t*v)) (F.x (j+1) (i+t*u)) := by
  intro h
  have e := F.geometric (show j<d by have := s.active; have := s.depth; omega) s.old (i+t*u) (v-u)
  rw [Flow.delta, Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le (by omega)] at e
  have k := (s.order (i+t*u)).divides (e.same h)
  exact minPeriod s.prime s.large s.closes (by omega : 0<v-u) (by omega) k

theorem grid (i k : Nat) : m ∣ (n:Int)*F.delta (j+1) (t*k) i := by
  have e := F.geometric (show j<d by have := s.active; have := s.depth; omega) s.old i k
  apply (e.scale n).pass
  rw [Int.mul_left_comm]
  exact Int.dvd_mul_of_dvd_right (s.order i).kill

end Split
end Cadence.Uniform
