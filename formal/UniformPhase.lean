import UniformLimits

/-! A phase orbit whose order is exactly the splitting prime must
meet the exceptional carry at every phase. -/
namespace Cadence.Uniform.Rail
set_option maxHeartbeats 3900000
variable {a g d l j t q : Nat} {m : Int} {F : Flow a g d m} (v : Rail F)

theorem phases (s : Split F l j t q q) (prior : v.Repeats j t) (r : Nat) :
    Grid m q q (fun i => v.gamma j (r+t*i)) := by
  have e (i k : Nat) :
      Cong m (v.gamma j (r+t*i)-v.gamma j (r+t*k))
        (F.x (j+1) (r+t*i)-F.x (j+1) (r+t*k)) := by
    unfold gamma
    rw [prior.x.roll,prior.x.roll]
    exact ⟨v.f j (r+t*i)-v.e (j+1) (r+t*i)-(v.f j (r+t*k)-v.e (j+1) (r+t*k)),by grind⟩
  refine ⟨F.pos,(s.classes r).size,fun i => ((e i 0).scale q).pass ((s.classes r).scaled i),?_⟩
  intro u w h k y
  exact (s.classes r).apart u w h k ((e w u).same y)

include v in
theorem atLeast (s : Split F l j t q q) : 2<q := by
  have pos := s.pos
  have pa : 1<a^t := by
    have := Nat.pow_le_pow_right (show 0<a by have := F.large; omega) pos
    rw [Nat.pow_one] at this
    have := F.large
    omega
  have even : 2∣a^t := by
    cases t with
    | zero => omega
    | succ t => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd v.even _
  exact (square s.prime pa even s.closes).1

theorem meet (s : Split F l j t q q) (good : F.Good j) (prior : v.Repeats j t)
    (r : Nat) : ∃ k, ¬ v.normal j (r+t*k) := by
  have pq := v.atLeast s
  have pm := F.pos
  have dep : j<d := by have := s.depth; have := s.active; omega
  obtain ⟨i,k,_,_,gap⟩ := (v.phases s prior r).wide (by omega)
  by_cases u : v.normal j (r+t*i)
  · by_cases w : v.normal j (r+t*k)
    · have h := v.inside dep good prior r i k u w
      have hb := Int.mul_le_mul_of_nonneg_left h (show 0≤(q:Int) by omega)
      have ga := Int.mul_le_mul_of_nonneg_left gap (show 0≤2*(a:Int) by omega)
      have t1 := Int.mul_le_mul_of_nonneg_left
        (show (4:Int)≤a by have := F.large; omega) (Int.mul_nonneg
          (show 0≤(q:Int)-1 by omega) (Int.le_of_lt pm))
      have t2 := Int.mul_le_mul_of_nonneg_right (show (3:Int)≤q by omega) (Int.le_of_lt pm)
      exfalso
      grind
    · exact ⟨k,w⟩
  · exact ⟨i,u⟩

include v in
theorem reduce (s : Split F l j t q q) (good : F.Good j) (prior : v.Repeats j t) :
    F.Kills (j+1) q := by
  have dep : j<d := by have := s.depth; have := s.active; omega
  have next (r : Nat) : m ∣ (q:Int)*F.x (j+1) (r+1) := by
    obtain ⟨k,hk⟩ := v.meet s good prior r
    have z := (v.edge dep hk).2
    rw [Nat.add_right_comm] at z
    have w := s.grid (r+1) k
    rw [Flow.delta,Int.mul_sub] at w
    exact Cong.same w (Int.dvd_mul_of_dvd_right z)
  intro i
  rw [←F.cyclic _ i dep,←Nat.sub_add_cancel (show 1≤i+g by have := F.groups; omega)]
  exact next _

include v in
theorem firstLayer (s : Split F l j t q q) (good : F.Good j) (prior : v.Repeats j t) :
    q=a-1 ∧ j=1 := by
  have dep : j<d := by have := s.depth; have := s.active; omega
  have hj := s.lower
  have ha := F.large
  have kill := v.reduce s good prior
  have k1 := F.precedes dep (show 1≤j+1 by omega) kill
  obtain ⟨r,den⟩ := denominator F.pos (F.x 0)
  have h := F.ratio F.depth F.beginOne den k1
  have e := s.prime.2 (a-1) (Nat.dvd_trans (Nat.dvd_mul_left ..) h)
  have u := good.1 q (by have := s.large; omega)
    (F.precedes dep (show j≤j+1 by omega) kill)
  have eq : q=a-1 := by omega
  rw [←eq] at u
  refine ⟨eq,?_⟩
  by_cases b : 2≤j
  · have y := Nat.pow_le_pow_right (show 0<q by omega) b
    have w := Nat.mul_le_mul_right q (show 2≤q by omega)
    rw [Nat.pow_two] at y
    omega
  · omega

end Cadence.Uniform.Rail
