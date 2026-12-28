import PhaseStrip

/-! All rotations at the first changing layer lie on one
translate of the same grid. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

structure FirstCycle (F : Flow a g d m) (j t n : Nat) : Prop where
  dep : j<d
  pos : 0<j
  old : F.Turn j 1
  per : First (F.Turn (j+1)) t
  big : 1<t
  ord : ∀ i, Order m (F.delta (j+1) 1 i) n

namespace Flow
variable (F : Flow a g d m)
theorem firstCycle (dep : j<d) (pos : 0<j) (old : F.Turn j 1)
    (change : ¬F.Turn (j+1) 1) : ∃ t n, FirstCycle F j t n := by
  obtain ⟨t,ht⟩ := Uniform.first (f:=F.Turn (j+1)) F.groups (F.around dep)
  obtain ⟨n,hn⟩ := denominator F.pos (F.delta (j+1) 1)
  have big : 1<t := by
    by_cases e : t=1
    · subst t; exact False.elim (change ht.hit)
    have := ht.pos
    omega
  exact ⟨t,n,dep,pos,old,ht,big,F.scalar dep old hn⟩
end Flow

namespace FirstCycle
variable (s : FirstCycle F j t n) (v : Rail F)
include s

theorem seriesOrder : n ∣ series a t := by
  have h := F.geometric s.dep s.old 0 t
  rw [Nat.pow_one,Nat.one_mul] at h
  exact (s.ord 0).divides (h.same (s.per.hit (j+1) 0 (Nat.le_refl _)))

theorem shift (u : Nat) : F.Turn j u := by
  intro l i hl
  induction u with
  | zero => exact Cong.id ..
  | succ u ih =>
    rw [←Nat.add_assoc]
    exact (s.old l _ hl).trans ih

theorem equal (i k : Nat) (e : Cong m (F.x (j+1) (i+k)) (F.x (j+1) i)) :
    F.Turn (j+1) k := by
  obtain ⟨r,hr⟩ := denominator F.pos (F.delta (j+1) k)
  have d := (F.scalar s.dep (s.shift k) hr i).divides (r:=1) (by
    rw [Int.natCast_one,Int.one_mul]
    exact e)
  intro h l le
  by_cases eq : h=j+1
  · rw [eq]
    have p := hr.kill l
    rw [Nat.dvd_one.mp d,Int.natCast_one,Int.one_mul] at p
    exact p
  exact s.shift _ h l (by omega)

theorem classes (r : Nat) : Grid m n t (fun i => F.x (j+1) (r+i)) := by
  refine ⟨F.pos,(s.ord 0).positive,?_,?_⟩
  · intro i
    have h := (F.geometric s.dep s.old r i).scale n
    rw [Nat.one_mul,Nat.pow_one] at h
    apply h.pass
    rw [Int.mul_left_comm]
    exact Int.dvd_mul_of_dvd_right (s.ord r).kill
  · intro i k hik hkt e
    have h := s.equal (r+i) (k-i) (by rw [Nat.add_assoc,Nat.add_sub_of_le (by omega)]; exact e)
    have := s.per.least _ (by omega) h
    omega

include v in
theorem divides (turn : F.Turn (j+1) l) : t ∣ l := by
  have cy := (v.repeats s.dep s.per.hit).x
  have h : F.Turn (j+1) (l%t) := by
    apply s.equal 0
    rw [←cy.roll _ (l/t),Nat.add_assoc,Nat.mod_add_div]
    exact turn _ _ (Nat.le_refl _)
  apply Nat.dvd_of_mod_eq_zero
  by_cases e : 0<l%t
  · have := s.per.least _ e h
    have := Nat.mod_lt l s.per.pos
    omega
  omega

include v in
theorem length : t ∣ g := s.divides v (F.around s.dep)

theorem middle : n ∣ (a-1)^j*wordRatio a g j (v.f j) := by
  have h := v.wordDen s.dep s.pos s.old
  apply (s.ord 0).divides
  rw [Flow.delta,Int.mul_sub]
  exact Int.dvd_sub (h.kill _) (h.kill _)

end FirstCycle
end Cadence.Uniform
