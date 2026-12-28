import UniformRest

/-! The remaining order-three configuration cannot come from two
successive ordinary groups just before a disagreement. -/
namespace Cadence.Uniform.Rail
set_option maxHeartbeats 4500000
variable {a g d l j n t q : Nat} {m : Int} {F : Flow a g d m} (v : Rail F)

theorem third (a4 : a=4) (kill : F.Kills 2 3) (i : Nat) :
    ∃ w, 3*v.gamma 1 i=m*w := by
  obtain ⟨k,h⟩ := kill i
  have eq := F.first i
  subst a
  refine ⟨k+1+3*(v.f 1 i-v.e 2 i),?_⟩
  unfold gamma
  simp only [Nat.reduceAdd]
  grind

theorem scaled (a4 : a=4) (dep : 1<d) {i : Nat} {x y : Int}
    (hx : 3*v.gamma 1 i=m*x) (hy : 3*v.gamma 1 (i+1)=m*y) :
    4*x=y-1+3*(v.e 2 (i+1)+v.C 2 i+v.R 1 i) := by
  have h := v.change 1 i dep
  have eq := F.first (i+1)
  subst a
  unfold gamma at hx hy
  simp only [Nat.reduceAdd] at hx hy h
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt F.pos)
  grind

theorem threeImpossible (a4 : a=4) (dep : 1<d) (good : F.Good 1)
    (kill : F.Kills 2 3) (i : Nat) (edge : v.gamma 1 (i+1+1)=m) : False := by
  obtain ⟨x,hx⟩ := v.third a4 kill i
  obtain ⟨y,hy⟩ := v.third a4 kill (i+1)
  have u := v.scaled a4 dep hx hy
  have w := v.scaled a4 dep hy (show 3*v.gamma 1 (i+1+1)=m*3 by rw [edge,Int.mul_comm])
  have prior := v.copy F.depth (by
    intro h p e
    have := (show h=1 by omega)
    subst h
    exact good.2 p) (F.initial 1)
  have ok : v.normal 1 i := by
    apply Classical.byContradiction
    intro bad
    rw [(v.edge dep bad).1,Int.mul_comm] at hx
    have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt F.pos) hx
    omega
  have next : v.normal 1 (i+1) := by
    apply Classical.byContradiction
    intro bad
    rw [(v.edge dep bad).1,Int.mul_comm] at hy
    have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt F.pos) hy
    omega
  unfold normal at ok next
  simp only [Nat.reduceAdd] at ok next
  rw [ok] at u
  have same : v.R 1 (i+1) = v.R 1 i := prior.r i
  rw [next,same] at w
  have e := (v.bounds 2 (i+1) dep).2.2.1
  have f := (v.bounds 2 (i+1+1) dep).2.2.1
  have r := v.bounds 1 i F.depth
  unfold bit at e f
  have small : v.R 1 i=0 ∨ v.R 1 i=1 ∨ v.R 1 i=2 ∨ v.R 1 i=3 := by omega
  have either : v.e 2 (i+1)=0 ∨ v.e 2 (i+1)=1 := by omega
  rcases small with h|h|h|h <;> rcases either with k|k <;> omega

theorem previous (before : F.Before l) (s : Split F l j t q n) :
    v.Repeats j t := by
  have hj := s.active
  have hd := s.depth
  exact v.copy (by omega) (fun h ph le => (before h (by omega)).2 ph) s.old

include v in
theorem except (before : F.Before l) (s : Split F l j t q n) : n≠q := by
  intro en
  subst n
  have prior := v.previous before s
  have dep : j<d := by have := s.depth; have := s.active; omega
  have good := before _ s.active
  have a4 := v.onlyFour s good prior
  obtain ⟨eq,hj⟩ := v.firstLayer s good prior
  have e : q=3 := by omega
  clear eq
  subst j q
  have kill := v.reduce s good prior
  obtain ⟨k,hk⟩ := v.meet s good prior 2
  have edge := (v.edge dep hk).1
  rw [show 2+t*k=t*k+1+1 by omega] at edge
  exact v.threeImpossible a4 dep good kill (t*k) edge

include v in
theorem borders : F.Borders := by
  refine ⟨v.even,fun before s => v.except before s,?_⟩
  intro l j t q n before s nz
  have hj := s.active
  have hd := s.depth
  apply v.narrow (by omega) _ (v.previous before s)
  by_cases e : j+1=l
  · rw [e]; exact nz
  · exact (before (j+1) (by omega)).2 (by omega)

include v in
theorem gap : (a-1)^d ≤ m.toNat := F.powerGap v.borders

end Cadence.Uniform.Rail
