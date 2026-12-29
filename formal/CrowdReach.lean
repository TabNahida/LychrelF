import CrowdGains

/-! Measure the left end of a surviving run using the same potential
as for a cut in its interior. A tip at level r is the (r+1)st cell
of a run, counting from its left end. -/
namespace DecimalRenewal
open DecimalCrowds DecimalRoots
open DecimalTypical (Frame)
open DecimalCrowds.Face
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

def color (x a : Nat) := decide (Q x a=18)

def meter (v : Nat → Frame → Nat) (x r j : Nat) :=
  let a := j-r
  3*a-(9+price v (color x a) x a)

theorem meter_range (cert : Gauge v) (p : 0<x) (xj : r≤j) :
    meter v x r j + 3*r ≤ 3*j ∧ 3*j ≤ meter v x r j + 3*r + 15 := by
  have h : price v (color x (j-r)) x (j-r) ≤ 6 :=
    cert.span _ _ (Middle.outer_pos ten p) (qb _ _) (good _ _ _)
  unfold meter
  dsimp only
  omega

theorem strip_of (bar : Bar x j r) (pos : 3≤j-r) (space : j+4≤W x) :
    Strip (color x (j-r)) x (j-r) (W x-(j+1)) := by
  obtain ⟨z,e,q,f,g⟩ := bar
  refine ⟨pos,by omega,?_⟩
  intro i lo hi
  rw [shade,color,show j-r=z+0 by omega,g 0 (by omega),
      show i=z+(i-z) by omega,g _ (by omega)]
  rcases f with h|h <;> rw [h] <;> decide

theorem same_run (bar : Bar x j r) (lo : j-r≤i) (hi : i≤j) :
    Q x i = Q x (j-r) := by
  obtain ⟨z,e,q,_,g⟩ := bar
  rw [show j-r=z+0 by omega,g _ (by omega),show i=z+(i-z) by omega,g _ (by omega)]

theorem first (edge : tip x r i) (p : 0<i-r) :
    Q x (i-r-1) ≠ Q x (i-r) := by
  intro eq
  obtain ⟨⟨z,e,q,f,g⟩,h⟩ := edge
  apply h
  refine ⟨z-1,by omega,q,f,fun k hk => ?_⟩
  cases k with
  | zero =>
    rw [show z-1+0=i-r-1 by omega,eq,show i-r=z+0 by omega,g 0 (by omega)]
  | succ k =>
    rw [show z-1+(k+1)=z+k by omega,g _ (by omega)]

theorem motion (p : 0<x) (space : i+4≤W x) (size : 10≤r)
    (old : tip x r i) (new : tip (T x) r j) (lo : i+E x≤j) (hi : j≤i+1)
    (pos : 3≤i-r) :
    color x (i-r)=color (T x) (j-r) ∧
    j-r=i-r + advance (color x (i-r)) x (i-r) := by
  let a := i-r
  let c := color x a
  have m : a+r=i := by unfold a; omega
  have o := old.1
  have z := strip_of o pos space
  have f : Fixed (Q x a) := by
    obtain ⟨b,u,q,g,h⟩ := o
    rw [show a=b+0 by omega,h 0 (by omega)]
    exact g
  have eq : Q (T x) (j-r)=Q x a := by
    rw [← same_run new.1 (i:=a+1) (by omega) (by omega)]
    exact middle (by omega) f rfl (same_run o (by omega) (by omega)) (same_run o (by omega) (by omega))
  have A : c=color (T x) (j-r) := by unfold c color; rw [eq]
  refine ⟨A,?_⟩
  have adv := advance_bounds c x a
  have t0 : sum c x a=18 := z.all _ (by omega) (by omega)
  have t1 : sum c x (a+1)=18 := z.all _ (by omega) (by omega)
  have agree : sum c (T x) (j-r)=18 := by rw [shade,eq,←shade]; exact t0
  change j-r = a+advance c x a
  by_cases h : j=i
  · subst j
    have aa : E x=0 := by omega
    have l : left c (T x) a=8+down c x a := by
      rw [(small_low c x a).1,t0]
      have := bit c x a
      omega
    have y : right c (T x) a ≤ 9 := by
      have := wh (T x) a
      unfold right
      split <;> omega
    have ca : down c x a=1 := by
      change sum c (T x) a=18 at agree
      rw [sum,l] at agree
      have := bit c x a
      omega
    have h' := (actual c pos (by omega) t0 t1).1
    unfold advance DecimalTypical.loss
    rw [aa,←h',ca]
    rfl
  · have ne : advance c x a≠0 := by
      intro zero
      have step := z.step (by omega)
      have w := plus x p
      have b := advance_bounds c x (W x-(i+1))
      change Strip c (T x) (a+advance c x a) (W x-(i+1)+advance c x (W x-(i+1))) at step
      have keep : sum c (T x) a=18 := step.all a (by omega) (by omega)
      apply first new (by omega)
      rw [show j-r-1=a by omega]
      rw [shade] at keep agree
      by_cases e : c=true
      · rw [ite_eq_left e] at keep agree
        exact keep.trans agree.symm
      · rw [ite_eq_right e] at keep agree
        omega
    omega

theorem move (cert : Gauge v) (p : 0<x) (space : i+4≤W x) (size : 10≤r)
    (old : tip x r i) (new : tip (T x) r j) (lo : i+E x≤j) (hi : j≤i+1) :
    meter v (T x) r j ≤ meter v x r i + 5*E x := by
  by_cases pos : 3≤i-r
  · obtain ⟨a,b⟩ := motion p space size old new lo hi pos
    have c := (strip_of old.1 pos space).cost cert (by omega)
    rw [←b,a] at c
    unfold meter
    dsimp only
    rw [a] at b ⊢
    omega
  unfold meter
  dsimp only
  omega

#print axioms move

end DecimalRenewal
