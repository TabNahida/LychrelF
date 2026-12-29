import ResetResidue

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


open Middle (pair)
open DecimalSignal (At)

def inside (x : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 19*inside x r + pair ten x (r+1)

theorem inside_bound (x n : Nat) : inside x n < 19^n := by
  induction n with
  | zero => simp [inside]
  | succ n ih =>
    rw [inside,Nat.pow_succ]
    have := at_most x (n+1)
    omega

theorem inside_read (s : inside x n=inside y n) :
    ∀ i, i<n → pair ten x (i+1)=pair ten y (i+1) := by
  induction n with
  | zero => intro i r; omega
  | succ n ih =>
    rw [inside,inside] at s
    have := at_most x (n+1)
    have := at_most y (n+1)
    intro i r
    by_cases h : i=n
    · subst i; omega
    exact ih (by omega) i (by omega)

/-- Pigeonhole at any strictly increasing choice of gains. Once
the middle pairs agree, all future sums and both readings agree. -/
theorem sampled (p : 0<x) (a : n+2≤W x) (l : ∀ t, At (O x t) (n+2))
    (g : Nat → Nat) (e : ∀ i, 5≤g i ∧ F x (g i)=10) :
    ∃ i k, i<k ∧ k≤19^n ∧
      ∀ t, Same (n+2) (O x (g i+t)) (O x (g k+t)) ∧
        F x (g i+t)=F x (g k+t) ∧ K x (n+2) (g i+t)=K x (n+2) (g k+t) := by
  obtain ⟨i,k,r,h,b⟩ :=
    twice (fun t => inside (O x (g t)) n) (fun t => inside_bound (O x (g t)) n)
  have u (m t) : At (O (O x m) t) (n+2) := by
    simpa only [O,←Middle.shift] using l (m+t)
  have fg (i) : n+2≤W (O x (g i)) := Nat.le_trans a (DecimalStrip.room p _)
  have z := omit_ends (DecimalStrip.pos p _) (DecimalStrip.pos p _)
    (fg i) (fg k) (l _) (l _) (e i).2 (e k).2
    (after_gain p a l (e i).1) (after_gain p a l (e k).1) (inside_read b)
  refine ⟨i,k,r,h,fun t => ?_⟩
  have m := exact_future (DecimalStrip.pos p _) (DecimalStrip.pos p _)
    (fg i) (fg k) (u _) (u _) z t
  simpa only [F,K,O,←Middle.shift] using m

theorem uniform (p : 0<x) (a : n+2≤W x) (l : ∀ t, At (O x t) (n+2)) :
    ∃ i k, i<k ∧ k≤5*19^n+9 ∧ ∀ t,
        Same (n+2) (O x (i+t)) (O x (k+t)) ∧
        F x (i+t)=F x (k+t) ∧ K x (n+2) (i+t)=K x (n+2) (k+t) := by
  have ex (i) : ∃ k, 5*i+5≤k ∧ k≤5*i+9 ∧ F x k=10 := by
    obtain ⟨r,h,s⟩ := DecimalStrip.next_gain p (5*i+5)
    exact ⟨_,by omega,by omega,s⟩
  let g i := Classical.choose (ex i)
  have ge (i) : 5*i+5≤g i ∧ g i≤5*i+9 ∧ F x (g i)=10 := Classical.choose_spec (ex i)
  obtain ⟨i,k,u,v,m⟩ := sampled p a l g (fun i => ⟨by have := ge i; omega,(ge i).2.2⟩)
  have := ge i
  have := ge k
  exact ⟨g i,g k,by omega,by omega,m⟩

/-- The first row of each 53-step block is a gain. -/
theorem blocks (p : 0<x) (a : n+2≤W x) (l : ∀ t, At (O x t) (n+2))
    (g : ∀ i, F x (53*(i+1))=10) :
    ∃ i k, i<k ∧ k≤19^n ∧ ∀ t,
      K x (n+2) (53*(i+1)+t)=K x (n+2) (53*(k+1)+t) := by
  obtain ⟨i,k,r,h,e⟩ := sampled p a l (fun i => 53*(i+1)) (fun i => ⟨by omega,g i⟩)
  exact ⟨i,k,r,h,fun t => (e t).2.2⟩

end DecimalReset
