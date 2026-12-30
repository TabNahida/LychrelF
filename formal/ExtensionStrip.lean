import ExtensionCone

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

variable {S : Sheet}

/-- The initial condition includes all the zeros past the ordinary input.
Only local column tests and the outer edge are imposed at later times. -/
structure From (x : Nat) (S : Sheet) : Prop where
  start : ∀ j, S.Q 0 j=pair ten x j
  edge_ok : ∀ i, edge S i
  checks : ∀ i j, cell S i j

theorem source (p : 0<x) : From x (actual x) :=
  ⟨fun _ => rfl,real_edge p,real_cell p⟩

theorem From.cone (c : From x S) (n : Nat) : Cone x n S :=
  ⟨fun j _ => c.start j,fun i _ => c.edge_ok i,fun i _ j _ => c.checks i j⟩

theorem From.literal (c : From x S) (p : 0<x) (i j : Nat) :
    S.D i=factor (O x i) ∧ S.G i j=cut (O x i) j ∧ S.Q i j=pair ten (O x i) j := by
  have r := c.cone (i+j+1)
  have l : j<Side x (i+j+1) i := by unfold Side;omega
  obtain ⟨a,b⟩ := r.data p (show i<i+j+1 by omega)
  exact ⟨a,b j l,r.identify p (by omega) l⟩

theorem From.unique (c : From x S) (p : 0<x) : S=actual x := by
  cases S
  unfold actual
  congr
  · funext i;exact (c.literal p i 0).1
  · funext i j;exact (c.literal p i j).2.1
  · funext i j;exact (c.literal p i j).2.2

theorem From.marked (c : From x S) (p : 0<x) (i : Nat) :
    (∃ j, warning S i j) ↔ avoids x i := by
  constructor
  · rintro ⟨j,h⟩
    have d := c.cone (i+1)
    apply (d.detect p (Nat.lt_succ_self i)).mp
    refine ⟨j,?_,h⟩
    rw [d.width p (Nat.le_succ i)]
    by_cases a : W (O x i)<j
    · rw [warning,(c.literal p i j).2.1,DecimalStrip.past_cut (DecimalStrip.pos p i) a] at h
      exact False.elim (h (Or.inl ⟨rfl,rfl⟩))
    omega
  intro h
  obtain ⟨j,_,r⟩ := ((c.cone (i+1)).detect p (Nat.lt_succ_self i)).mpr h
  exact ⟨j,r⟩

theorem all_steps :
    VanLandingham.Lychrel 10 x ↔ 0<x ∧ ∀ i, avoids x i := by
  constructor
  · rintro ⟨p,t⟩
    exact ⟨p,fun i => t _ (Nat.succ_pos i)⟩
  rintro ⟨p,t⟩
  refine ⟨p,?_⟩
  rintro (_|i) h
  · omega
  exact t i

theorem extend :
    VanLandingham.Lychrel 10 x ↔ 0<x ∧ ∃ S, From x S ∧ ∀ i, ∃ j, warning S i j := by
  rw [all_steps]
  constructor
  · rintro ⟨p,t⟩
    exact ⟨p,actual x,source p,fun i => ((source p).marked p i).mpr (t i)⟩
  rintro ⟨p,S,c,w⟩
  exact ⟨p,fun i => (c.marked p i).mp (w i)⟩

/-- One finite input must work at arbitrarily large times. The sheets
themselves need not be supplied compatibly. -/
theorem compact :
    VanLandingham.Lychrel 10 x ↔ ∀ n, Seed x n := by
  rw [all_steps]
  constructor
  · rintro ⟨p,t⟩ n
    exact finite_exact.mpr ⟨p,fun i _ => t i⟩
  intro h
  exact ⟨(finite_exact.mp (h 0)).1,fun i =>
    (finite_exact.mp (h (i+1))).2 i (Nat.lt_succ_self i)⟩

theorem reduce_time (s : Seed x n) (l : m≤n) : Seed x m := by
  obtain ⟨p,h⟩ := finite_exact.mp s
  exact finite_exact.mpr ⟨p,fun i t => h i (by omega)⟩

/-- The sequence of finite solutions need not be nested. The set of
candidate inputs must be bounded, and passing longer tests must imply
passing shorter ones for the same input. -/
theorem pigeon (P : Nat → Nat → Prop)
    (lower : ∀ x n m, P x n → m≤n → P x m) (b : Nat)
    (h : ∀ n, ∃ x, x≤b ∧ P x n) : ∃ x, x≤b ∧ ∀ n, P x n := by
  induction b with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    intro n
    obtain ⟨x,l,p⟩ := h n
    rwa [show 0=x by omega]
  | succ b ih =>
    by_cases s : ∀ n, P (b+1) n
    · exact ⟨b+1,Nat.le_refl _,s⟩
    have w : ∃ n, ¬P (b+1) n := by
      apply Classical.byContradiction
      intro q
      exact s fun n => Classical.byContradiction fun p => q ⟨n,p⟩
    obtain ⟨n,a⟩ := w
    have v : ∀ k, ∃ x, x≤b ∧ P x k := by
      intro k
      obtain ⟨x,z,r⟩ := h (n+k)
      have neq : x≠b+1 := by
        intro e
        subst x
        exact a (lower _ _ _ r (by omega))
      exact ⟨x,by omega,lower _ _ _ r (by omega)⟩
    obtain ⟨x,u,t⟩ := ih v
    exact ⟨x,by omega,t⟩

theorem bound (x b : Nat) : W x≤b ↔ x≤10^b-1 := by
  have z : 0<10^b := Nat.pow_pos (by decide)
  constructor
  · intro w
    have e := Nat.pow_le_pow_right (n:=10) (by decide) w
    have a : x<10^W x := Middle.within ten x
    omega
  intro w
  exact Middle.length_limit ten (by omega)

theorem uniformly (P : Nat → Nat → Prop)
    (lower : ∀ x n m, P x n → m≤n → P x m) (b : Nat) :
    (∃ x, W x≤b ∧ ∀ n, P x n) ↔ ∀ n, ∃ m x, n≤m ∧ W x≤b ∧ P x m := by
  constructor
  · rintro ⟨x,h,v⟩ n
    exact ⟨n,x,Nat.le_refl _,h,v n⟩
  intro h
  obtain ⟨x,r,t⟩ := pigeon P lower (10^b-1) (fun n => by
    obtain ⟨m,x,l,u,s⟩ := h n
    exact ⟨x,(bound _ _).mp u,lower _ _ _ s l⟩)
  exact ⟨x,(bound _ _).mpr r,t⟩

theorem uniform_width (b : Nat) :
    (∃ x, W x≤b ∧ VanLandingham.Lychrel 10 x) ↔
      ∀ n, ∃ m x, n≤m ∧ W x≤b ∧ Seed x m := by
  simp only [compact]
  exact uniformly Seed (fun _ _ _ => reduce_time) b

end DecimalExtension
