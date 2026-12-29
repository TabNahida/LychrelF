import CrowdSurvival

/-! A run with d more gains still available moves back one level
when the preceding addition increased the width. Sum the counts before
and after this shift. Each run is charged only in its final few rows. -/
namespace DecimalRenewal
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

def Pending (v : Nat → Frame → Nat) (x r d i : Nat) :=
  tip x (r+d) i ∧ Persists v x r (i-d) d

noncomputable def stock (v : Nat → Frame → Nat) (x n r d : Nat) :=
  tally n (Pending v x r d)

def Used (y l r j : Nat) := tip y r j ∧ Marked y l j

theorem norm (e : tip x (r+d) i) : d≤i ∧ tip x r (i-d) := by
  have f := previous e (show r≤r+d by omega)
  rw [show r+d-r=d by omega] at f
  exact ⟨f.1,f.2.1⟩

theorem oldest (cert : Gauge v) (p : 0<x) (w : n+l+3≤W x)
    (size : 10≤r) (big : 10≤l) (d : Nat) (hd : d=span l-span r) :
    stock v x n r d + tally n (Used x l r) ≤ stock v x n r 0 := by
  let rest := fun i => tip x r i ∧ ¬ Marked x l i
  have bound : stock v x n r d ≤ tally n rest := by
    apply offset (k:=d)
    intro i hi e
    obtain ⟨f,g⟩ := norm e.1
    refine ⟨f,g,fun m => excludes cert p (by omega) big size g m ?_⟩
    rw [← hd]
    exact e.2
  apply Nat.le_trans (Nat.add_le_add_right bound _)
  apply tally_add
  intro i
  by_cases m : Marked x l i
  · rw [no (show ¬rest i from fun a => a.2 m),Nat.zero_add]
    exact mark_le fun z => ⟨z.1,current z.1⟩
  rw [no (show ¬Used x l r i from fun a => m a.2),Nat.add_zero]
  exact mark_le fun z => ⟨z.1,current z.1⟩

theorem earlier (cert : Gauge v) (p : 0<x) (room : i+4≤W x) (size : 10≤r)
    (next : Pending v (T x) r d i) (old : ¬Initial x (r+d) i) :
    Pending v x r (d+E x) (prior x (r+d) i) := by
  have e := inherits p (by omega) (by omega) next.1 old
  rw [Nat.add_assoc] at e
  obtain ⟨a,h⟩ := norm e
  obtain ⟨b,g⟩ := norm next.1
  have l : prior x (r+d) i ≤ i ∧ i+E x ≤ prior x (r+d) i+1 := by
    have := eb x
    unfold prior
    split <;> omega
  exact ⟨e,prepend cert p (by omega) size h g (by omega) (by omega) next.2⟩

theorem one (cert : Gauge v) (p : 0<x) (room : n+3≤W x) (size : 10≤r) (d : Nat) :
    stock v (T x) n r d ≤ stock v x n r (d+E x) + tally n (Initial x (r+d)) := by
  let old := fun i => Pending v (T x) r d i ∧ ¬Initial x (r+d) i
  have a : stock v (T x) n r d ≤ tally n old + tally n (Initial x (r+d)) := by
    apply union_bound
    intro i hi e
    by_cases b : Initial x (r+d) i
    · exact Or.inr b
    exact Or.inl ⟨e,b⟩
  apply Nat.le_trans a
  apply Nat.add_le_add_right
  apply inject (prior x (r+d))
  · intro i hi h
    exact ⟨by unfold prior; split <;> omega,earlier cert p (by omega) size h.1 h.2⟩
  intro i hi b j hj c eq
  have u (k) : prior x (r+d) k ≤ k ∧ k ≤ prior x (r+d) k+1 := by unfold prior; split <;> omega
  have := u i
  have := u j
  by_cases f : i<j
  · exact False.elim (left_gap c.1.1 b.1.1.1 f (by omega))
  by_cases g : j<i
  · exact False.elim (left_gap b.1.1 c.1.1.1 g (by omega))
  omega

theorem births (p : 0<x) (w : n≤W x) (r : Nat) :
    tally n (Fresh x r) = tally n (Fresh x (r+1)) + tally n (Initial x r) := by
  unfold tally
  rw [← acc_add]
  apply acc_eq
  intro i hi
  by_cases v : Bar (T x) i (r+1)
  · rw [no (show ¬Initial x r i from fun y => y.2.2 v),Nat.add_zero]
    have eq : Fresh x r i ↔ Fresh x (r+1) i := by
      constructor
      · intro h
        rcases retreat p (by omega : i<W x) v with a|⟨b,s,t⟩
        · obtain ⟨b,f,g⟩ := a
          exact False.elim (apart (at_idx g (i:=i) (by omega) (by omega))
            (live_at h.2 (by omega) (by omega)))
        exact ⟨v,by rwa [show i-(r+1)=b by omega]⟩
      · intro h
        obtain ⟨b,e,_⟩ := v
        exact ⟨bar_small h.1 (by omega),fun j hj => live_at h.2 (by omega) (by omega)⟩
    rw [eq]
  rw [no (show ¬Fresh x (r+1) i from fun z => v z.1),Nat.zero_add]
  have e : Fresh x r i ↔ Initial x r i := ⟨fun z => ⟨z,z.1,v⟩,And.left⟩
  rw [e]

theorem initial_count (p : 0<x) (w : n≤W x) (d r : Nat) :
    acc d (fun j => tally n (Initial x (r+j))) + tally n (Fresh x (r+d)) =
      tally n (Fresh x r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [acc_next,← Nat.add_assoc r,births p w (r+d)] at *
    omega

theorem shift (d : Nat) (f : Nat → Nat) :
    acc d (fun i => f (i+1)) + f 0 = acc d f + f d := by
  induction d with
  | zero => simp
  | succ d ih => rw [acc_next,acc_next f]; omega

theorem budget (n x r d : Nat) :
    acc d (stock v x n r) + tally n (hole x r) ≤ tally n (hole x (r+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [acc_next,← Nat.add_assoc r,splitRow]
    have a : stock v x n r d ≤ tally n (tip x (r+d)) :=
      enlarge fun _ _ z => z.1
    omega

theorem debit (cert : Gauge v) (p : 0<x) (room : n+l+3≤W x) (size : 10≤r) (big : 10≤l)
    (h : Nat) (hd : h=span l-span r) :
    acc h (stock v (T x) n r) + E x*tally n (Used x l r) + tally n (Fresh x (r+h)) ≤
      acc h (stock v x n r) + tally n (Fresh x r) := by
  have f := acc_le (n:=h) fun j _ => one cert p (n:=n) (by omega) size j
  rw [acc_add] at f
  have g := initial_count p (n:=n) (by omega) h r
  rcases (show E x=0 ∨ E x=1 by have := eb x; omega) with e|e
  · simp only [e,Nat.add_zero,Nat.zero_mul] at f ⊢
    have z : acc h (fun j => stock v x n r j) = acc h (stock v x n r) := rfl
    omega
  have m := oldest cert p room size big h hd
  have b := shift h (stock v x n r)
  rw [e,Nat.one_mul]
  rw [e] at f
  omega

noncomputable def cost (x n t l r : Nat) :=
  sample x t fun y => tally n (Used y l r)

theorem charged (cert : Gauge v) (p : 0<x) (room : n+l+3≤W x) (size : 10≤r) (big : 10≤l)
    (t h : Nat) (hd : h=span l-span r) :
    cost x n t l r + totalAt x n t (r+h) Fresh ≤ n + totalAt x n t r Fresh := by
  suffices b : acc h (stock v (O x t) n r) + cost x n t l r + totalAt x n t (r+h) Fresh ≤
      n + totalAt x n t r Fresh by omega
  induction t with
  | zero =>
    have a := budget (v:=v) n x r h
    have := limit n (hole x (r+h))
    rw [show O x 0=x from rfl]
    simp only [cost,sample,totalAt,area,acc_zero,Nat.add_zero]
    omega
  | succ t ih =>
    have w := (width_between x t).1
    have b := debit cert (ow x t p) (n:=n) (l:=l) (by omega) size big h hd
    unfold cost totalAt area at *
    dsimp only at ih
    simp only [sample_next,acc_next,succ]
    omega

#print axioms charged

end DecimalRenewal
