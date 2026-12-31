import CrowdBalance

/-! Count only the cells actually marked before a birth, then sort
them by the exact length of the run ending there. -/
namespace DecimalRenewal
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

/-- At distance h we need to survive only the remaining part of the
horizon. Multiple lengths on one source row still buy just one cell. -/
def Claim (x l h j : Nat) : Prop :=
  ∃ r, 10≤r ∧ r≤l ∧ span l≤h+span r ∧ Shadow x r h j

def Reserve (x l j y : Nat) : Prop :=
  ∃ t h, 0<h ∧ h≤span l ∧ W (O x t)+span l=y+h ∧ Claim (O x t) l h j

theorem unique_cell (cert : Gauge v) (p : 0<x) (room : j+l+4≤W x)
    (before : s<t) (hb : h≤span l) (age : W (O x t)+k=W (O x s)+h)
    (first : Claim (O x s) l k j) (last : Claim (O x t) l h j) : False := by
  obtain ⟨r,lb,ub,b,_,⟨⟨a,e,solid⟩,_⟩,u,w⟩ := first
  obtain ⟨m,_,_,_,other⟩ := last
  let d := h-k
  have step := laterWidth x (show s ≤ s+1 by omega)
  have base := (width_between x (s+1)).1
  have order := laterWidth x (show s≤t by omega)
  have eq : O (O x (s+1)) (t-(s+1))=O x t := by
    have z : O x (s+1+(t-(s+1)))=O (O x (s+1)) (t-(s+1)) :=
      VanLandingham.append_at ten rfl _
    rw [show s+1+(t-(s+1))=t by omega] at z
    exact z.symm
  rw [←succ] at solid
  rw [←eq] at other
  exact mixed cert (ow x (s+1) p) (by omega) lb (d:=d) (by unfold d; omega)
    (by rw [eq]; unfold d; omega) (by unfold d; omega) solid (by omega) (by omega) other

theorem count_marked (p : 0<x) (j l : Nat) :
    tally (W (O x t)+span l) (Reserve x l j) ≤
      span l + sample x t (fun y => mark (Marked y l j)) := by
  induction t with
  | zero =>
    have z : tally (W x) (Reserve x l j) = 0 := by
      apply blank
      rintro y hy ⟨u,h,_,b,e,_⟩
      have := (width_between x u).1
      omega
    have := segment (Reserve x l j) (show W x ≤ W x+span l by omega)
    change tally (W x+span l) _ ≤ span l + 0
    omega
  | succ t ih =>
    rw [sample_next,succ,plus _ (ow x t p)]
    rcases (show E (O x t)=0 ∨ E (O x t)=1 by have := eb (O x t); omega) with e|e
    · simpa only [e,Nat.zero_mul,Nat.add_zero] using ih
    rw [e,Nat.one_mul,show W (O x t)+1+span l=W (O x t)+span l+1 by omega,addone,
        ← Nat.add_assoc]
    apply Nat.add_le_add ih
    apply mark_le
    rintro ⟨u,h,hp,b,w,r,_,_,_,g⟩
    have time : t ≤ u := by
      by_cases a : u ≤ t
      · have := laterWidth x a
        omega
      omega
    have eq : O (O x t) (u-t)=O x u := by
      have z : O x (t+(u-t))=O (O x t) (u-t) := VanLandingham.append_at ten rfl _
      rw [show t+(u-t)=u by omega] at z
      exact z.symm
    refine ⟨u-t,h,hp,b,?_,r,?_⟩
    · rw [eq]; omega
    · rwa [eq]

theorem marked_cost (cert : Gauge v) (p : 0 < x) (room : j+l+4 ≤ W x) :
    area t (span l) (fun s k => Claim (O x s) l (k+1) j) ≤
      span l + sample x t (fun y => mark (Marked y l j)) := by
  apply Nat.le_trans _ (count_marked p j l)
  apply place (fun s k => W (O x s)+span l-(k+1))
  · intro s st k hk a
    have := laterWidth x (show s ≤ t by omega)
    exact ⟨by omega,s,k+1,by omega,hk,by omega,a⟩
  · intro s st a ha first u ut b hb last e
    by_cases h : s < u
    · exact False.elim (unique_cell cert p room h hb (by omega) first last)
    by_cases k : u < s
    · exact False.elim (unique_cell cert p room k ha (by omega) last first)
    have eq : s=u := by omega
    subst u
    exact ⟨rfl,by omega⟩

noncomputable def awards (x l n : Nat) :=
  acc (span l) fun k => tally n (Claim x l (k+1))

theorem flexible (cert : Gauge v) (p : 0 < x) (w : 2*n+2 ≤ W x)
    (small : l<n) (t : Nat) :
    acc t (fun s => awards (O x s) l n) ≤ span l*n + sheet x n t l Marked := by
  have a := acc_le (n:=n) (fun j hj =>
    marked_cost (t:=t) cert p (show j+l+4 ≤ W x by omega))
  rw [acc_add, acc_const,Nat.mul_comm n] at a
  have b : acc n (fun j => sample x t (fun y => mark (Marked y l j))) = sheet x n t l Marked := by
    unfold sheet sample tally
    rw [acc_swap]
    exact acc_eq fun i _ => acc_mul n _ _
  rw [b] at a
  suffices h : acc t (fun s => awards (O x s) l n) =
      acc n (fun j => area t (span l) (fun s k => Claim (O x s) l (k+1) j)) by
    rwa [h]
  unfold area awards tally
  rw [acc_swap n t]
  exact acc_eq fun i _ => acc_swap _ _ _

noncomputable def fees (x l n : Nat) :=
  acc (span l) fun k => tally n (Shadow x l (k+1))

theorem allocation (cert : Gauge v) (p : 0 < x) (w : 2*n+2 ≤ W x) (size : 10 ≤ l)
    (small : l<n) (t : Nat) :
    acc t (fun s => fees (O x s) l n) ≤ span l*n + sheet x n t l Marked := by
  apply Nat.le_trans _ (flexible cert p w small t)
  apply acc_le
  intro s _
  apply acc_le
  intro k _
  exact enlarge fun _ _ z => ⟨l,size,Nat.le_refl _,by omega,z⟩

theorem covered (x n l k : Nat) :
    tally n (fun j => Marked x l j ∧ hole x (10+k) j) ≤
    tally n (hole x 10)+acc k (fun i => tally n (Used x l (10+i))) := by
  induction k with
  | zero =>
    rw [acc_zero,Nat.add_zero]
    exact enlarge fun _ _ h => h.2
  | succ k ih =>
    rw [acc_next,←Nat.add_assoc (tally _ _)]
    apply Nat.le_trans _ (Nat.add_le_add_right ih _)
    apply union_bound
    intro j hj m
    by_cases h : Bar x j (10+k)
    · exact Or.inr ⟨⟨h,m.2⟩,m.1⟩
    exact Or.inl ⟨m.1,h⟩

theorem partition (cert : Gauge v) (p : 0<x) (space : n+(10+k)+3≤W x) (t : Nat) :
    sheet x n t (10+k) Marked ≤
      sheet x n t 10 hole + acc k (fun i => cost x n t (10+k) (10+i)) := by
  have h (s : Nat) :
      tally n (Marked (O x s) (10+k)) ≤
      tally n (hole (O x s) 10)+acc k (fun i => tally n (Used (O x s) (10+k) (10+i))) := by
    have w := (width_between x s).1
    apply Nat.le_trans _ (covered (O x s) n (10+k) k)
    exact enlarge fun i hi m => ⟨m,closed cert (ow x s p) (by omega) (by omega) m⟩
  unfold sheet cost sample
  have b := acc_le (n:=t) fun s _ => Nat.mul_le_mul_left (E (O x s)) (h s)
  simp only [Nat.mul_add,←acc_mul,acc_add] at b
  rw [acc_swap k t]
  exact b

def delay (k : Nat) := (3*k+6)/7

theorem delayed (k : Nat) : span (10+k)=delay k := by unfold delay span; omega

noncomputable def C (x n t i : Nat) := totalAt x n t (10+i) Fresh
noncomputable def J (x n t i : Nat) := totalAt x n t (10+i) Initial
noncomputable def F (x n t k : Nat) := acc k (C x n t)
noncomputable def H (x n t : Nat) := sheet x n t 10 hole

theorem delta (x n t k : Nat) : F x n t (k+1)=F x n t k + C x n t k := rfl

theorem difference (p : 0<x) (w : n≤W x) (t i : Nat) :
    C x n t i=C x n t (i+1)+J x n t i := by
  unfold C J totalAt area
  rw [←acc_add]
  apply acc_eq
  intro s hs
  have := (width_between x s).1
  exact births (ow x s p) (by omega) (10+i)

theorem monotone (p : 0<x) (w : n≤W x) (t : Nat) (le : i≤j) :
    C x n t j≤C x n t i := by
  induction j with
  | zero => simp only [show i=0 by omega,Nat.le_refl]
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h]; exact Nat.le_refl _
    have := ih (by omega)
    have := difference p w t j
    omega

theorem stock_total (cert : Gauge v) (p : 0<x) (space : n+(10+k)+3≤W x) (t : Nat) :
    sheet x n t (10+k) Marked + acc k (fun i => C x n t (delay k + 4*i/7)) ≤
      H x n t + k*n + F x n t k := by
  have bound (i : Nat) (h : i<k) :
      cost x n t (10+k) (10+i) + C x n t (delay k + 4*i/7) ≤ n + C x n t i := by
    have e := charged cert p space (r:=10+i) (by omega) (by omega) t
      (delay k-delay i) (by rw [delayed,delayed])
    rw [show 10+i+(delay k-delay i)=10+(delay k + 4*i/7) by unfold delay; omega] at e
    exact e
  have a := acc_le bound
  rw [acc_add,acc_add k (fun _ => n),acc_const] at a
  have b := partition cert p space t
  unfold H F
  omega

#print axioms stock_total

end DecimalRenewal
