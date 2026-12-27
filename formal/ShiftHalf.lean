import ShiftCert

/-! Parameterize all solutions by half of a strip. A height parameter
measures the excess above k. The middle height absorbs the remainder. -/
namespace Shift
open PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2500000
variable {k q m n d g h : Nat} {s t : Strip}

def cost (k : Nat) : Strip → Nat
  | tip g => g
  | add g h s => g+h+k+3+cost k s

def double (k q : Nat) : Strip → Strip
  | tip g => add g (k+q) (tip g)
  | add g h s => add g (k+h) ((double k q s).put (k+h) g)

theorem putSpan (s : Strip) (h g : Nat) : (s.put h g).span = s.span+h+3+g := by
  induction s <;> simp_all [put,span] <;> omega

theorem putAbove (s : Strip) (h g : Nat) : above k (s.put h g) ↔ above k s ∧ k≤h := by
  induction s <;> simp_all [put,above,and_assoc]

theorem putInj (e : s.put h g=t.put h g) : s=t := by
  have a := congrArg Strip.flip e
  simp only [flipPut,add.injEq] at a
  rw [← s.flipFlip,← t.flipFlip,a.2.2]

theorem doubleShape (k q : Nat) (s : Strip) :
    (double k q s).flip=double k q s ∧ (double k q s).even=true ∧
    above k (double k q s) ∧ (double k q s).span = 3+k+2*cost k s+q := by
  induction s with
  | tip g => simp [double,Strip.flip,put,even,above,span,cost]; omega
  | add g h s ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp [double,Strip.flip,flipPut,a,put,even,putEven,b,above,putAbove,c,
      span,putSpan,d,cost]
    omega

theorem dropBound (p : 1 ≤ k) (o : above k s) : above 1 s := by
  induction s <;> simp_all [above] <;> omega

theorem doubleValid (p : 1 ≤ k) (q : Nat) (s : Strip) : (double k q s).Valid := by
  obtain ⟨a,b,c,_⟩ := doubleShape k q s
  exact ⟨a,b,full (dropBound p c) _⟩

theorem doubleUnique (e : double k m s=double k n t) : s=t ∧ m=n := by
  induction s generalizing t with
  | tip g =>
    cases t with
    | tip a => simp [double] at *; omega
    | add a j t =>
      simp only [double,add.injEq] at e
      have z := e.2.2
      cases r : double k n t <;> simp [r,put] at z
  | add g h s ih =>
    cases t with
    | tip a =>
      simp only [double,add.injEq] at e
      have z := e.2.2
      cases r : double k m s <;> simp [r,put] at z
    | add a j t =>
      simp only [double,add.injEq] at e
      obtain ⟨rfl,u,e⟩ := e
      rw [Nat.add_left_cancel u] at e ⊢
      obtain ⟨rfl,h⟩ := ih (putInj e)
      exact ⟨rfl,h⟩

theorem unwrap (e : (add g h t).flip=add g h t) :
    t=tip g ∨ ∃ s : Strip, t=s.put h g ∧ s.flip=s := by
  rw [Strip.flip] at e
  have rev := t.flipFlip
  cases u : t.flip with
  | tip a =>
    rw [u,put] at e
    rw [u,Strip.flip] at rev
    exact Or.inl (rev.symm.trans (congrArg tip (add.inj e).1))
  | add a j s =>
    rw [u,put] at e
    rw [u,Strip.flip] at rev
    obtain ⟨rfl,rfl,eq⟩ := add.inj e
    exact Or.inr ⟨s,eq.symm,putInj (rev.trans eq.symm)⟩

theorem wrap (v : s.Valid) (q : above k s) (pos : 1 ≤ k) :
    ∃ a m, s=double k m a := by
  generalize e : s.span = d
  induction d using Nat.strongRecOn generalizing s with
  | ind d ih =>
    cases s with
    | tip g => have := v.pairs; simp [even] at this
    | add g h t =>
      rw [above] at q
      have u : k+(h-k)=h := by omega
      rcases unwrap v.mirror with rfl|⟨s,rfl,sym⟩
      · exact ⟨tip g,h-k,by rw [double,u]⟩
      have ok := (putAbove s h g).mp q.2
      have ev := v.pairs
      simp [even,putEven] at ev
      have lt : s.span<d := by rw [span,putSpan] at e; omega
      obtain ⟨a,m,rfl⟩ := ih _ lt ⟨sym,ev,full (dropBound pos ok.1) _⟩ ok.1 rfl
      exact ⟨add g (h-k) a,m,by rw [double,u]⟩

def build (k n e : Nat) (s : Strip) := double k (2*(n-cost k s)+e) s

theorem recover (pos : 1 ≤ k) (v : s.Valid) (h : above k s)
    (small : d ≤ 1) (size : s.span=3+k+2*n+d) :
    ∃ a, cost k a ≤ n ∧ s=build k n d a := by
  obtain ⟨a,m,rfl⟩ := wrap v h pos
  rw [(doubleShape k m a).2.2.2] at size
  exact ⟨a,by omega,by rw [build,show 2*(n-cost k a)+d=m by omega]⟩

end Shift
