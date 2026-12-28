import EndPattern

/-!
Parametric decimal returns with a variable number of exterior repetitions.
The witness uses a fixed cycle of exterior frames. Any word of the given
length and mirror sum may be used in place of the displayed middle.
-/
namespace DecimalLifetime

open Coded EndPattern EndAgreement
theorem ten : 1 < 10 := by decide

def valid (first p : Row 10) (n t : Nat) : Prop :=
  p.good ∧ p.h ≠ p.l.reverse ∧ (t % n = 0 → p = first)

instance (first p : Row 10) (n t : Nat) : Decidable (valid first p n t) := by
  unfold valid
  infer_instance

def exterior (first : Row 10) (n : Nat) : Row 10 → Nat → List (Action 10) → Bool
  | p,t,[] => decide (valid first p n t)
  | p,t,e::es => decide (valid first p n t ∧ link p e.next e.g e.r e.d) &&
      exterior first n e.next (t+1) es

def total (x : Word 10) : Nat := value x + value x.reverse

def inside : List (Action 10) → List Nat → Nat → Nat → Bool
  | [],[],_,_ => true
  | e::es,y::ys,w,s =>
    let u := w+e.g
    decide (u ≤ 32 ∧ y < 10^u ∧ s + e.r*10^w + e.d = y+10^w) &&
      inside es ys u (y + RunCertificate.fixedReverse 10 5 u y)
  | _,_,_,_ => false

theorem track {first p : Row 10} {n t : Nat} {es : List (Action 10)}
    {ys : List Nat} {x : Word 10}
    (edge : exterior first n p t es = true)
    (steps : inside es ys x.length (total x) = true)
    (k j : Nat) (hj : j ≤ es.length) :
    let v := iterate ten (num p k x) j
    v ≠ Ordinary.rev 10 v ∧ ((t+j)%n = 0 → ∃ z, v = num first k z) := by
  induction es generalizing p x j t ys with
  | nil =>
    simp only [exterior,decide_eq_true_eq,valid] at edge
    have h : j=0 := by simpa using hj
    subst j
    exact ⟨distinct ten edge.1 edge.2.1 k x,fun h => ⟨x, by rw [←edge.2.2 h]; rfl⟩⟩
  | cons e es ih =>
    simp only [exterior,Bool.and_eq_true,decide_eq_true_eq] at edge
    have v := edge.1.1
    cases j with
    | zero =>
      exact ⟨distinct ten v.1 v.2.1 k x,fun h => ⟨x, by rw [←v.2.2 h]; rfl⟩⟩
    | succ j =>
      cases ys with
      | nil => simp [inside] at steps
      | cons y ys =>
        simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at steps
        obtain ⟨z,len,val⟩ := EndpointGrowth.fixed_width ten _ y steps.1.2.1
        have md : middle x z e.g e.r e.d :=
          ⟨len, by rw [val]; exact steps.1.2.2⟩
        have cert : inside es ys z.length (total z) = true := by
          have back := RunCertificate.fixed_correct ten (d:=5) steps.1.1 z len
          rw [val] at back
          rw [len,total,val,←back]
          exact steps.2
        rw [iterate,transition ten edge.1.2 md,show t+j.succ=t+1+j by omega]
        exact ih edge.2 cert j (Nat.le_of_succ_le_succ hj)

def Returns (p : Row 10) (k : Nat) (x : Word 10) (d m n r : Nat) : Prop :=
  let a := num p k x
  0 < a ∧ Ordinary.width 10 a = 2*d + m ∧
    (∀ j, j ≤ r → Agree ten d a (Ordinary.orbit 10 a (j*n))) ∧
    ∀ t, t ≤ r*n → Ordinary.orbit 10 a t ≠ Ordinary.rev 10 (Ordinary.orbit 10 a t)

theorem realise {p : Row 10} {n r w : Nat} {es : List (Action 10)}
    {ys : List Nat} {x : Word 10}
    (edge : exterior p n p 0 es = true)
    (shape : p.good ∧ p.h.length=w ∧ p.u.length=1 ∧ es.length=r*n)
    (steps : inside es ys x.length (total x) = true) (k : Nat) :
    Returns p k x (w+k) x.length n r := by
  obtain ⟨g,l,u,e⟩ := shape
  obtain ⟨hp,rep⟩ := actual ten g k x
  obtain ⟨h,a,_⟩ := lengths g k
  rw [l,u,Nat.one_mul] at h a
  refine ⟨hp,?_,?_,?_⟩
  · rw [Ordinary.width_eq ten,← List.length_reverse,rep]
    simp only [word,List.length_append,h,a]
    omega
  · intro j hj
    rw [Ordinary.orbit_eq ten]
    have le : j*n ≤ es.length := by rw [e]; exact Nat.mul_le_mul_right _ hj
    obtain ⟨z,eq⟩ := (track edge steps k (j*n) le).2 (by simp)
    rw [eq]
    exact ⟨high p k,low p k,x,z,by omega,h.trans a.symm,rep,(actual ten g k z).2⟩
  · intro t ht
    rw [Ordinary.orbit_eq ten]
    exact (track edge steps k t (by omega)).1


theorem table {p : Row 10} {n r w m : Nat} {es : List (Action 10)}
    (cases : List (Nat × List Nat))
    (edge : exterior p n p 0 es = true)
    (shape : p.good ∧ p.h.length=w ∧ p.u.length=1 ∧ es.length=r*n)
    (ok : cases.all (fun a => inside es a.2 m a.1) = true)
    (k : Nat) {x : Word 10} (width : x.length = m) (h : total x ∈ cases.map Prod.fst) :
    Returns p k x (w+k) m n r := by
  obtain ⟨⟨s,ys⟩,entry,eq⟩ := List.mem_map.mp h
  have steps : inside es ys m s = true := List.all_eq_true.mp ok _ entry
  change s = total x at eq
  rw [eq,←width] at steps
  rw [←width]
  exact realise edge shape steps k

#print axioms table

#print axioms track
#print axioms realise
end DecimalLifetime
