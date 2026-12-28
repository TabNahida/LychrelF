import DecimalTracking

/-! Verify a family of decimal returns using sets of possible middle sums.
Different words may give the same next sum. Each sum need only be checked
once at each step. The repeated frame can have fixed extra digits on its
inside, which are checked again at every return. -/
namespace DecimalBatch
open Coded EndPattern EndAgreement DecimalLifetime DecimalTracking

def fits (a b : Word 10) (w y : Nat) : Prop :=
  let m := w - (a.length + b.length)
  let z := y / 10^b.length % 10^m
  w = a.length + m + b.length ∧ y = (value a * 10^m + z) * 10^b.length + value b

instance (a b : Word 10) (w y : Nat) : Decidable (fits a b w y) := by
  unfold fits
  infer_instance

theorem choose {a b : Word 10} {w y : Nat} {P : Prop}
    (small : y < 10^w) (he : P → fits a b w y) :
    ∃ z : Word 10, z.length = w ∧ value z = y ∧ (P → ∃ u, z = a ++ u ++ b) := by
  by_cases h : P
  · let m := w - (a.length + b.length)
    let v := y / 10^b.length % 10^m
    have bound : v < 10^m := Nat.mod_lt _ (Nat.pow_pos (by decide))
    obtain ⟨u,l,r⟩ := EndpointGrowth.fixed_width ten m v bound
    obtain ⟨len,eq⟩ := he h
    refine ⟨a ++ u ++ b, ?_, ?_, fun _ => ⟨u,rfl⟩⟩
    · rw [List.length_append,List.length_append,l]
      exact len.symm
    · rw [value_append,value_append,l,r]
      exact eq.symm
  · obtain ⟨z,l,r⟩ := EndpointGrowth.fixed_width ten w y small
    exact ⟨z,l,r,fun e => False.elim (h e)⟩

def allowed (a b : Word 10) (n t w : Nat) (e : Action 10) (next : List Nat)
    (s : Nat) : Prop :=
  let u := w+e.g
  let z := s + e.r*10^w + e.d
  let y := z - 10^w
  10^w ≤ z ∧ u ≤ 128 ∧ y < 10^u ∧ ((t+1)%n=0 → fits a b u y) ∧
    y + RunCertificate.fixedReverse 10 7 u y ∈ next

instance (a b : Word 10) (n t w : Nat) (e : Action 10) (next : List Nat)
    (s : Nat) : Decidable (allowed a b n t w e next s) := by
  unfold allowed
  infer_instance

def rows (a b : Word 10) (n : Nat) :
    List (Action 10) → List (List Nat) → Nat → Nat → List Nat → Bool
  | [],[],_,_,_ => true
  | e::es,next::tail,t,w,s =>
    s.all (fun v => decide (allowed a b n t w e next v)) &&
      rows a b n es tail (t+1) (w+e.g) next
  | _,_,_,_,_ => false

theorem trace {a b : Word 10} {first p : Row 10} {n t : Nat} {es : List (Action 10)}
    {rest : List (List Nat)} {s : List Nat} {x : Word 10}
    (edge : exterior first n p t es = true)
    (data : rows a b n es rest t x.length s = true)
    (start : t%n=0 → ∃ u, x = a ++ u ++ b)
    (live : total x ∈ s) (k j : Nat) (hj : j ≤ es.length) :
    let v := iterate ten (num p k x) j
    v ≠ Ordinary.rev 10 v ∧ ((t+j)%n = 0 → ∃ z, v = num first k (a ++ z ++ b)) := by
  induction es generalizing p t x j rest s with
  | nil =>
    simp only [exterior,decide_eq_true_eq,valid] at edge
    have h : j=0 := by simpa using hj
    subst j
    refine ⟨distinct ten edge.1 edge.2.1 k x,fun h => ?_⟩
    obtain ⟨u,hu⟩ := start h
    exact ⟨u,by rw [←edge.2.2 h,←hu]; rfl⟩
  | cons e es ih =>
    simp only [exterior,Bool.and_eq_true,decide_eq_true_eq] at edge
    cases j with
    | zero =>
      refine ⟨distinct ten edge.1.1.1 edge.1.1.2.1 k x,fun h => ?_⟩
      obtain ⟨u,hu⟩ := start h
      exact ⟨u,by rw [←edge.1.1.2.2 h,←hu]; rfl⟩
    | succ j =>
      cases rest with
      | nil => simp [rows] at data
      | cons next tail =>
        simp only [rows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at data
        obtain ⟨lo,hi,small,atEnd,member⟩ := data.1 _ live
        obtain ⟨z,len,val,joined⟩ := choose small atEnd
        have md : middle x z e.g e.r e.d := by
          refine ⟨len,?_⟩
          rw [val]
          exact (Nat.sub_add_cancel lo).symm
        have nextSum : total z ∈ next := by
          have back := RunCertificate.fixed_correct ten (d:=7) hi z len
          rw [val] at back
          rw [total,val,←back]
          exact member
        have nextData : rows a b n es tail (t+1) z.length next = true := by
          rw [len]; exact data.2
        rw [iterate,transition ten edge.1.2 md,show t+j.succ=t+1+j by omega]
        exact ih edge.2 nextData joined nextSum j (Nat.le_of_succ_le_succ hj)

theorem batch {p : Row 10} {n r m : Nat} {es : List (Action 10)}
    {a b : Word 10} (sums : List Nat) (rest : List (List Nat))
    (edge : exterior p n p 0 es = true)
    (shape : p.good ∧ a.length=b.length ∧ es.length=r*n)
    (data : rows a b n es rest 0 (a.length+m+b.length)
      (sums.map (combined a b m)) = true)
    (k : Nat) {x : Word 10} (w : x.length=m) (h : total x ∈ sums) :
    Returns p k (a ++ x ++ b) (p.h.length+p.u.length*k+a.length)
      m n r := by
  obtain ⟨g,l,e⟩ := shape
  let u := a ++ x ++ b
  have len : u.length = a.length+m+b.length := by
    simp only [u,List.length_append,w]
  have start : 0%n=0 → ∃ z, u=a ++ z ++ b := fun _ => ⟨x,rfl⟩
  have sum : total u ∈ sums.map (combined a b m) := by
    unfold u
    rw [combine a b x l,w]
    exact List.mem_map_of_mem h
  rw [←len] at data
  have path := trace edge data start sum k
  obtain ⟨hp,rep⟩ := actual ten g k u
  obtain ⟨highLen,lowLen,_⟩ := lengths g k
  refine ⟨hp,?_,?_,?_⟩
  · change Ordinary.width 10 (num p k u) = _
    rw [Ordinary.width_eq ten,← List.length_reverse,rep]
    simp only [word,List.length_append]
    omega
  · intro j hj
    rw [Ordinary.orbit_eq ten]
    have le : j*n ≤ es.length := by rw [e]; exact Nat.mul_le_mul_right _ hj
    obtain ⟨z,eq⟩ := (path (j*n) le).2 (by simp)
    change Agree ten _ (num p k u) (iterate ten (num p k u) _)
    rw [eq]
    refine ⟨high p k ++ a,b ++ low p k,x,z,?_,?_,?_,?_⟩
    · rw [List.length_append,highLen]; exact Nat.le_refl _
    · rw [List.length_append,List.length_append,highLen,lowLen,l,Nat.add_comm]
    · rw [rep];simp only [word,u,List.append_assoc]
    · rw [(actual ten g k _).2];simp only [word,List.append_assoc]
  · intro t ht
    rw [Ordinary.orbit_eq ten]
    exact (path t (by omega)).1

#print axioms batch
end DecimalBatch
