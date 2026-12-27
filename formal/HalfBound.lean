import HalfRank

/-! Finite detection of the first repeated middle, without a bound on bit length. -/
namespace Half
open Coded
set_option maxHeartbeats 2400000
variable {w u : Nat → Bits} {x y v z : Bits} {i j : Nat}

theorem factor (b : Bare y) (p : Step (pads x i) (pads y j)) :
    ∃ k, j=i+k ∧ Step x (pads y k) := by
  obtain ⟨t,h,e⟩ := p.strip
  have l : i≤j := by
    apply Classical.byContradiction;intro bad
    obtain ⟨k,l⟩ := Nat.exists_eq_add_of_le (show j+1≤i by omega)
    have q : pads y j=pads (pad (pads t k)) j := by
      rw [e,show pad (pads t k)=pads t (k+1) from rfl,padsAdd,show k+1+j=i by omega]
    exact b _ (padsInj q)
  obtain ⟨k,l⟩ := Nat.exists_eq_add_of_le l
  have q : pads (pads y k) i=pads t i := by
    rw [padsAdd,Nat.add_comm k,←l];exact e
  rw [← padsInj q] at h
  exact ⟨k,l,h⟩

theorem bounded {N : Nat} (p : ∀ i, i≤N+1 → Step (w i) (w (i+1))) :
    ∃ (u : Nat → Bits) (k : Nat → Nat),
    (∀ i, w i=pads (u i) (k i)) ∧ (∀ i, Bare (u i)) ∧
    (∀ i, i≤N → back (u i)%2=1) ∧
    (∀ i, i≤N → (u i).length+rank (u 0) ≤ (u 0).length+rank (u i)) ∧
    (∀ i, i≤N → (u i).length≤(w 0).length+2) := by
  have a (i : Nat) := reduce (w i)
  let u i := Classical.choose (a i)
  let k i := Classical.choose (Classical.choose_spec (a i))
  have b (i : Nat) : Bare (u i) ∧ w i=pads (u i) (k i) :=
    Classical.choose_spec (Classical.choose_spec (a i))
  have r (i : Nat) (d : i≤N+1) : Step (pads (u i) (k i)) (pads (u (i+1)) (k (i+1))) := by
    rw [← (b i).2,← (b (i+1)).2]; exact p i d
  have f (i : Nat) (z : i≤N) : 3≤(u i).length ∧ back (u i)%2=1 := by
    obtain ⟨y,h,l⟩ := (r i (by omega)).strip
    have t := r (i+1) (by omega)
    rw [l] at t
    obtain ⟨_,g,_⟩ := t.strip
    have w := h.wide g
    exact ⟨w,h.odd (b i).1 w⟩
  have l (i : Nat) (z : i≤N) : (u i).length+rank (u 0) ≤ (u 0).length+rank (u i) := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      obtain ⟨d,_,q⟩ := factor (b (i+1)).1 (r i (by omega))
      have a := ih (by omega)
      have t := q.bound (b i).1 (f i (by omega)).1 (f (i+1) z).1 (f (i+1) z).2
      omega
  refine ⟨u,k,fun i => (b i).2,fun i => (b i).1,fun i z => (f i z).2,l,fun i z => ?_⟩
  have t := l i z
  have q := limit (u i)
  rw [(b 0).2,padsLen];omega

theorem pigeon (f : Nat → Nat) (n : Nat) (cap : ∀ i, i≤n → f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f i=f j := by
  apply Classical.byContradiction;intro bad
  have a : ((List.range (n+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ m e g
    exact bad ⟨i,j,e,Nat.le_of_lt_succ (List.mem_range.mp m),g⟩
  have d : (List.range (n+1)).map f ⊆ List.range n := by
    intro j h
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (cap i (Nat.le_of_lt_succ (List.mem_range.mp t)))
  have := a.length_le_of_subset d
  simp at this
  omega

def label (x : Bits) := 2^x.length + value x

theorem same (e : label x=label y) : x=y := by
  have l {u v : Bits} (d : label u=label v) : u.length≤v.length := by
    apply Classical.byContradiction;intro bad
    have h := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (show v.length+1≤u.length by omega)
    rw [Nat.pow_succ] at h
    have t := small v
    unfold label at d
    omega
  have q := Nat.le_antisymm (l e) (l e.symm)
  unfold label at e
  rw [q] at e
  exact unique q (Nat.add_left_cancel e)

theorem finiteCollision (p : ∀ i, i≤2^((w 0).length+2)+1 → Step (w i) (w (i+1))) :
    ∃ i k, 0<k ∧ i+2*k≤2^((w 0).length+2) ∧ w (i+2*k)=pads (w i) k := by
  obtain ⟨u,d,v,b,t,_,l⟩ := bounded p
  let f i := label (u i)/2
  have cap (i : Nat) (z : i≤2^((w 0).length+2)) : f i<2^((w 0).length+2) := by
    have z := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (l i z)
    have g := small (u i)
    unfold f label;omega
  obtain ⟨i,j,h,m,e⟩ := pigeon f _ cap
  have o (i : Nat) (z : i≤2^((w 0).length+2)) : label (u i)%2=1 := by
    have a := t i z
    unfold back at a
    have z : 0<(u i).length := by
      apply Classical.byContradiction;intro bad
      rw [List.length_eq_zero_iff.mp (show (u i).length=0 by omega),show value ([] : Bits)=0 by rfl] at a
      omega
    obtain ⟨n,q⟩ := Nat.exists_eq_add_of_le (show 1≤(u i).length by omega)
    rw [label,q,Nat.pow_add,Nat.pow_one];omega
  have a := o i (by omega)
  have c := o j m
  unfold f at e
  have hit : u i=u j := same (by omega)
  have z (n : Nat) (q : n≤2^((w 0).length+2)) : (w n).length=(w 0).length+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [(p n (by omega)).size,ih (by omega),Nat.add_assoc]
  have x := z i (by omega)
  have y := z j m
  rw [v i,padsLen,hit] at x
  rw [v j,padsLen] at y
  refine ⟨i,d j-d i,by omega,by omega,?_⟩
  rw [show i+2*(d j-d i)=j by omega,v j,v i,hit,padsAdd,show d i+(d j-d i)=d j by omega]

theorem collision (p : ∀ i, Step (w i) (w (i+1))) :
    ∃ i k, 0<k ∧ i+2*k≤2^((w 0).length+2) ∧ w (i+2*k)=pads (w i) k :=
  finiteCollision (fun i _ => p i)

#print axioms collision
end Half
