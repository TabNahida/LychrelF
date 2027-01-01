import ShareStep

/-! Each branch carries one low digit to the following column. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

variable {i j p r : Node}

def choices (i : Node) (q : Nat) : List Node :=
  (tiles q).flatMap fun t => (route t.1.val i.1.val i.2).map fun s => (t.2,s)

theorem small (s : Cut) (x y : Nat) : (route x y s).length≤1 := by
  cases s <;> simp only [route] <;> grind

theorem inside (s : Cut) (x y : D) (t : Cut) :
    t∈route x.val y.val s ↔ ∃ d, Column s t d x.val y.val := by
  let m : Mask := fun j => decide (j=t)
  have h : t∈route x.val y.val s ↔ extend m x.val y.val s=true := by
    have e := forwards x.val y.val s m
    have l := small s x.val y.val
    generalize route x.val y.val s = cs at e l ⊢
    cases cs with
    | nil =>
      unfold DecimalObstruction.bit flag at e
      cases f : extend m x.val y.val s <;> simp [f] at e ⊢
    | cons u cs =>
      have := List.length_eq_zero_iff.mp (show cs.length=0 by rw [List.length_cons] at l;omega)
      subst cs
      unfold DecimalObstruction.bit flag at e
      cases f : extend m x.val y.val s <;> by_cases u=t <;> simp_all [m] <;> grind
  rw [h]
  constructor
  · intro e
    obtain ⟨u,d,col,w⟩ := strip_pair m e
    have := of_decide_eq_true w
    exact ⟨d,this ▸ col⟩
  · rintro ⟨d,col⟩
    exact include_pair m col (by simp [m])

theorem possible (i j : Node) (q : Nat) : j∈choices i q ↔ step q i j := by
  rw [choices,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,b⟩,e,f⟩
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp f
    obtain ⟨d,col⟩ := (inside i.2 x i.1 t).mp m
    exact ⟨x,d,(tile x b q).mp e,col⟩
  · rintro ⟨x,d,r,e⟩
    exact ⟨(x,j.1),(tile _ _ _).mpr r,List.mem_map.mpr
      ⟨j.2,(inside _ _ _ _).mpr ⟨d,e⟩,rfl⟩⟩

theorem clean (i : Node) (q : Nat) : (choices i q).Nodup := by
  rw [choices]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _
    have l := small i.2 p.1.val i.1.val
    generalize route p.1.val i.1.val i.2=cs at l ⊢
    cases cs with
    | nil => simp
    | cons s cs =>
      have := List.length_eq_zero_iff.mp (show cs.length=0 by rw [List.length_cons] at l;omega)
      simp [this]
  · have h : (tiles q).Nodup := List.Pairwise.filter _ pairs_once
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb lt
    have ne := (List.pairwise_iff_getElem.mp h) a b ha hb lt
    have f := List.getElem_mem (l:=tiles q) ha
    have g := List.getElem_mem (l:=tiles q) hb
    have eq (p : D × D) (e : p∈tiles q) : p.1.val+p.2.val=q := (tile p.1 p.2 _).mp e
    intro v hv w hw e
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hw
    have d := (Prod.mk.inj e).1
    have f' := eq _ f
    have g' := eq _ g
    rw [d] at f'
    exact ne (Prod.ext (Fin.ext (Nat.add_right_cancel (f'.trans g'.symm))) d)

theorem at_most_two (i : Node) (q : Nat) :
    (choices i q).length≤2 := by
  have h := clean i q
  have k (x : Node) (p : x∈choices i q) := (possible _ _ _).mp p
  generalize choices i q=cs at h k ⊢
  match cs with
  | [] | [_] | [_,_] => simp
  | x::y::z::_ =>
    have x0 := k x (by simp)
    have y0 := k y (by simp)
    have z0 := k z (by simp)
    simp at h
    have := different_high x0 y0 (by grind)
    have := different_high x0 z0 (by grind)
    have := different_high y0 z0 (by grind)
    have := x.2.bits
    have := y.2.bits
    have := z.2.bits
    unfold high at *
    omega

#print axioms possible
end DecimalShare
