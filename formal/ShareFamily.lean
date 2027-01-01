import ShareArrival

/-! Positive splits of the outer pair, including shifted-lift counts. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def family (q : Nat) (qs : List Nat) (v : W) :=
  (flank (q::qs) [v]).filter fun w => 0<lead w

def nonroots (q : Nat) (qs : List Nat) (v : W) := (family q qs v).filter (either q)
def short (q : Nat) (qs : List Nat) (v : W) := (family q qs v).filter smaller

theorem family_distinct (q : Nat) (qs : List Nat) (v : W) : (family q qs v).Nodup :=
  List.Pairwise.filter _ (DecimalMiddle.distinct _ (by simp))

theorem family_member : w∈family q qs v ↔
    ∃ a b : D, ∃ u∈flank qs [v], 0<a.val ∧ a.val+b.val=q ∧ w=wrap a u b := by
  rw [family,List.mem_filter,member]
  constructor
  · rintro ⟨⟨a,b,u,g,d,rfl⟩,p⟩
    exact ⟨a,b,u,g,of_decide_eq_true p,d,rfl⟩
  · rintro ⟨a,b,u,g,h,d,rfl⟩
    exact ⟨⟨a,b,u,g,d,rfl⟩,decide_eq_true h⟩

theorem family_size (q : Nat) (qs : List Nat) (v : W) :
    (family q qs v).length=(firstPairs q).length*DecimalMiddle.ways qs := by
  let ms := flank qs [v]
  have e : ms.length=DecimalMiddle.ways qs := by simp [ms,DecimalMiddle.size]
  have len (ps : List (D × D)) :
      ((ps.flatMap fun p => ms.map fun u => around u p).filter fun w => 0<lead w).length=
      (ps.filter fun p => 0<p.1.val).length*ms.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have k : (fun u => decide (0<lead (around u p)))=(fun _ : W => decide (0<p.1.val)) := rfl
      rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_map]
      change ((ms.filter fun u => decide (0<lead (around u p))).map _).length+_ = _
      rw [k,List.length_map]
      by_cases h : 0<p.1.val
      · have all : (ms.filter fun _ => true)=ms := List.filter_eq_self.mpr (by simp)
        simp [h,all,Nat.add_mul,Nat.add_comm]
      · simp [h]
  rw [family,flank,len (tiles q),e]
  rfl

theorem exact_nonroots (q : Nat) (qs : List Nat) (v : W) :
    (nonroots q qs v).Nodup ∧
    ∀ w, w∈nonroots q qs v ↔ w∈family q qs v ∧ reached w := by
  refine ⟨List.Pairwise.filter _ (family_distinct _ _ _),?_⟩
  intro w
  rw [nonroots,List.mem_filter]
  refine and_congr_right fun h => ?_
  obtain ⟨a,b,u,_,d,rfl,rfl⟩ := family_member.mp h
  exact criterion d

theorem starts_one (h : w∈short q qs v) :
    ∃ b : D, ∃ u∈flank qs [v], 1+b.val=q ∧ w=wrap 1 u b ∧ state (u++[b]) .c=true := by
  obtain ⟨r,k⟩ := List.mem_filter.mp h
  obtain ⟨a,b,u,p,_,g,rfl⟩ := family_member.mp r
  have l := (Bool.and_eq_true _ _).mp k
  have a1 : a=1 := Fin.ext (beq_iff_eq.mp l.1)
  subst a
  exact ⟨b,u,p,g,rfl,l.2⟩

theorem short_at (b : D) (qs : List Nat) (v : W) :
    (short (1+b.val) qs v).length=visits (flank qs [v]) (b,.c) := by
  let ms := (flank qs [v]).filter fun u => state (u++[b]) .c
  let f : W → W := fun w => wrap 1 w b
  have equal (w : W) : w∈short (1+b.val) qs v ↔ w∈ms.map f := by
    rw [List.mem_map]
    constructor
    · intro h
      obtain ⟨a,u,p,g,rfl,d⟩ := starts_one h
      have : a=b := Fin.ext (by omega)
      subst a
      exact ⟨u,List.mem_filter.mpr ⟨p,d⟩,rfl⟩
    · rintro ⟨u,k,rfl⟩
      obtain ⟨p,d⟩ := List.mem_filter.mp k
      refine List.mem_filter.mpr ⟨family_member.mpr ⟨1,b,u,p,by decide,rfl,rfl⟩,?_⟩
      exact (Bool.and_eq_true _ _).mpr ⟨rfl,d⟩
  have a : (short (1+b.val) qs v).Nodup := List.Pairwise.filter _ (family_distinct _ _ _)
  have d : ms.Nodup := List.Pairwise.filter _ (DecimalMiddle.distinct _ (by simp))
  have m : (ms.map f).Nodup := List.Pairwise.map _ (fun _ _ ne e => ne (unwrap e).2.2) d
  have eq : (short (1+b.val) qs v).length=(ms.map f).length :=
    Nat.le_antisymm (a.length_le_of_subset fun {_} h => (equal _).mp h)
                    (m.length_le_of_subset fun {_} h => (equal _).mpr h)
  rw [eq,List.length_map,visible]

theorem short_bound (q : Nat) (qs : List Nat) (v : W) :
    (short q qs v).length≤if 1≤q ∧ q≤10 then cap qs 2 else 0 := by
  split
  · let b : D := ⟨q-1,by omega⟩
    have h : q=1+b.val := by dsimp [b];omega
    rw [h,short_at]
    exact (bound qs v).1 _
  · have h : short q qs v=[] := by
      cases e : short q qs v with
      | nil => rfl
      | cons a l =>
        obtain ⟨b,u,_,g,_⟩ := starts_one (show a∈short q qs v by simp [e])
        omega
    rw [h];exact Nat.le_refl _

#print axioms short_bound
end DecimalShare
