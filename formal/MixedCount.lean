import MixedOrbits

/-! Counting disjoint orbits with a choice of centers at each layer. -/
namespace Mixed
open SwitchLayer
set_option maxHeartbeats 1800000
variable {ι : Type} {m : ι → Nat} {l : List ι} {n : Nat}

def ways (m : ι → Nat) (l : List ι) (n : Nat) : Nat :=
  (if h : 2 ≤ n then ways m l (n-2) else 0) +
    (l.map fun i =>
      (if m i = n then 1 else 0) +
        if h : 0 < m i ∧ 2*m i ≤ n then ways m l (n-2*m i) else 0).sum
termination_by n
decreasing_by all_goals omega

private def Supply (P : Code ι → Prop) (n : Nat) :=
  ∃ f : Fin n → Code ι, Function.Injective f ∧ ∀ i, P (f i)

private theorem emptySupply (P : Code ι → Prop) : Supply P 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private theorem join {a b : Nat} {P Q S : Code ι → Prop} (p : Supply P a) (q : Supply Q b)
    (sep : ∀ u, P u → Q u → False) (left : ∀ u, P u → S u)
    (right : ∀ u, Q u → S u) : Supply S (a+b) := by
  obtain ⟨f,x,h⟩ := p
  obtain ⟨g,y,k⟩ := q
  refine ⟨fun i => if e : i.val < a then f ⟨i.val,e⟩ else g ⟨i.val-a,by omega⟩,?_,?_⟩
  · intro i j eq
    dsimp only at eq
    split at eq <;> split at eq
    · have a := congrArg Fin.val (x eq)
      exact Fin.ext a
    · exact (sep _ (h _) (by rw [eq]; exact k _)).elim
    · exact (sep _ (by rw [eq]; exact h _) (k _)).elim
    · have a := congrArg Fin.val (y eq)
      dsimp at a
      exact Fin.ext (by omega)
  · intro i
    dsimp only
    split
    · exact left _ (h _)
    · exact right _ (k _)

def root : Code ι → Option ι
  | .stop i => some i
  | .pad _ => none
  | .wrap i _ => some i

private def fits (m : ι → Nat) (n : Nat) (l : List ι) (x : Code ι) :=
  Phase.extra x m=n ∧ ∃ i ∈ l, root x=some i

private theorem choices {v : ι → Nat} (nodup : l.Nodup)
    (one : ∀ i, Supply (fits m n [i]) (v i)) : Supply (fits m n l) (l.map v).sum := by
  induction l with
  | nil => exact emptySupply _
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons,List.sum_cons]
    refine join (one i) (ih b) ?_ ?_ ?_
    · rintro _ ⟨_,j,h,e⟩ ⟨_,k,c,d⟩
      have q := Option.some.inj (e.symm.trans d)
      simp at h
      exact a (by rwa [← h,q])
    · rintro _ ⟨g,j,h,e⟩
      exact ⟨g,j,List.mem_cons.mpr (.inl (List.mem_singleton.mp h)),e⟩
    · rintro _ ⟨g,j,h,e⟩
      exact ⟨g,j,List.mem_cons_of_mem _ h,e⟩

private theorem codes (m : ι → Nat) (l : List ι) (nodup : l.Nodup) (n : Nat) :
    Supply (fun x => Phase.extra x m=n) (ways m l n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ways]
    refine join (P:=fun u => Phase.extra u m=n ∧ root u=Option.none)
      (Q:=fits m n l) ?_ ?_ ?_ (fun _ h => h.1) (fun _ h => h.1)
    · split
      · obtain ⟨f,h,k⟩ := ih (n-2) (by omega)
        refine ⟨fun j => .pad (f j),fun _ _ e => h (Code.pad.inj e),fun i => ⟨?_,rfl⟩⟩
        rw [Phase.extra,k];omega
      · exact emptySupply _
    · apply choices nodup
      intro i
      refine join (P:=fun u => u=Code.stop i ∧ m i=n)
        (Q:=fun u => ∃ v, u=Code.wrap i v ∧ Phase.extra v m + 2*m i=n) ?_ ?_ ?_ ?_ ?_
      · split
        · rename_i h
          exact ⟨fun _ => .stop i,fun x y _ => Fin.ext (by omega),fun _ => ⟨rfl,h⟩⟩
        · exact emptySupply _
      · split
        · obtain ⟨f,h,k⟩ := ih (n-2*m i) (by omega)
          refine ⟨fun j => .wrap i (f j),fun _ _ e => h (Code.wrap.inj e).2,
            fun j => ⟨f j,rfl,?_⟩⟩
          rw [k];omega
        · exact emptySupply _
      · rintro _ ⟨rfl,_⟩ ⟨_,e,_⟩;cases e
      · rintro _ ⟨rfl,h⟩
        exact ⟨by rw [Phase.extra,h],i,by simp,rfl⟩
      · rintro _ ⟨v,rfl,h⟩
        exact ⟨by rw [Phase.extra,h],i,by simp,rfl⟩
    · rintro u ⟨_,a⟩ ⟨_,i,_,e⟩
      simp [a] at e

theorem count {b d D : Nat} (hb : 1<b) {f : Nat → Phase b ι} (ok : Valid f)
    (marks : Recurs hb f) (nodup : l.Nodup)
    (room : 2*(f 0).outer.edge.w+d ≤ D+(if (f 0).outer.mid.long then 0 else 1)) :
    SwitchCount.Many hb D (ways (fun i => ((f 0).core i).width) l d) := by
  obtain ⟨p,h,c⟩ := codes (fun i => ((f 0).core i).width) l nodup d
  exact many hb ok marks p h c room

#print axioms count
end Mixed
