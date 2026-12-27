import BitTally

/-! An allowed high word has a unique least period dividing the
given length. Repeat a short record to each multiple of its length. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

section Finite
variable {α β : Type} {P Q : α → Prop}

theorem sameCard (h : Card P n) (j : Card P v) : n=v := by
  obtain ⟨a,u,rfl,e⟩ := h
  obtain ⟨b,w,rfl,f⟩ := j
  exact ((List.perm_ext_iff_of_nodup u w).mpr (fun i => (e i).trans (f i).symm)).length_eq

theorem subset (h : Card P n) (s : ∀ x,Q x → P x) : ∃ k,Card Q k := by
  classical
  obtain ⟨a,u,_,e⟩ := h
  let b := a.filter (fun i => decide (Q i))
  refine ⟨b.length,b,u.sublist List.filter_sublist,rfl,?_⟩
  intro i
  simp only [b,List.mem_filter,e,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨s i h,h⟩⟩

theorem onto (h : Card P n) (f : α → β)
    (inj : ∀ a b,P a → P b → f a=f b → a=b) :
    Card (fun b => ∃ a,P a ∧ f a=b) n := by
  obtain ⟨a,d,l,e⟩ := h
  have clean (s : List α) (u : s.Nodup) (g : ∀ x ∈ s,P x) : (s.map f).Nodup := by
    induction s with
    | nil => simp
    | cons x s ih =>
      obtain ⟨z,w⟩ := List.nodup_cons.mp u
      rw [List.forall_mem_cons] at g
      refine List.nodup_cons.mpr ⟨?_,ih w g.2⟩
      intro t
      obtain ⟨y,k,r⟩ := List.mem_map.mp t
      exact z ((inj _ _ (g.2 _ k) g.1 r) ▸ k)
  exact ⟨a.map f,clean a d (fun x => (e x).mp),by simp [l],
    fun x => by simp only [List.mem_map,e]⟩
end Finite

def Least (v : Nat) (xs : List Nat) :=
  ∃ Y, Digits 2 Y ∧ Primitive Y v ∧ sample Y 0 v=xs ∧ ∀ n,Located Four.first Y n

def As (v d : Nat) (xs : List Nat) :=
  0<d ∧ d ∣ v ∧ ∃ Y, Digits 2 Y ∧ Primitive Y d ∧ sample Y 0 v=xs ∧
    ∀ n,Located Four.first Y n

theorem readBack (h : 0<v) (p : Period Y v) : repeatList (sample Y 0 v)=Y := by
  funext i
  have l : i%v<(sample Y 0 v).length := by rw [size];exact Nat.mod_lt _ h
  unfold repeatList
  rw [size,List.getElem?_eq_getElem l,Option.getD_some,letters,Nat.zero_add,periodic_mod p]

theorem repeated {d} (q : Primitive Y d) (div : d ∣ v) : Period Y v := by
  obtain ⟨k,rfl⟩ := div
  exact mulPeriod q.1 k

theorem single (h : 0<v) (a : As v s xs) (b : As v t xs) : s=t := by
  obtain ⟨_,d,Y,_,p,rfl,_⟩ := a
  obtain ⟨_,f,Z,_,q,e,_⟩ := b
  have k := readBack h (repeated q f)
  rw [e,readBack h (repeated p d)] at k
  subst Z
  exact Nat.dvd_antisymm (p.2 _ q.1) (q.2 _ p.1)

theorem classify (h : 0<v) : Allows v xs ↔ ∃ d,d≤v ∧ As v d xs := by
  constructor
  · rintro ⟨Y,dy,p,rfl,l⟩
    obtain ⟨d,r,q⟩ := minimal h p
    have k := q.2 v p
    exact ⟨_,Nat.le_of_dvd h k,r,k,Y,dy,q,rfl,l⟩
  rintro ⟨d,_,_,div,Y,dy,p,e,l⟩
  exact ⟨Y,dy,repeated p div,e,l⟩

theorem scale (h : 0<v) (pos : 0<s) (d : s ∣ v) (a : Card (Least s) n) :
    Card (As v s) n := by
  let f := fun xs => sample (repeatList xs) 0 v
  have inj : ∀ a b,Least s a → Least s b → f a=f b → a=b := by
    rintro _ _ ⟨X,_,p,rfl,_⟩ ⟨Y,_,q,rfl,_⟩ e
    simp only [f,readBack pos p.1,readBack pos q.1] at e
    have z := readBack h (repeated p d)
    rw [e,readBack h (repeated q d)] at z
    rw [z]
  apply (onto a f inj).change
  intro xs
  constructor
  · rintro ⟨_,⟨Y,dy,p,rfl,l⟩,rfl⟩
    exact ⟨pos,d,Y,dy,p,by simp [f,readBack pos p.1],l⟩
  rintro ⟨_,_,Y,dy,p,rfl,l⟩
  exact ⟨_,⟨Y,dy,p,rfl,l⟩,by simp [f,readBack pos p.1]⟩

#print axioms scale
end Ribbon.Binary.Loop
