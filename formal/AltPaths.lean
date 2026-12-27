import FareyActual

/-! Count finite lists by exhibiting an enumeration without
duplicates. Each path records the high digits in input-pair order. -/
namespace Ribbon.Farey.AltCount
open Overlap
set_option maxHeartbeats 5000000

section Counting
variable {α β : Type} {P Q : α → Prop} {n m : Nat}

def Card (P : α → Prop) (n : Nat) :=
  ∃ xs : List α,xs.Nodup ∧ xs.length=n ∧ ∀ a,a ∈ xs ↔ P a

theorem Card.empty (p : ∀ x, ¬P x) : Card P 0 :=
  ⟨[],by simp,rfl,fun x => by simp [p x]⟩

theorem Card.singleton (a : α) (p : ∀ x,P x ↔ x=a) : Card P 1 :=
  ⟨[a],by simp,rfl,fun x => by simp [p x]⟩

theorem Card.change (c : Card P n) (q : ∀ x,P x ↔ Q x) : Card Q n := by
  obtain ⟨l,a,h,e⟩ := c
  exact ⟨l,a,h,fun x => (e x).trans (q x)⟩

theorem Card.union (p : Card P n) (q : Card Q m) (ne : ∀ x,P x → Q x → False) :
    Card (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨s,a,h,e⟩ := p
  obtain ⟨t,b,j,f⟩ := q
  refine ⟨s++t,List.nodup_append.mpr ⟨a,b,?_⟩,by simp [h,j],fun x =>
    List.mem_append.trans (or_congr (e x) (f x))⟩
  intro x u y v eq
  subst y;exact ne x ((e x).mp u) ((f x).mp v)

theorem map_nd {s : List α} (f : α → β) (inj : ∀ x y,f x=f y → x=y) (nd : s.Nodup) :
    (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have t := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih t.2⟩
    intro h
    obtain ⟨y,e,m⟩ := List.mem_map.mp h
    exact t.1 ((inj y x m) ▸ e)

theorem Card.image (p : Card P n) (f : α → β) (inj : ∀ x y,f x=f y → x=y) :
    Card (fun b => ∃ a,P a ∧ f a=b) n := by
  obtain ⟨s,a,h,e⟩ := p
  exact ⟨s.map f,map_nd f inj a,by simp [h],fun b => by simp only [List.mem_map,e]⟩

end Counting

variable {b u v m n x z y p q j k t s : Nat} {l w : List Nat}

def Edge (b x y p q : Nat) := p<4 ∧ q<4 ∧ y<b ∧ col b x y p q

def Run (b : Nat) : Nat → Nat → Nat → Nat → List Nat → Prop
  | _,_,p,q,[] => p=q ∧ p<4
  | x,z,p,q,y::w => ∃ s,Edge b x y p s ∧ Run b z x s q w

theorem Run.ends (r : Run b x z p q w) : p<4 ∧ q<4 := by
  induction w generalizing x z p with
  | nil => simp only [Run] at r;omega
  | cons a w ih =>
    rw [Run] at r
    obtain ⟨s,h,g⟩ := r
    exact ⟨h.1,(ih g).2⟩

theorem Edge.uniq (hb : 2≤b) (a : Edge b x y p q) (d : Edge b x y p t) : q=t := by
  obtain ⟨_,l,_,e,_,_⟩ := a
  obtain ⟨_,k,_,h,_,_⟩ := d
  rcases show q=0 ∨ q=1 ∨ q=2 ∨ q=3 by omega with rfl|rfl|rfl|rfl <;>
    rcases show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega with rfl|rfl|rfl|rfl <;>
      simp at e h ⊢ <;> omega

theorem Edge.digit (a : Edge b x y p q) (d : Edge b x t p q) : y=t := by
  have := a.2.2.2.1;have := d.2.2.2.1;omega

theorem Run.unique (hb : 2≤b) (r : Run b x z p q w) (s : Run b x z p t w) :
    q=t := by
  induction w generalizing x z p with
  | nil => simp only [Run] at r s;omega
  | cons y w ih =>
    rw [Run] at r s
    obtain ⟨p',a,d⟩ := r
    obtain ⟨p'',e,f⟩ := s
    have k := a.uniq hb e
    subst p''
    exact ih d f

theorem join :
    Run b x z p q (l++w) ↔
      ∃ j,Run b x z p j l ∧ Run b (alt x z l.length) (alt z x l.length) j q w := by
  induction l generalizing x z p with
  | nil =>
    simp only [List.nil_append,List.length_nil,Run,alt,Nat.zero_mod,ite_true]
    exact ⟨fun r => ⟨p,⟨rfl,r.ends.1⟩,r⟩,by rintro ⟨j,⟨rfl,_⟩,h⟩;exact h⟩
  | cons y l ih =>
    rw [List.cons_append,Run,List.length_cons,Alt.switch,Alt.switch]
    constructor
    · rintro ⟨s,h,g⟩
      obtain ⟨j,a,c⟩ := (ih (x:=z) (z:=x) (p:=s)).mp g
      exact ⟨j,by rw [Run];exact ⟨s,h,a⟩,c⟩
    rintro ⟨j,g,c⟩
    rw [Run] at g
    obtain ⟨s,h,a⟩ := g
    exact ⟨s,h,(ih (x:=z) (z:=x) (p:=s)).mpr ⟨j,a,c⟩⟩

def Free (b x z p q n : Nat) (w : List Nat) := w.length=n ∧ Run b x z p q w

end Ribbon.Farey.AltCount
