import AltPaths

/-! Four possible boundary states. For a fixed low digit the legal
next states depend only on whether it is a bottom, top or interior
digit. A matrix multiplication counts high words, not just paths. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 8000000

variable {b m n x z y p q i j k t s : Nat} {l w : List Nat}

inductive Kind where
  | low | mid | high

def kind (b x : Nat) := if x=0 then Kind.low else if x+1=b then Kind.high else Kind.mid

def allow (k : Kind) (p q : Nat) : Bool :=
  match k with
  | .low => if p<2 then q/2==p%2 else p==q
  | .mid => q/2==p%2
  | .high => if p<2 then p==q else q/2==p%2

theorem possible (hb : 3≤b) (hx : x<b) (hp : p<4) (hq : q<4) :
    (∃ y,Edge b x y p q) ↔ allow (kind b x) p q=true := by
  let A := x+b*(q/2)+q%2
  let B := b*(p%2)+p/2
  have e : (∃ y,Edge b x y p q) ↔
      B≤A ∧ A<B+b ∧ p/2≤x+b*(q/2) ∧ x+b*(q/2)≤2*(b-1)+p/2 := by
    unfold A B Edge col
    constructor
    · rintro ⟨_,_,_,_,_,_,_⟩;omega
    intro h
    exact ⟨A-B,by unfold A B;omega⟩
  rw [e]
  unfold A B kind
  rcases show p=0 ∨ p=1 ∨ p=2 ∨ p=3 by omega with rfl|rfl|rfl|rfl <;>
    rcases show q=0 ∨ q=1 ∨ q=2 ∨ q=3 by omega with rfl|rfl|rfl|rfl <;>
    (repeat' split) <;> simp [allow] <;> omega

def Branch (b x z p q n j : Nat) (w : List Nat) :=
  ∃ y l,Edge b x y p j ∧ Free b z x j q n l ∧ y::l=w

theorem branchCount (hb : 3≤b) (hx : x<b) (hp : p<4) (hj : j<4)
    (g : Card (Free b z x j q n) m) :
    Card (Branch b x z p q n j) (if allow (kind b x) p j then m else 0) := by
  split
  · rename_i f
    obtain ⟨y,e⟩ := (possible hb hx hp hj).mpr f
    apply (g.image (List.cons y) (fun _ _ a => (List.cons.inj a).2)).change
    intro w
    constructor
    · rintro ⟨l,t,rfl⟩
      exact ⟨y,l,e,t,rfl⟩
    rintro ⟨z,l,v,t,rfl⟩
    exact ⟨l,t,by rw [e.digit v]⟩
  rename_i f
  apply Card.empty
  rintro w ⟨y,l,e,_,_⟩
  exact f ((possible hb hx hp hj).mp ⟨y,e⟩)

theorem disjoint (hb : 2≤b) (a : Branch b x z p q n i w)
    (d : Branch b x z p q n j w) : i=j := by
  obtain ⟨s,u,e,_,rfl⟩ := a
  obtain ⟨t,l,f,_,eq⟩ := d
  have := (List.cons.inj eq).1
  subst t
  exact e.uniq hb f

abbrev Vec := Nat → Nat

def times (k : Kind) (f : Vec) (p : Nat) :=
  (if allow k p 0 then f 0 else 0) + (if allow k p 1 then f 1 else 0) +
  (if allow k p 2 then f 2 else 0) + (if allow k p 3 then f 3 else 0)

theorem grow (hb : 3≤b) (hx : x<b) (hp : p<4) {f : Vec}
    (ih : ∀ j,j<4 → Card (Free b z x j q n) (f j)) :
    Card (Free b x z p q (n+1)) (times (kind b x) f p) := by
  have t (j) (hj : j<4) := branchCount hb hx hp hj (ih j hj)
  have ne (i j) (e : i≠j) (w : List Nat) (a : Branch b x z p q n i w)
      (d : Branch b x z p q n j w) := e (disjoint (by omega) a d)
  have a := (t 0 (by decide)).union (t 1 (by decide)) (ne 0 1 (by decide))
  have d := a.union (t 2 (by decide)) (by
    rintro w (g|g) h <;> exact ne _ _ (by decide) w g h)
  have g := d.union (t 3 (by decide)) (by
    rintro w ((g|g)|g) h <;> exact ne _ _ (by decide) w g h)
  apply g.change
  intro w
  constructor
  · have sub (j) (h : Branch b x z p q n j w) : Free b x z p q (n+1) w := by
      obtain ⟨y,l,g,⟨e,t⟩,rfl⟩ := h
      exact ⟨by rw [List.length_cons,e],by rw [Run];exact ⟨_,g,t⟩⟩
    rintro (((s|s)|s)|s) <;> exact sub _ s
  rintro ⟨len,h⟩
  cases w with
  | nil => simp at len
  | cons y l =>
    rw [Run] at h
    obtain ⟨j,e,v⟩ := h
    have y' : Branch b x z p q n j (y::l) := ⟨y,l,e,⟨by simpa using len,v⟩,rfl⟩
    have := e.2.1
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl y'))
    · exact .inl (.inl (.inr y'))
    · exact .inl (.inr y')
    exact .inr y'

def weight : Kind → Kind → Nat → Nat → Vec
  | _,_,q,0 => fun p => if p=q then 1 else 0
  | a,d,q,n+1 => times a (weight d a q n)

theorem countFree (hb : 3≤b) (hx : x<b) (hz : z<b) (hp : p<4) (q n : Nat) :
    Card (Free b x z p q n) (weight (kind b x) (kind b z) q n p) := by
  induction n generalizing x z p with
  | zero =>
    simp only [weight]
    by_cases e : p=q
    · rw [ite_eq_left e]
      apply Card.singleton []
      intro w
      constructor
      · intro h;exact List.length_eq_zero_iff.mp h.1
      rintro rfl
      exact ⟨rfl,by rw [Run];exact ⟨e,hp⟩⟩
    rw [ite_eq_right e]
    apply Card.empty
    rintro w ⟨l,r⟩
    have : w=[] := List.length_eq_zero_iff.mp l
    subst w;simp [Run,e] at r
  | succ n ih =>
    rw [weight]
    exact grow hb hx hp (fun j t => ih hz hx t)

#print axioms countFree
end Ribbon.Farey.AltCount
