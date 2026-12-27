import BitDivisors

/-! Separate the words with a proper divisor period and count
ordered records with both low phases included. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def divSum (f : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => divSum f v d + if d+1 ∣ v then f (d+1) else 0

def sieve : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,v => tally v - divSum (sieve k) v (v-1)

def primitiveCount (v : Nat) := sieve v v

theorem parts (h : 0<v) (f : Nat → Nat)
    (ok : ∀ i,0<i → i≤n → Card (Least i) (f i)) :
    Card (fun xs => ∃ d,d≤n ∧ As v d xs) (divSum f v n) := by
  induction n with
  | zero =>
    apply Card.empty
    rintro _ ⟨_,a,b,_⟩
    omega
  | succ n ih =>
    have prev := ih (fun i p l => ok i p (by omega))
    have last : Card (As v (n+1)) (if n+1 ∣ v then f (n+1) else 0) := by
      split
      · next d => exact scale h (by omega) d (ok _ (by omega) (by omega))
      apply Card.empty
      rintro _ ⟨_,d,_⟩
      contradiction
    rw [divSum]
    apply (prev.union last ?_).change
    · intro xs
      constructor
      · rintro (⟨d,p,r⟩|r)
        · exact ⟨_,by omega,r⟩
        exact ⟨_,by omega,r⟩
      rintro ⟨d,p,r⟩
      by_cases e : d=n+1
      · subst d;exact .inr r
      exact .inl ⟨d,by omega,r⟩
    rintro _ ⟨d,l,a⟩ b
    have := single h a b
    omega

theorem reduced (h : 0<v) (l : v≤n) : Card (Least v) (sieve n v) := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    have prior := parts (n:=v-1) h (sieve n) (fun k a b => ih a (by omega))
    have allWords := exactTally h
    obtain ⟨k,m⟩ := subset (Q:=Least v) allWords (by
      rintro _ ⟨Y,dy,p,e,r⟩
      exact ⟨Y,dy,p.1,e,r⟩)
    have whole : Card (Allows v) (divSum (sieve n) v (v-1)+k) := by
      apply (prior.union m ?_).change
      · intro xs
        rw [classify h]
        constructor
        · rintro (⟨d,a,b⟩|z)
          · exact ⟨d,by omega,b⟩
          exact ⟨v,by omega,h,Nat.dvd_refl _,z⟩
        rintro ⟨d,j,k⟩
        by_cases e : d=v
        · subst d;exact .inr k.2.2
        exact .inl ⟨d,by omega,k⟩
      rintro _ ⟨d,a,b⟩ c
      have := single h b (show As v v _ from ⟨h,Nat.dvd_refl _,c⟩)
      omega
    have z := sameCard whole allWords
    rw [sieve,←z,Nat.add_sub_cancel_left]
    exact m

def Each (v : Nat) (t : Record) :=
  ∃ X Y,Digits 2 X ∧ Digits 2 Y ∧ Primitive X 2 ∧ Primitive Y v ∧
    (∀ n,Located X Y n) ∧ (X 0,sample Y 0 v)=t

theorem both (t : Record) :
    Each v t ↔ (∃ xs,Least v xs ∧ (0,xs)=t) ∨ (∃ xs,Least v xs ∧ (1,flip xs)=t) := by
  constructor
  · rintro ⟨X,Y,dx,dy,p,q,h,rfl⟩
    by_cases u : X 0=0
    · have e := asFirst dx p u;subst X
      exact .inl ⟨_,⟨Y,dy,q,rfl,h⟩,rfl⟩
    have v0 : X 0=1 := by have := dx 0;omega
    have e := asFirst (bar_digits (by decide) X) (barPrim dx p)
      (by unfold bar;rw [v0])
    right
    refine ⟨_,⟨_,bar_digits (by decide) _,barPrim dy q,rfl,?_⟩,?_⟩
    · intro n
      obtain ⟨c,d,r⟩ := (locations dx dy).mp (h n)
      have s := complement (by decide) dx dy r
      rw [e] at s
      exact (locations dig (bar_digits (by decide) _)).mpr ⟨_,_,s⟩
    rw [←mapped (bar_digits (by decide) Y),
        show bar 2 (bar 2 Y)=Y by funext i;unfold bar;have := dy i;omega,v0]
  rintro (⟨_,⟨Y,dy,q,rfl,h⟩,rfl⟩|⟨_,⟨Y,dy,q,rfl,h⟩,rfl⟩)
  · exact ⟨_,_,dig,dy,prim,q,h,rfl⟩
  refine ⟨_,_,bar_digits (by decide) _,bar_digits (by decide) _,barPrim dig prim,barPrim dy q,
    ?_,by rw [mapped dy];rfl⟩
  intro n
  obtain ⟨c,d,r⟩ := (locations dig dy).mp (h n)
  exact (locations (bar_digits (by decide) _) (bar_digits (by decide) _)).mpr
    ⟨_,_,complement (by decide) dig dy r⟩

theorem orders (h : 0<v) : Card (Each v) (2*primitiveCount v) := by
  have e : Card (Least v) (primitiveCount v) := reduced h (Nat.le_refl _)
  have a := e.image (fun xs => (0,xs) : List Nat → Record) (by simp)
  have b := e.image (fun xs => (1,flip xs) : List Nat → Record) (by
    intro x y r
    have t := congrArg Four.flip (congrArg Prod.snd r)
    simpa only [complementTwice] using t)
  rw [Nat.two_mul]
  apply (a.union b (by rintro _ ⟨_,_,rfl⟩ ⟨_,_,z⟩;simp at z)).change
  exact fun x => (both x).symm

#print axioms orders
end Ribbon.Binary.Loop
