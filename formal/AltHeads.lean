import AltGate

/-! Disjoint union over the allowed high prefixes. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 6000000
variable {b x z n y l i j k p q r f t : Nat} {w : List Nat}
abbrev Lang := List Nat → Prop

def Hit (b x z n : Nat) (w : List Nat) :=
  w.length=n+4 ∧ ∃ p q f,Joined b x z p q f w

def Head (l i j k : Nat) (P : Lang) : Lang := fun w =>
  ∃ s,P s ∧ l::i::j::k::s=w

theorem countHead {P : Lang} (e : Card P n) (l i j k : Nat) :
    Card (Head l i j k P) n :=
  e.image (fun s => l::i::j::k::s) (by intro x y h;simpa using h)

theorem hit (hb : 4≤b) (lt : x<z) (hz : z<b) :
    Hit b x z n w ↔
      ∃ l i j k p q r f, Pattern b x z p q r f l i j k ∧ Head l i j k (Free b x z r q n) w := by
  constructor
  · rintro ⟨len,a,h,d,g⟩
    match w with
    | [] | [_] | [_,_] | [_,_,_] => simp at len
    | l::i::j::k::s =>
      obtain ⟨r,e,t⟩ := (joinedIff hb lt hz).mp g
      exact ⟨l,i,j,k,a,h,r,d,e,s,⟨by simp at len;omega,t⟩,rfl⟩
  rintro ⟨l,i,j,k,p,q,r,f,g,s,⟨len,w⟩,rfl⟩
  exact ⟨by simp [len],p,q,f,(joinedIff hb lt hz).mpr ⟨r,g,w⟩⟩

theorem ordinaryHead (hb : 4≤b) (hz : z<b) (e : z=x+1) (n : Nat) (w : List Nat) :
    Hit b x z n w ↔
      (z+1<b ∧ Head x x z z (Free b x z 2 2 n) w) ∨ (0<x ∧ Head z z x x (Free b x z 2 2 n) w) ∨
      (0<x ∧ z+1<b ∧ Head x z z x (Free b x z 2 2 n) w) ∨ (0<x ∧ z+1<b ∧ Head z x x z (Free b x z 2 2 n) w) := by
  rw [hit hb (by omega) hz]
  constructor
  · rintro ⟨l,i,j,k,p,q,r,f,(⟨_,rfl,rfl,rfl,rfl,a⟩|a|a),u⟩
    · rcases a with ⟨h,rfl,rfl,rfl,rfl⟩|⟨h,rfl,rfl,rfl,rfl⟩|
        ⟨h,g,rfl,rfl,rfl,rfl⟩|⟨h,g,rfl,rfl,rfl,rfl⟩
      · exact .inl ⟨h,u⟩
      · exact .inr (.inl ⟨h,u⟩)
      · exact .inr (.inr (.inl ⟨h,g,u⟩))
      exact .inr (.inr (.inr ⟨h,g,u⟩))
    · omega
    omega
  rintro (⟨h,u⟩|⟨h,u⟩|⟨h,g,u⟩|⟨h,g,u⟩)
  · exact ⟨x,x,z,z,1,2,2,1,.inl ⟨e,rfl,rfl,rfl,rfl,.inl ⟨h,rfl,rfl,rfl,rfl⟩⟩,u⟩
  · exact ⟨z,z,x,x,1,2,2,1,.inl ⟨e,rfl,rfl,rfl,rfl,.inr (.inl ⟨h,rfl,rfl,rfl,rfl⟩)⟩,u⟩
  · exact ⟨x,z,z,x,1,2,2,1,.inl ⟨e,rfl,rfl,rfl,rfl,.inr (.inr
      (.inl ⟨h,g,rfl,rfl,rfl,rfl⟩))⟩,u⟩
  exact ⟨z,x,x,z,1,2,2,1,.inl ⟨e,rfl,rfl,rfl,rfl,.inr (.inr
    (.inr ⟨h,g,rfl,rfl,rfl,rfl⟩))⟩,u⟩

theorem additional (hb : 4≤b) (lt : x<z) (hz : z<b) (e : z≠x+1) :
    Hit b x z n w ↔
      (b=4 ∧ x=0 ∧ z=2 ∧ Head 3 1 1 3 (Free b x z 3 0 n) w) ∨
      (b=4 ∧ x=1 ∧ z=3 ∧ Head 0 2 2 0 (Free b x z 1 1 n) w) := by
  rw [hit hb lt hz]
  constructor
  · rintro ⟨l,i,j,k,p,q,r,f,(a|⟨h,d,s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
        ⟨h,d,s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩),u⟩
    · exact (e a.1).elim
    · exact .inl ⟨h,d,s,u⟩
    exact .inr ⟨h,d,s,u⟩
  rintro (⟨h,d,s,u⟩|⟨h,d,s,u⟩)
  · exact ⟨3,1,1,3,2,0,3,2,.inr (.inl ⟨h,d,s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩),u⟩
  exact ⟨0,2,2,0,3,1,1,0,.inr (.inr ⟨h,d,s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩),u⟩

theorem fourHeads {P : Lang} (ne : x≠z) (a : Card P n) :
    Card (fun w => Head x x z z P w ∨ Head z z x x P w ∨
        Head x z z x P w ∨ Head z x x z P w) (4*n) := by
  have h := (countHead a x z z x).union (countHead a z x x z) (by
    rintro w ⟨l,_,rfl⟩ ⟨r,_,e⟩;exact ne (List.cons.inj e).1.symm)
  have g := (countHead a z z x x).union h (by
    rintro w ⟨l,_,rfl⟩ (⟨r,_,e⟩|⟨r,_,e⟩) <;> simp at e <;> grind)
  have t := (countHead a x x z z).union g (by
    rintro w ⟨l,_,rfl⟩ (⟨r,_,e⟩|⟨r,_,e⟩|⟨r,_,e⟩) <;> simp at e <;> grind)
  rwa [show 4*n=n+(n+(n+n)) by omega]

#print axioms ordinaryHead
end Ribbon.Farey.AltCount
