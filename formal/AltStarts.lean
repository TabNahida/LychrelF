import AltWide

/-! Forgetting the initial boundary gives exactly one collision
type, and only at a three-letter high period. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 6200000
variable {b x z p q i j k l f a g h : Nat} {w : List Nat}

theorem fixedStart (hb : 4≤b) (lt : x<z) (hz : z<b)
    (r : Joined b x z p q f (l::i::j::k::w))
    (s : Joined b x z a g h (l::i::j::k::w)) : p=a := by
  obtain ⟨_,u,_⟩ := (joinedIff hb lt hz).mp r
  obtain ⟨_,v,_⟩ := (joinedIff hb lt hz).mp s
  unfold Pattern at u v
  rcases u with t|t|t <;> rcases v with y|y|y <;> omega

theorem twoStarts (hb : 5≤b) (lt : x<z) (hz : z<b) (pq : p<q) :
    (Five b x z p i j k ∧ Five b x z q i j k) ↔
    p=0 ∧ q=1 ∧ 0<x ∧ z=x+1 ∧ z+1<b ∧ i=z ∧ j=z ∧ k+1=x := by
  constructor
  · rintro ⟨r,s⟩
    have u := fiveType hb lt hz r
    have v := fiveType hb lt hz s
    clear r s
    unfold Type3 at u v
    rcases u with t|⟨e,t|t|t|t⟩ <;> grind (splits := 18)
  rintro ⟨rfl,rfl,c,e,l,rfl,rfl,g⟩
  exact ⟨realize hb lt hz (.inr ⟨e,.inr (.inr (.inl ⟨c,g,.inr
      (.inr ⟨rfl,rfl,.inr ⟨rfl,l⟩⟩)⟩))⟩),
    realize hb lt hz (.inr ⟨e,.inr (.inr (.inl ⟨c,g,.inr
      (.inr ⟨rfl,rfl,.inl rfl⟩)⟩))⟩)⟩

#print axioms twoStarts
end Ribbon.Farey.AltCount
