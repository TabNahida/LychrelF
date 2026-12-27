import AltShared

/-! The two joint four-letter runs and their free connecting path. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 4600000
variable {b x z y l i j k p q s t r f : Nat} {w : List Nat}

theorem supply (hb : 4≤b) (lt : x<z) (hz : z<b)
    (g : Pattern b x z p q r f l i j k) : Shared b x z p q r f l i j k := by
  rcases g with
    ⟨rfl,rfl,rfl,rfl,rfl,e⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rcases e with
      ⟨a,rfl,rfl,rfl,rfl⟩|⟨a,rfl,rfl,rfl,rfl⟩|
      ⟨a,c,rfl,rfl,rfl,rfl⟩|⟨a,c,rfl,rfl,rfl,rfl⟩
    · refine ⟨2,0,1,0,0,0,?_⟩;simp [Edge,col];omega
    · refine ⟨3,3,3,1,3,2,?_⟩;simp [Edge,col];omega
    · refine ⟨2,1,3,0,1,2,?_⟩;simp [Edge,col];omega
    refine ⟨3,2,1,1,2,0,?_⟩;simp [Edge,col];omega
  · exact ⟨2,0,1,1,3,2,by simp [Edge,col]⟩
  exact ⟨2,0,1,1,3,2,by simp [Edge,col]⟩

theorem firstFour :
    (Run b x z p r [l,i,j,k] ∧ Run b z x q f [l,i,j,k]) ↔
    Shared b x z p q r f l i j k := by
  simp only [Run]
  constructor
  · rintro ⟨⟨a,e1,c,e3,d,e5,r',e7,rfl,_⟩,⟨A,e2,C,e4,D,e6,f',e8,rfl,_⟩⟩
    exact ⟨a,c,d,A,C,D,e1,e2,e3,e4,e5,e6,e7,e8⟩
  rintro ⟨a,c,d,A,C,D,e1,e2,e3,e4,e5,e6,e7,e8⟩
  exact ⟨⟨a,e1,c,e3,d,e5,r,e7,rfl,e7.2.1⟩,⟨A,e2,C,e4,D,e6,f,e8,rfl,e8.2.1⟩⟩

def Joined (b x z p q f : Nat) (w : List Nat) :=
  Run b x z p q w ∧ Run b z x q f (w.take 4)

theorem joinedIff (hb : 4≤b) (lt : x<z) (hz : z<b) :
    Joined b x z p q f (l::i::j::k::w) ↔
      ∃ r,Pattern b x z p q r f l i j k ∧ Run b x z r q w := by
  have split : Run b x z p q (l::i::j::k::w) ↔
      ∃ r,Run b x z p r [l,i,j,k] ∧ Run b x z r q w := by
    simpa [alt] using (join (l:=[l,i,j,k]) (w:=w) (b:=b) (x:=x) (z:=z) (p:=p) (q:=q))
  unfold Joined
  rw [split,show (l::i::j::k::w).take 4=[l,i,j,k] by rfl]
  constructor
  · rintro ⟨⟨r,g,a⟩,e⟩
    exact ⟨r,restrict hb lt hz (firstFour.mp ⟨g,e⟩),a⟩
  rintro ⟨r,d,a⟩
  obtain ⟨g,e⟩ := firstFour.mpr (supply hb lt hz d)
  exact ⟨⟨r,g,a⟩,e⟩

#print axioms joinedIff
end Ribbon.Farey.AltCount
