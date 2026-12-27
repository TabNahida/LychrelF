import AltCounts

/-! Sum over increasing low words. The other half follows by
simultaneously complementing all digits. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 6000000

variable {b t : Nat} {a : Record}

def Asc (b t : Nat) (a : Record) :=
  a.1<a.2.1 ∧ a.2.1<b ∧ Hit b a.1 a.2.1 (2*t+1) a.2.2

def Adj (b t : Nat) (a : Record) :=
  Listed b t 0 1 a ∨ Interior b t (b-3) a ∨ Listed b t (b-2) (b-1) a

def Other (b t : Nat) (a : Record) :=
  b=4 ∧ (Listed b t 0 2 a ∨ Listed b t 1 3 a)

theorem decompose (hb : 4≤b) : Asc b t a ↔ Adj b t a ∨ Other b t a := by
  rcases a with ⟨x,z,w⟩
  simp only [Asc,Adj,Other,Interior,Listed]
  constructor
  · rintro ⟨lt,hz,d⟩
    by_cases e : z=x+1
    · left
      by_cases r : x=0
      · subst x;subst z;exact .inl ⟨rfl,rfl,d⟩
      right
      by_cases g : x≤b-3
      · subst z;exact .inl ⟨x,by omega,g,rfl,rfl,d⟩
      have endPt : x=b-2 := by omega
      have zz : z=b-1 := by omega
      rw [endPt,zz] at d
      exact .inr ⟨endPt,zz,d⟩
    right
    rcases (additional hb lt hz e).mp d with ⟨r,f,s,_⟩|⟨r,f,s,_⟩
    · rw [f,s] at d;exact ⟨r,.inl ⟨f,s,d⟩⟩
    rw [f,s] at d;exact ⟨r,.inr ⟨f,s,d⟩⟩
  rintro ((⟨rfl,rfl,d⟩|⟨_,_,_,rfl,rfl,d⟩|⟨rfl,rfl,d⟩)|
      ⟨_,(⟨rfl,rfl,d⟩|⟨rfl,rfl,d⟩)⟩) <;> exact ⟨by omega,by omega,d⟩

def quaternary (b : Nat) := if b=4 then 2 else 1

def half (b t : Nat) :=
  match t with
  | 0 => 1
  | 1 => 8*(b-3)+2*quaternary b
  | n+2 => 32*(b-3)*4^n + 7*quaternary b*3^n

theorem sum (_hb : 4≤b) (t : Nat) :
    bottom t+((b-3)*(4*inner t)+upper t)+(if b=4 then low4 t+high4 t else 0)=half b t := by
  cases t with
  | zero => simp [half,bottom,inner,upper,low4,high4]
  | succ t =>
    cases t with
    | zero =>
      simp only [half,bottom,inner,upper,low4,high4,quaternary];split <;> omega
    | succ t =>
      simp only [half,bottom,inner,upper,low4,high4,quaternary]
      rw [←Nat.mul_assoc 4 8,←Nat.mul_assoc (b-3) (4*8),Nat.mul_comm (b-3) (4*8),
          show (4:Nat)*8=32 by rfl]
      split <;> omega

theorem ascending (hb : 4≤b) (t : Nat) : Card (Asc b t) (half b t) := by
  have a : Card (Adj b t) (bottom t+((b-3)*(4*inner t)+upper t)) := by
    have pair := (interiors hb t (b-3) (by omega)).union (atTop hb t) (by
      rintro w ⟨x,_,_,z,_⟩ ⟨e,_⟩;omega)
    exact (atZero hb t).union pair (by
      rintro w ⟨p,_⟩ (⟨x,_,_,z,_⟩|⟨e,_⟩) <;> omega)
  have g : Card (Other b t) (if b=4 then low4 t+high4 t else 0) := by
    split
    · rename_i e;subst b
      apply ((specialLow t).union (specialHigh t) (by
        rintro w ⟨p,_⟩ ⟨q,_⟩;omega)).change
      intro a;simp [Other]
    rename_i e
    exact Card.empty (fun _ k => e k.1)
  rw [←sum hb t]
  apply (a.union g ?_).change
  · exact fun _ => (decompose hb).symm
  rintro a (⟨p,q,_⟩|⟨x,_,_,p,q,_⟩|⟨p,q,_⟩) ⟨_,(⟨r,s,_⟩|⟨r,s,_⟩)⟩ <;> omega

#print axioms ascending
end Ribbon.Farey.AltCount
