import ThresholdList

/-! Choose k of n variable sums equal to two, let the rest be zero or eighteen, and finish with two ones. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

def choicesAt (qs : List (List Nat)) (q : Nat) := qs.map (q::·)
def unmarked (qs : List (List Nat)) := choicesAt qs 0 ++ choicesAt qs 18

def tray : Nat → Nat → List (List Nat)
  | 0,0 => [[1,1]]
  | 0,_+1 => []
  | n+1,0 => unmarked (tray n 0)
  | n+1,k+1 => unmarked (tray n (k+1)) ++ choicesAt (tray n k) 2

def pick : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => pick n (k+1)+pick n k

theorem outside (n k : Nat) (e : n<k) : tray n k=[] ∧ pick n k=0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,b⟩ := ih k (by omega)
      obtain ⟨c,d⟩ := ih (k+1) (by omega)
      simp [tray,pick,unmarked,choicesAt,a,b,c,d]

theorem count (n k : Nat) : (tray n k).length=pick n k*2^(n-k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [tray,pick]
  | succ n ih =>
    cases k with
    | zero =>
      have p : pick n 0=1 := by cases n <;> rfl
      simp [tray,unmarked,choicesAt,ih,pick,Nat.pow_succ,p];omega
    | succ k =>
      have e : pick n (k+1)*2^(n-(k+1))+pick n (k+1)*2^(n-(k+1))=
          pick n (k+1)*2^(n-k) := by
        by_cases h : n<k+1
        · simp [(outside n _ h).2]
        rw [show n-k=n-(k+1)+1 by omega,Nat.pow_succ,←Nat.mul_assoc];omega
      simp only [tray,unmarked,choicesAt,List.length_append,List.length_map,ih,pick,e]
      rw [show n+1-(k+1)=n-k by omega,Nat.add_mul]

theorem different (n k : Nat) : (tray n k).Nodup := by
  have left (rs : List (List Nat)) (d : rs.Nodup) (q : Nat) : (choicesAt rs q).Nodup :=
    List.Pairwise.map _ (fun _ _ ne z => ne (List.cons.inj z).2) d
  have pair (rs : List (List Nat)) (d : rs.Nodup) : (unmarked rs).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨left rs d 0,left rs d 18,?_⟩
    simp [choicesAt]
  induction n generalizing k with
  | zero => cases k <;> simp [tray]
  | succ n ih =>
    cases k with
    | zero => exact pair _ (ih 0)
    | succ k =>
      rw [tray]
      apply List.pairwise_append.mpr
      refine ⟨pair _ (ih _),left _ (ih _) 2,?_⟩
      simp [unmarked,choicesAt]
      grind

#print axioms count
#print axioms different
end DecimalThreshold
