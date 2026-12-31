import DeficitVisit

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- A single 00 straddled by alternating bits. There are 242 letters. -/
def BreakAt (y : Nat) : Prop :=
  (∀ j, j<120 → G (O y j)=j%2) ∧ G (O y 120)=0 ∧
  ∀ j, j<121 → G (O y (121+j))=j%2

/-- The obstruction is local even if p is arbitrarily large. -/
theorem across (hp : 121≤p) (odd : p%2=1) (h : cycle x p (p+122)) (u : OneTurn x p) :
    BreakAt (O x (p-120)) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [shift,show p-120+j=p-121+j+1 by omega,u.2 _ (by omega)]
    omega
  · rw [shift,show p-120+120=p by omega]
    have a := h 0 (by omega)
    rw [Nat.zero_add] at a
    exact a.symm.trans u.1
  · intro j hj
    rw [shift,show p-120+(121+j)=j+1+p by omega,←h _ (by omega),u.2 _ (by omega)]

/-- The following are finite-window assumptions. They are propositions,
not axioms or claims that the native searches have been formalized. -/
def NoBreak : Prop := ∀ y, 0<y → ¬BreakAt y

def MiddleCheck (bound : Nat) : Prop :=
  ∀ y p, 0<y → 13≤p → p<121 → p%2=1 →
    cycle y p (bound+1-p) → ¬OneTurn y p

def ShortCheck : Prop :=
  ∀ y p, 0<y → 0<p → p≤12 → cycle y p 355 → 2*W (O y p)+1=2*W y+p →
    (p=7 ∨ p=9 ∨ p=11) ∧ ¬Visit (O y 118)

theorem cycle.part (h : cycle x p n) (le : i+m≤n) : cycle (O x i) p m := by
  intro j hj
  rw [shift,shift,← Nat.add_assoc]
  exact h _ (by omega)

theorem restrictPeriod (hx : 0<x) (hp : 13≤p) (h : cycle x p n)
    (w : 2*W (O x p)+1=2*W x+p)
    (hn : 2*p+121≤n) (hm : m≤n) (mid : MiddleCheck m) (big : NoBreak) : False := by
  have odd : p%2=1 := by omega
  obtain ⟨i,lt,u⟩ := finiteShape hx hp h (by omega) w
  by_cases below : p<121
  · exact mid _ _ (at_pos hx i) hp below odd (h.part (by omega)) u
  exact big _ (at_pos (at_pos hx i) (p-120)) (across (by omega) odd (h.part (by omega)) u)

/-- The uniform threshold for long p does not use MiddleCheck. -/
theorem longPeriod (hx : 0<x) (hp : 121≤p) (h : cycle x p n)
    (w : 2*W (O x p)+1=2*W x+p) (hn : 2*p+121≤n) : ∃ j, j+242≤n ∧ BreakAt (O x j) := by
  obtain ⟨i,lt,u⟩ := finiteShape hx (by omega) h (by omega) w
  have v := across hp (by omega) (h.part (i:=i) (by omega)) u
  rw [shift] at v
  exact ⟨_,by omega,v⟩

theorem closeToHalf (hx : 0<x) (hp : 0<p) (r : Repeats G x 0 p)
    (w : 2*W x+p≤2*W (O x p)+1)
    (low : ShortCheck) (mid : MiddleCheck m) (big : NoBreak) :
    (2*W (O x p)=2*W x+p ∧ ∀ i, G (O x i)+G (O x (i+1))=1) ∨
    (2*W (O x p)+1=2*W x+p ∧ (p=7 ∨ p=9 ∨ p=11) ∧
      VanLandingham.Lychrel 10 (O x 118) ∧ Coded.Lychrel ten (O x 119)) := by
  have a := count hx r
  by_cases z : run x p=0
  · left
    exact ⟨by omega,zeroDeficit hx hp r (by omega)⟩
  have u : 2*W (O x p)+1=2*W x+p := by omega
  have b : p≤12 := by
    apply Nat.le_of_not_gt
    intro gt
    have c : cycle x p (2*p+121+m) := fun i _ => r i (by omega)
    exact restrictPeriod hx gt c u (by omega) (by omega) mid big
  have small (i : Nat) : (p=7 ∨ p=9 ∨ p=11) ∧ ¬Visit (O (O x i) 118) := by
    have d := count (at_pos hx i) (after r i)
    rw [rotate hx r i] at d
    exact low _ _ (at_pos hx i) hp b (fun j _ => after r i j (by omega)) (by omega)
  right
  refine ⟨u,(small 0).1,clearTail (at_pos hx 118) ?_⟩
  intro i
  rw [shift,Nat.add_comm,←shift]
  exact (small i).2

end DecimalRead.Deficit
