import DyadicGain

/-!
Two residual distances save half a step. The right coordinates are
different in the two cases. We multiply waiting times by two.
-/
namespace DyadicGap
open EndpointGrowth
set_option maxHeartbeats 1400000
variable {b p d t r : Nat} {x y z : Ends}

def middleCredit (x : Ends) : Nat :=
  if 4≤x.s then 3 else if 2≤x.s then 1 else 0

structure HalfZone (b p : Nat) : Prop where
  size : 8≤p
  sum : b+3=14*p

theorem HalfZone.barrier (a : HalfZone b p)
    (h : Run b x z (r+3)) (eq : p=2^r) (reset : x.q<b+x.s)
    (j : Rise b z y) (one : x.s=1) : 2≤y.s := by
  have size := a.size
  have total := a.sum
  have jump := j.1
  unfold Jump at jump
  by_cases two : 2≤y.s
  · exact two
  have pow : 2^(r+3)=8*p := by rw [eq,Nat.pow_add];omega
  have pow2 : 2^(r+2)=4*p := by rw [eq,Nat.pow_add];omega
  have key := h.topHalf reset (by rw [one,pow];omega)
  rw [one,pow] at key
  rcases key.2 with m|⟨_,e,_⟩
  · rcases m with all|⟨i,missing,_⟩
    · omega
    have lt : 2^(r+1)<2^i := by rw [Nat.pow_succ,←eq];omega
    have gt : 2^i<2^(r+2) := by omega
    rw [Nat.pow_lt_pow_iff_right (by decide : 1<2)] at lt gt
    omega
  · omega

theorem HalfZone.saving (a : HalfZone b p) (eq : p=2^r)
    (h : Run b x z t) (j : Rise b z y) (pos : 0<x.s) (reset : x.q<b+x.s) :
    2*(t+1)+middleCredit x ≤ 2*r+7+middleCredit y := by
  have size := a.size
  have total := a.sum
  have jump := j.1
  unfold Jump at jump
  have limit := h.gap.time (k := 0) (m := r+5)
      (by rw [Nat.pow_add,←eq]; omega) (by simpa)
  have bounds : middleCredit x ≤ 3 ∧ (x.s<4 → middleCredit x ≤ 1) ∧
      (x.s=1 → middleCredit x=0) := by unfold middleCredit;split <;> grind
  have jumpHigh : 16*p≤z.s → middleCredit y=3 := by
    intro
    simp [middleCredit,show 4≤y.s by omega]
  rcases (show t=r+4 ∨ t=r+3 ∨ t=r+2 ∨ t≤r+1 by omega) with ht|ht|ht|ht
  · subst t
    have lo := h.lower pos
    rw [Nat.pow_add,←eq] at lo
    have := h.small (k:=2) (by rw [Nat.pow_add,←eq];omega)
    omega
  · subst t
    have := h.small (k:=4) (by rw [Nat.pow_add,←eq];omega)
    by_cases two : 2≤x.s
    · have lo := h.lower two
      rw [Nat.pow_add,←eq] at lo
      omega
    · have := a.barrier h eq reset j (by omega)
      have : 1≤middleCredit y := by unfold middleCredit; split <;> grind
      omega
  · subst t
    by_cases four : 4≤x.s
    · have lo := h.lower four
      rw [Nat.pow_add,←eq] at lo
      omega
    · omega
  · omega

def lastCredit (b : Nat) (x : Ends) : Nat :=
  if 8≤x.s then 5 else if 6≤x.s then 4 else if 3≤x.s then 3
  else if x.s=2 ∨ x.q=b then 2 else 0

structure LastZone (b p : Nat) : Prop where
  size : 8≤p
  sum : b+2=16*p

theorem LastZone.barrier (a : LastZone b p)
    (h : Run b x z (t+1)) (top : (x.s+1)*2^(t+1)=16*p) (mag : 2<2^t)
    (reset : x.q<b+x.s) (j : Rise b z y) :
    x.q+1=b ∨ 8≤y.s := by
  have size := a.size
  have total := a.sum
  have jump := j.1
  unfold Jump at jump
  by_cases big : y.s=b
  · omega
  have key := h.topHalf reset (by omega)
  rw [top] at key
  by_cases same : x.q+1=b
  · omega
  cases h with
  | @step _ m _ _ e rest =>
    have flat := e.1
    unfold Quiet at flat
    have endval := rest.gap.low (by omega)
    have first : m.s=2*x.s+1 := by omega
    rw [Nat.pow_succ] at top
    have identity : (x.s+1)*(2^t*2) = m.s*2^t+2^t := by grind
    omega

theorem LastZone.small (a : LastZone b p)
    (h : Run b x z (t+1)) (top : (x.s+1)*2^(t+1)=16*p) (mag : 2<2^t)
    (reset : x.q<b+x.s) (j : Rise b z y) :
    2≤lastCredit b y ∧ (x.q≠b ∨ 8≤y.s) := by
  have size := a.size
  have total := a.sum
  have jump := j.1
  unfold Jump at jump
  rcases a.barrier h top mag reset j with same|big
  · refine ⟨?_,by omega⟩
    by_cases grows : 2≤y.s
    · unfold lastCredit; split <;> grind
    have c : y.s=1 := by omega
    have key := h.middle same
    rw [top] at key
    rcases key with all|⟨i,eq,lo,hi⟩
    · omega
    have change := (j.2 c).2 (by omega)
    simp [lastCredit,c,show y.q=b by omega]
  · simp [lastCredit,big]

theorem LastZone.threshold (a : LastZone b p) (h : 16*p≤z.s) (j : Rise b z y) :
    3≤lastCredit b y ∧ (18*p≤z.s → lastCredit b y=5) := by
  have := a.size
  have := a.sum
  have j' := j.1
  unfold Jump at j'
  have lo : 3≤y.s := by omega
  have hi : 18*p≤z.s → 8≤y.s := by omega
  unfold lastCredit
  split <;> grind

theorem LastZone.saving (a : LastZone b p) (eq : p=2^r)
    (h : Run b x z t) (j : Rise b z y) (pos : 0<x.s) (reset : x.q<b+x.s) :
    2*(t+1)+lastCredit b x ≤ 2*r+7+lastCredit b y := by
  have size := a.size
  have total := a.sum
  have jump := j.1
  unfold Jump at jump
  have limit := h.gap.time (k := 0) (m := r+5)
      (by rw [Nat.pow_add,←eq]; omega) (by simpa)
  have bounds : lastCredit b x ≤ 5 ∧ (x.s<8 → lastCredit b x ≤ 4) ∧
      (x.s<6 → lastCredit b x ≤ 3) ∧ (x.s<3 → lastCredit b x ≤ 2) ∧
      (x.s=1 → x.q≠b → lastCredit b x=0) := by
    unfold lastCredit
    split <;> grind
  by_cases big : 8≤y.s
  · rw [show lastCredit b y=5 by simp [lastCredit,big]]
    by_cases longest : t=r+4
    · have lo := h.small (k:=2) (by rw [longest,Nat.pow_add,←eq];omega)
      omega
    · by_cases long : t=r+3
      · have lo := h.small (k:=4) (by rw [long,Nat.pow_add,←eq];omega)
        omega
      · omega
  have small : z.s < b+7 := by omega
  rcases (show t=r+4 ∨ t=r+3 ∨ t=r+2 ∨ t=r+1 ∨ t≤r by omega) with ht|ht|ht|ht|ht
  · subst t
    have lo := h.lower pos
    rw [Nat.pow_add,←eq] at lo
    have cy := a.threshold (by omega) j
    have first := h.small (k:=2) (by rw [Nat.pow_add,←eq];omega)
    by_cases same : x.q=b
    · cases h with
      | @step _ m _ _ e rest =>
        have flat := e.1
        unfold Quiet at flat
        have high := rest.lower (k:=3) (by omega)
        rw [Nat.pow_add,←eq] at high
        omega
    · omega
  · subst t
    have first := h.small (k:=3) (by rw [Nat.pow_add,←eq];omega)
    by_cases two : 2≤x.s
    · have lo := h.lower two
      rw [Nat.pow_add,←eq] at lo
      have := a.threshold (by omega) j
      omega
    · have := a.small h (by rw [show x.s=1 by omega,Nat.pow_add _ r 3,←eq];omega)
        (by rw [Nat.pow_add,←eq];omega) reset j
      omega
  · subst t
    have first := h.small (k:=5) (by rw [Nat.pow_add,←eq];omega)
    by_cases four : 4≤x.s
    · have lo := h.lower four
      rw [Nat.pow_add,←eq] at lo
      have := a.threshold (by omega) j
      omega
    · have lo := h.big (k:=3) (by rw [Nat.pow_add,←eq];omega)
      have := a.small h (by rw [show x.s=3 by omega,Nat.pow_add _ r 2,←eq];omega)
        (by rw [Nat.pow_add,←eq];omega) reset j
      omega
  · subst t
    by_cases eight : 8≤x.s
    · have lo := h.lower eight
      rw [Nat.pow_add,←eq] at lo
      have := a.threshold (by omega) j
      omega
    · have lo := h.big (k:=7) (by rw [Nat.pow_add,←eq];omega)
      have := a.small h (by rw [show x.s=7 by omega,Nat.pow_add,←eq];omega)
        (by omega) reset j
      omega
  · omega
end DyadicGap
