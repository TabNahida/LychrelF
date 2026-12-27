import DyadicGap

/-!
One full unit saved per increase in width, apart from four distances
to the next power of two. The weights are assigned at increases only.
-/
namespace DyadicGap
open EndpointGrowth
set_option maxHeartbeats 1400000
variable {b p d t r : Nat} {x y z : Ends}

structure Zone (b p d : Nat) : Prop where
  size : 8≤p
  sum : b+d=16*p
  left : d≤4*p
  right : 4≤d
  avoid : d≠2*p+3
  dyadic : ∃ j : Nat, p=2^j

def credit (b p d : Nat) (x : Ends) : Nat :=
  if 16≤x.s then 3
  else if 8≤x.s ∨ (5≤x.s ∧ d≤6) then 2
  else if 4≤x.s ∨ x.s=2 ∨ (x.s=3 ∧ d<2*p) ∨
      (x.s=1 ∧ x.q+1<b ∧ (15≤d ∨ b≤2*x.q)) then 1
  else 0

theorem Zone.large (a : Zone b p d) : 96≤b ∧ 12*p≤b ∧ b<16*p := by
  have := a.sum
  have := a.size
  have := a.left
  have := a.right
  omega

theorem Zone.threshold (a : Zone b p d) (h : 16*p≤z.s) (j : Jump b z y) :
    2 ≤ credit b p d y := by
  have := a.sum
  have := a.right
  have := a.large
  unfold Jump at j
  unfold credit
  split <;> grind

theorem Zone.power (a : Zone b p d) (i : Nat) (lo : p<2^i) (hi : 2^i<4*p) :
    2^i=2*p := by
  obtain ⟨m,rfl⟩ := a.dyadic
  rw [show 4*2^m=2^(m+2) by rw [Nat.pow_add]; omega] at hi
  rw [Nat.pow_lt_pow_iff_right (by decide : 1<2)] at lo hi
  rw [show i=m+1 by omega, Nat.pow_succ,Nat.mul_comm]

theorem Zone.missing (a : Zone b p d) (h : Missing b (16*p) z) (j : Rise b z y) :
    1 ≤ credit b p d y := by
  have size := a.size
  have hb := a.large
  have total := a.sum
  have small := a.left
  have lower := a.right
  have skip := a.avoid
  have reset := j.1
  unfold Jump at reset
  by_cases good : 4≤y.s ∨ y.s=2 ∨ (y.s=3 ∧ d<2*p)
  · unfold credit; split <;> grind
  rcases h with all | ⟨i,eq,lo,hi⟩
  · omega
  by_cases three : y.s=3
  · have := a.power i (by omega) (by omega)
    omega
  have one : y.s=1 := by omega
  have change := (j.2 one).2 (by omega)
  have ok : y.q+1 < b ∧ (15≤d ∨ b≤2*y.q) := by omega
  simp [credit,one,ok.1,ok.2]

theorem Zone.near (a : Zone b p d) (h : Run b x z (t+1))
    (top : (x.s+1)*2^(t+1)=16*p) (reset : x.q<b+x.s)
    (start : 16*p≤z.s+2^t) (j : Rise b z y)
    (edge : z.s+2^t=16*p → x.s=1 ∧ d=4*p) :
    b≤x.q+1 ∧ 1≤credit b p d y := by
  have key := h.topHalf reset (by omega)
  rw [top] at key
  refine ⟨key.1, ?_⟩
  rcases key.2 with m | ⟨_,e,u⟩
  · exact a.missing m j
  obtain ⟨one,last⟩ := edge e
  rw [one, Nat.pow_succ] at top u
  have size := a.size
  have total := a.sum
  have jump := j.1
  unfold Jump at jump
  have c : y.s=1 := by omega
  have change := (j.2 c).1 (by omega)
  have lo : y.q+1<b := by omega
  have big : 15≤d := by omega
  simp [credit,c,lo,big]

theorem Run.lower (h : Run b x z t) {k : Nat} (hs : k≤x.s) :
    k*2^t ≤ z.s := Nat.le_trans (Nat.mul_le_mul_right _ hs) h.gap.range.1

theorem Run.upper (h : Run b x z t) {k : Nat} (hs : x.s<k) :
    z.s < k*2^t := Nat.lt_of_lt_of_le h.gap.range.2 (Nat.mul_le_mul_right _ hs)

theorem Run.small (h : Run b x z t) {k : Nat} (hs : z.s<k*2^t) :
    x.s<k := Nat.lt_of_not_le (fun hn => Nat.not_le.mpr hs (h.lower hn))

theorem Run.big (h : Run b x z t) {k : Nat} (hs : k*2^t≤z.s) :
    k≤x.s := Nat.le_of_not_lt (fun hn => Nat.not_lt.mpr hs (h.upper hn))

theorem Zone.longest (a : Zone b p d) (eq : p=2^r)
    (h : Run b x z (r+4)) (j : Rise b z y) (pos : 0<x.s) :
    2 + credit b p d x ≤ credit b p d y := by
  have pow : 2^(r+4)=16*p := by rw [eq,Nat.pow_add]; omega
  have up := a.large
  have jump := j.1
  unfold Jump at jump
  have short := h.small (k := 2) (by rw [pow]; omega)
  have lo := h.lower pos
  rw [pow] at lo
  have cy := a.threshold (by omega) j.1
  have total := a.sum
  by_cases zero : credit b p d x=0
  · omega
  have enough : credit b p d x=1 ∧ x.q+1<b ∧ (15≤d ∨ b≤2*x.q) := by
    unfold credit at *
    split at zero <;> grind
  have large : 16≤y.s := by
    by_cases big : 15≤d
    · omega
    have lo' := h.quarter (by omega) enough.2.1 (by omega)
    rw [Nat.pow_add _ r 2,←eq] at lo'
    omega
  simp [credit,large,show x.s=1 by omega,enough.2.1,enough.2.2]

theorem Zone.long (a : Zone b p d) (eq : p=2^r)
    (h : Run b x z (r+3)) (j : Rise b z y) (pos : 0<x.s) (reset : x.q<b+x.s) :
    1 + credit b p d x ≤ credit b p d y := by
  have pow : 2^(r+3)=8*p := by rw [eq,Nat.pow_add]; omega
  have up := a.large
  have jump := j.1
  unfold Jump at jump
  have short := h.small (k := 4) (by rw [pow]; omega)
  have cx : credit b p d x≤1 := by unfold credit; split <;> grind
  by_cases large : 2≤x.s
  · have lo := h.lower large
    rw [pow] at lo
    have cy := a.threshold (by omega) j.1
    omega
  by_cases exceptional : y.s=b
  · rw [show credit b p d y=3 by simp [credit,show 16≤y.s by omega]]
    omega
  have pow2 : 2^(r+2)=4*p := by rw [eq,Nat.pow_add]; omega
  have total := a.sum
  have e : x.s=1 := by omega
  obtain ⟨q,cy⟩ := a.near h (by rw [e,pow];omega) reset (by omega) j (by intro;omega)
  have cx0 : credit b p d x=0 := by simp [credit,e,show ¬x.q+1<b by omega]
  omega

theorem Zone.mid (a : Zone b p d) (eq : p=2^r)
    (h : Run b x z (r+2)) (j : Rise b z y) (reset : x.q<b+x.s) :
    credit b p d x ≤ credit b p d y := by
  have pow : 2^(r+2)=4*p := by rw [eq,Nat.pow_add]; omega
  have up := a.large
  have jump := j.1
  unfold Jump at jump
  have short := h.small (k := 8) (by rw [pow]; omega)
  have cx : credit b p d x≤2 := by unfold credit; split <;> grind
  by_cases exceptional : y.s=b
  · rw [show credit b p d y=3 by simp [credit,show 16≤y.s by omega]]
    omega
  by_cases large : 4≤x.s
  · have lo := h.lower large
    rw [pow] at lo
    exact Nat.le_trans cx (a.threshold (by omega) j.1)
  have mid := h.big (k := 3) (by rw [pow]; omega)
  have e : x.s=3 := by omega
  by_cases dn : d<2*p
  · have pow2 : 2^(r+1)=2*p := by rw [eq,Nat.pow_succ]; omega
    have total := a.sum
    have cy := (a.near h (by rw [e,pow];omega) reset (by omega) j (by intro;omega)).2
    simpa [credit,e,dn] using (show 1 ≤ credit b p d y from cy)
  · simp [credit,e,dn]

theorem Zone.short (a : Zone b p d) (eq : p=2^r)
    (h : Run b x z (r+1)) (j : Rise b z y) (reset : x.q<b+x.s) :
    credit b p d x ≤ 1+credit b p d y := by
  have pow : 2^(r+1)=2*p := by rw [eq,Nat.pow_succ]; omega
  have up := a.large
  have size := a.size
  have jump := j.1
  unfold Jump at jump
  have short := h.small (k := 16) (by rw [pow]; omega)
  have cx : credit b p d x≤2 := by unfold credit; split <;> grind
  by_cases large : 8≤x.s
  · have lo := h.lower large
    rw [pow] at lo
    have cy := a.threshold (by omega) j.1
    omega
  by_cases exceptional : y.s=b
  · rw [show credit b p d y=3 by simp [credit,show 16≤y.s by omega]]
    omega
  by_cases dn : d≤6
  · have total := a.sum
    have mid := h.big (k := 7) (by rw [pow]; omega)
    have e : x.s=7 := by omega
    have cy := (a.near h (by rw [e,pow];omega) reset (by omega) j (by intro;omega)).2
    omega
  · unfold credit; split <;> grind

theorem Zone.saving (a : Zone b p d) (eq : p=2^r)
    (h : Run b x z t) (j : Rise b z y) (pos : 0<x.s) (reset : x.q<b+x.s) :
    t+1 + credit b p d x ≤ r+3 + credit b p d y := by
  have up := a.large
  have jump := j.1
  unfold Jump at jump
  have limit := h.gap.time (k := 0) (m := r+5)
      (by rw [Nat.pow_add,←eq]; omega) (by simpa)
  have bound : credit b p d x≤3 := by unfold credit; split <;> grind
  rcases (show t=r+4 ∨ t=r+3 ∨ t=r+2 ∨ t=r+1 ∨ t=r ∨ t<r by omega)
    with ht|ht|ht|ht|ht|ht
  · subst t; have := a.longest eq h j pos; omega
  · subst t; have := a.long eq h j pos reset; omega
  · subst t; have := a.mid eq h j reset; omega
  · subst t; have := a.short eq h j reset; omega
  · by_cases big : 16≤x.s
    · have lo := h.lower big
      rw [ht,←eq] at lo
      have := a.threshold lo j.1
      omega
    · have : credit b p d x≤2 := by unfold credit; split <;> grind
      omega
  · omega
end DyadicGap
