import EndpointGrowth

/-!
Extra information on a gap between successive increases of length.
We keep the two opposite digit sums of EndpointGrowth and recover
two inequalities on the second sum directly from the columns.
-/
namespace DyadicGap
open EndpointGrowth Coded
set_option maxHeartbeats 1200000
variable {b t g k : Nat} {x y z w : Ends}

def Flat (b : Nat) (x y : Ends) : Prop :=
  Quiet b x y ∧ (x.q+1 < b → 2*x.q ≤ y.q)

def Rise (b : Nat) (x y : Ends) : Prop :=
  Jump b x y ∧ (y.s=1 →
    (x.q+1 < b → y.q = x.q+1) ∧ (b ≤ x.q → y.q+b = x.q+2))

inductive Run (b : Nat) : Ends → Ends → Nat → Prop
  | done (x : Ends) : Run b x x 0
  | step {x y z : Ends} {t : Nat} : Flat b x y → Run b y z t → Run b x z (t+1)

inductive Trace (b : Nat) : Ends → Nat → Nat → Prop
  | stop {x z : Ends} {t : Nat} : Run b x z t → z.s < 2*b → Trace b x t 0
  | more {x u y : Ends} {t m g : Nat} :
      Run b x u t → Rise b u y → Trace b y m g → Trace b x (t+1+m) (g+1)

theorem Trace.prefix (e : Flat b x y) (h : Trace b y t g) : Trace b x (t+1) g := by
  cases h with
  | stop gap hend => exact .stop (.step e gap) hend
  | @more _ u z len m g gap j rest =>
    rw [show len+1+m+1 = len+1+1+m by omega]
    exact .more (.step e gap) j rest

theorem Run.gap (h : Run b x z t) : Gap b x z t := by
  induction h with
  | done => exact .done _
  | step e _ ih => exact .step e.1 ih

theorem Run.lowSecond (h : Run b x z t) : z.q+1 ≤ (x.q+1)*2^t := by
  induction h with
  | done => simp
  | @step x y z t e _ ih =>
    have a := e.1
    unfold Quiet at a
    have p := Nat.mul_le_mul_right (2^t) (show y.q+1 ≤ 2*(x.q+1) by omega)
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (by grind)

/-- Once the second sum is sufficiently high, its distance from 2b
doubles up to one unit at each step. -/
theorem Run.highSecond (h : Run b x z t) (a : 2*b ≤ x.q+x.s+1) :
    2*b ≤ z.q + (2*b-x.q)*2^t ∧ z.q + (2*b-(x.q+1))*2^t + 1 ≤ 2*b
    ∨ 2*b ≤ x.q := by
  induction h with
  | done => simp; omega
  | @step x y z t e _ ih =>
    have q := e.1
    unfold Quiet at q
    by_cases bad : 2*b ≤ x.q
    · exact .inr bad
    have hy : y.q < 2*b := by omega
    obtain ⟨l,u⟩ := (ih (by omega)).resolve_right (by omega)
    have p := Nat.mul_le_mul_right (2^t) (show 2*b-y.q ≤ 2*(2*b-x.q) by omega)
    have d := Nat.mul_le_mul_right (2^t) (show 2*(2*b-(x.q+1)) ≤ 2*b-(y.q+1) by omega)
    rw [Nat.pow_succ]
    rw [show 2*(2*b-x.q)*2^t=(2*b-x.q)*(2^t*2) by grind] at p
    rw [show 2*(2*b-(x.q+1))*2^t=(2*b-(x.q+1))*(2^t*2) by grind] at d
    left
    omega

def Missing (b top : Nat) (z : Ends) : Prop :=
  z.s+1=top ∨ ∃ i : Nat, z.s+1+2^i=top ∧ 2*b ≤ z.q+2*2^i ∧ z.q+2^i+1 ≤ 2*b

theorem Run.middle (h : Run b x z t) (a : x.q+1=b) :
    Missing b ((x.s+1)*2^t) z := by
  induction h with
  | done => simp [Missing]
  | @step x y z t e rest ih =>
    have q := e.1
    unfold Quiet at q
    rw [Nat.pow_succ]
    by_cases eq : y.s = 2*x.s
    · clear ih
      have hy : 2*b ≤ y.q+y.s+1 := by omega
      have endval := rest.gap.high hy
      obtain ⟨l,u⟩ := (rest.highSecond hy).resolve_right (by omega)
      rw [show 2*b-y.q=2 by omega] at l
      rw [show 2*b-(y.q+1)=1 by omega,Nat.one_mul] at u
      exact .inr ⟨t, by grind,l,u⟩
    · have nxt : y.s+1 = 2*(x.s+1) := by clear ih; omega
      have same : (y.s+1)*2^t = (x.s+1)*(2^t*2) := by rw [nxt]; grind
      rw [← same]
      exact ih (by clear ih; omega)

/-- In the top half of a gap's numerical interval either the reset
was b-1, or we land exactly on the midpoint with bounded second sum. -/
theorem Run.topHalf (h : Run b x z (t+1)) (reset : x.q < b+x.s)
    (start : (x.s+1)*2^(t+1) ≤ z.s+2^t) :
    b ≤ x.q+1 ∧ (Missing b ((x.s+1)*2^(t+1)) z ∨
      (b ≤ x.q ∧ z.s+2^t=(x.s+1)*2^(t+1) ∧ z.q+1 ≤ x.s*2^(t+1))) := by
  cases h with
  | @step _ y _ _ e rest =>
    have q := e.1
    unfold Quiet at q
    have one : y.s = 2*x.s+1 := by
      by_cases bad : y.s = 2*x.s+1
      · exact bad
      have he : y.s=2*x.s := by omega
      have a := rest.gap.range.2
      rw [he] at a
      rw [Nat.pow_succ] at start
      have : (x.s+1)*(2^t*2) = (2*x.s+1)*2^t+2^t := by grind
      omega
    refine ⟨by omega, ?_⟩
    by_cases mid : x.q+1=b
    · exact .inl ((Run.step e rest).middle mid)
    have last := rest.gap.low (by omega)
    have p := Nat.mul_le_mul_right (2^t) (show y.q+1≤2*x.s by omega)
    rw [Nat.pow_succ]
    exact .inr ⟨by omega,by grind, Nat.le_trans rest.lowSecond (by grind)⟩

theorem Run.quarter (h : Run b x z (t+2)) (hs : x.s=1)
    (low : x.q+1 < b) (high : b ≤ 2*x.q) : 5*2^t ≤ z.s := by
  cases h with
  | @step _ y _ _ e next =>
    cases next with
    | @step _ u _ _ f rest =>
      have a := e.1
      have d := e.2 low
      have r := f.1
      unfold Quiet at a r
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show 5≤u.s by omega)) rest.gap.range.1

theorem flatColumns {a c d e : Fin b} {i j h k : Nat}
    (hs : 0 < x.s) (hi : i ≤ 1) (hj : j ≤ 1) (hh : h ≤ 1) (hk : k ≤ 1)
    (c1 : x.s = e.val+b*i) (c2 : x.q+i = d.val+b*j)
    (c3 : x.q+h = c.val+b*k) (c4 : x.s+k = a.val) :
    Flat b x ⟨a.val+e.val,c.val+d.val⟩ := by
  have lo := digit_cases hi c1
  have inner := digit_cases hj c2
  have outer := digit_cases hk c3
  simp only [Flat,Quiet]
  omega

theorem riseColumns {a c d : Fin b} {e i j h k : Nat} (hb : 1 < b)
    (hs : x.s < 2*b) (hi : i ≤ 1) (hk : k ≤ 1) (he : e < b)
    (hj : j ≤ 1) (hh : h ≤ 1) (c2 : x.q+i = d.val+b*j)
    (c3 : x.q+h = c.val+b*k) (c1 : x.s = e+b*i) (c4 : x.s+k = a.val+b) :
    Rise b x ⟨1+e,a.val+d.val⟩ := by
  have lo := digit_cases hi c1
  have inner := digit_cases hj c2
  have outer := digit_cases hk c3
  simp only [Rise,Jump]
  omega

open EndpointGrowth.Panel

theorem transition (hb : 1 < b) (p : Panel b) :
    ∃ p' : Panel b, add hb (value p.word) = value p'.word ∧
      ((p'.word.length = p.word.length ∧ Flat b p.ends p'.ends) ∨
       (p'.word.length = p.word.length+1 ∧ Rise b p.ends p'.ends)) := by
  have hp := p.valid
  have hq : p.ends.q+1 < 2*b := by simp only [ends]; omega
  obtain ⟨e,i,hi,c1⟩ := column hb hp.2
  obtain ⟨d,j,hj,c2⟩ := column (n := p.ends.q+i) hb (by omega)
  obtain ⟨m,h,hlen,hh,m0⟩ := mid_column hb p.middle j hj
  obtain ⟨c,k,hk,c3⟩ := column (n := p.ends.q+h) hb (by omega)
  have hs : p.ends.s+1 < 2*b := by simp only [ends]; omega
  obtain ⟨a,u,hu,c4⟩ := column (n := p.ends.s+k) hb (by omega)
  have main := column_sum c1 c2 m0 c3 c4
  have start : add hb (value p.word) = mirrorSum p.word := by
    rw [add, (correct hb p.word p.lead).2]
    rfl
  rw [start, sum_digits]
  rw [main, ← hlen]
  rcases digit_cases hu c4 with ⟨rfl,lo⟩ | ⟨rfl,up⟩
  · let v : Panel b := ⟨a,c,m,d,e,by omega⟩
    refine ⟨v, ?_, Or.inl ⟨?_, flatColumns hp.1 hi hj hh hk c1 c2 c3 lo⟩⟩
    · simp only [Nat.zero_mul, Nat.zero_add, v, word, four_sides]
    · simp [v,word,hlen]
  · let one : Fin b := ⟨1,hb⟩
    let v : Panel b := ⟨one,a,c::m,d,e,Nat.zero_lt_succ 0⟩
    refine ⟨v, ?_, Or.inr ⟨?_, riseColumns hb hp.2 hi hk e.isLt hj hh c2 c3 c1 up⟩⟩
    · change _ = value ([one] ++ ([a,c] ++ (m ++ [d,e])))
      rw [value_append, four_sides]
      have head : value [one] = 1 := by simp [value,fromLow,one]
      have len : ([a,c] ++ (m ++ [d,e])).length = m.length+4 := by simp
      rw [head,len,Nat.pow_add]
    · simp [v,word,hlen]

theorem traceOf (hb : 1 < b) (p : Panel b) (n : Nat) :
    ∃ g, Trace b p.ends n g ∧
      (digits hb (iterate hb (value p.word) n)).length = p.word.length+g := by
  induction n generalizing p with
  | zero =>
    refine ⟨0,.stop (.done _) p.valid.2,?_⟩
    rw [iterate,(correct hb p.word p.lead).2, List.length_reverse,Nat.add_zero]
  | succ n ih =>
    obtain ⟨v,hv,step⟩ := transition hb p
    obtain ⟨m,trace,len⟩ := ih v
    rw [iterate,hv,len]
    rcases step with ⟨same,quiet⟩ | ⟨longer,jump⟩
    · exact ⟨m,.prefix quiet trace,by omega⟩
    · refine ⟨m+1,?_,by omega⟩
      rw [show n+1=0+1+n by omega]
      exact .more (.done _) jump trace

end DyadicGap
