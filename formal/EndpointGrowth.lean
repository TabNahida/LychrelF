import CodedLychrel

/-!
A two-pair obstruction to slow digit growth for ordinary reverse-and-add.
The first part is a statement about finite walks. The connection with
actual integers uses Coded.digits and Coded.iterate at the end of the file.
-/

namespace EndpointGrowth
open Coded

structure Ends where
  s : Nat
  q : Nat

variable {b t g r : Nat} {x y z w : Ends}

/-- Necessary conditions at one step without an increase in width. -/
def Quiet (b : Nat) (x y : Ends) : Prop :=
  0 < x.s ∧ x.s < b ∧
  ((x.q + 1 < b ∧ y.s = 2*x.s ∧ y.q ≤ 2*x.q + 1) ∨
   (x.q + 1 = b ∧
     ((y.s = 2*x.s ∧ y.q = 2*x.q) ∨ (y.s = 2*x.s+1 ∧ y.q = x.q))) ∨
   (b ≤ x.q ∧ y.s = 2*x.s+1 ∧ 2*x.q ≤ y.q+2*b ∧ y.q+2*b ≤ 2*x.q+1))

/-- Necessary conditions at an overflow. The exceptional sum b-1 is allowed. -/
def Jump (b : Nat) (x y : Ends) : Prop :=
  0 < y.s ∧ y.s ≤ b ∧ y.q < b + y.s ∧ x.s < 2*b ∧
  ((x.s+1 = b ∧ y.s = b) ∨ x.s+1 = b+y.s)

inductive Gap (b : Nat) : Ends → Ends → Nat → Prop
  | done (x : Ends) : Gap b x x 0
  | step {x y z : Ends} {t : Nat} : Quiet b x y → Gap b y z t → Gap b x z (t+1)

inductive Walk (b : Nat) : Ends → Nat → Nat → Prop
  | stop {x z : Ends} {t : Nat} : Gap b x z t → z.s < 2*b → Walk b x t 0
  | more {x u y : Ends} {t m g : Nat} :
      Gap b x u t → Jump b u y → Walk b y m g → Walk b x (t+1+m) (g+1)

theorem Walk.prefix (e : Quiet b x y) (h : Walk b y t g) : Walk b x (t+1) g := by
  cases h with
  | stop gap hend => exact .stop (.step e gap) hend
  | @more _ u z len m g gap j rest =>
    rw [show len+1+m+1 = len+1+1+m by omega]
    exact .more (.step e gap) j rest

theorem Quiet.range (h : Quiet b x y) : 2*x.s ≤ y.s ∧ y.s ≤ 2*x.s+1 := by
  unfold Quiet at h
  omega

theorem Gap.range (h : Gap b x z t) :
    x.s * 2^t ≤ z.s ∧ z.s < (x.s+1) * 2^t := by
  induction h with
  | done => simp
  | @step x y z t e _ ih =>
    have lo := Nat.mul_le_mul_right (2^t) e.range.1
    have hi := Nat.mul_le_mul_right (2^t) (show y.s+1 ≤ 2*x.s+2 by have := e.range; omega)
    rw [Nat.pow_succ]
    constructor
    · apply Nat.le_trans _ ih.1
      grind
    · apply Nat.lt_of_lt_of_le ih.2
      grind

/-- A small second sum forces zero carries throughout the gap. -/
theorem Gap.low (h : Gap b x z t) (a : x.q < x.s) : z.s = x.s * 2^t := by
  induction h with
  | done => simp
  | @step x y z t e _ ih =>
    unfold Quiet at e
    have eq : y.s = 2*x.s := by omega
    rw [ih (by omega), eq, Nat.pow_succ]
    grind

/-- A large second sum forces one carries throughout the gap. -/
theorem Gap.high (h : Gap b x z t) (a : 2*b ≤ x.q+x.s+1) :
    z.s+1 = (x.s+1) * 2^t := by
  induction h with
  | done => simp
  | @step x y z t e _ ih =>
    unfold Quiet at e
    have eq : y.s = 2*x.s+1 := by omega
    rw [ih (by omega), eq, Nat.pow_succ]
    grind

/-- From q = b-1 the appended binary digits omit at most one one. -/
theorem Gap.middle (h : Gap b x z t) (a : x.q+1 = b) :
    z.s+1 = (x.s+1)*2^t ∨ ∃ j : Nat, z.s+1+2^j = (x.s+1)*2^t := by
  induction h with
  | done => simp
  | @step x y z t e rest ih =>
    unfold Quiet at e
    rw [Nat.pow_succ]
    by_cases eq : y.s = 2*x.s
    · clear ih
      have endval := rest.high (by omega)
      right
      exact ⟨t, by grind⟩
    · have nxt : y.s+1 = 2*(x.s+1) := by clear ih; omega
      have same : (y.s+1)*2^t = (x.s+1)*(2^t*2) := by rw [nxt]; grind
      rw [← same]
      exact ih (by clear ih; omega)

def top (r : Nat) := 2^(3*r+3)
def small (r : Nat) := 2^r
def square (r : Nat) := 2^(2*r)

def Band (b r : Nat) := 0 < r ∧ top r < b+4*square r ∧ b+3*square r ≤ top r

theorem square_pos (r : Nat) : 0 < square r := Nat.two_pow_pos _

theorem factor (r : Nat) : top r = small r * (8*square r) := by
  unfold top small square
  rw [show 3*r+3 = r+(3+2*r) by omega, Nat.pow_add, Nat.pow_add _ 3]

theorem Band.size (band : Band b r) : 4*square r < b ∧ b < top r := by
  have pos : 1 ≤ small r := Nat.two_pow_pos _
  have := Nat.mul_le_mul_right (8*square r) pos
  have := factor r
  have := square_pos r
  unfold Band at band
  omega

theorem not_between (r j : Nat) :
    ¬ (2*square r < 2^j ∧ 2^j < 4*square r) := by
  have a : 2*square r = 2^(2*r+1) := by unfold square; rw [Nat.pow_succ]; omega
  have d : 4*square r = 2^(2*r+2) := by unfold square; rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [a,d,Nat.pow_lt_pow_iff_right (by decide),Nat.pow_lt_pow_iff_right (by decide)]
  omega

/-- A short initial prefix followed by a sum in the specified dyadic interval. -/
theorem near_top (hs : 0 < x.s) (sm : x.s < small r) (h : Gap b x z t)
    (lo : top r < z.s+4*square r) (hi : z.s+1+2*square r < top r) :
    top r = (x.s+1)*2^t ∧ 8*square r ≤ 2^t := by
  have hr := h.range
  have sq := square_pos r
  have pos := Nat.two_pow_pos t
  have bnd : 2^t ≤ top r := by
    have := Nat.mul_le_mul_right (2^t) hs
    omega
  have le : t ≤ 3*r+3 := (Nat.pow_le_pow_iff_right (by decide)).mp bnd
  have wide : 8*square r ≤ 2^t := by
    apply Nat.le_of_not_lt
    intro bad
    have a : 8*square r = 2^(2*r+3) := by unfold square; rw [Nat.pow_add]; omega
    rw [a, Nat.pow_lt_pow_iff_right (by decide)] at bad
    have cut := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 2*r+2 by omega)
    rw [Nat.pow_add, show (2:Nat)^2 = 4 by decide] at cut
    have smallbound := Nat.mul_le_mul_right (2^t) (show x.s+1 ≤ small r by omega)
    have bigbound := Nat.mul_le_mul_left (small r) cut
    have half : top r = 2*(small r * (square r*4)) := by rw [factor]; grind
    change small r * 2^t ≤ small r * (square r*4) at bigbound
    have pm := Nat.mul_le_mul_right (square r*4) (show 1 ≤ small r by exact Nat.two_pow_pos r)
    omega
  have fact : top r = 2^(3*r+3-t)*2^t := by
    unfold top
    rw [← Nat.pow_add, Nat.sub_add_cancel le]
  have aa : x.s < 2^(3*r+3-t) := Nat.lt_of_mul_lt_mul_right (a := 2^t) (by omega)
  have lt : 2^(3*r+3-t) < x.s+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [Nat.add_mul]
    have sub := hr.2
    rw [Nat.add_mul] at sub
    omega
  exact ⟨by rw [fact, show 2^(3*r+3-t) = x.s+1 by omega], wide⟩

/-- In the dyadic band a small reset is necessarily followed by a large one. -/
theorem reset (band : Band b r) (hs : 0 < x.s) (sm : x.s < small r)
    (hq : x.q < b+x.s) (h : Gap b x z t) (jump : Jump b z w) : square r ≤ w.s := by
  apply Nat.le_of_not_lt
  intro bad
  have size := band.size
  have sq := square_pos r
  have lo : top r < z.s+4*square r := by unfold Band Jump at *; omega
  have hi : z.s+1+2*square r < top r := by unfold Band Jump at *; omega
  obtain ⟨eq,wide⟩ := near_top hs sm h lo hi
  by_cases fixed : x.q+1 = b
  · rcases h.middle fixed with simple | ⟨j,half⟩
    · omega
    · exact not_between r j (by omega)
  cases h with
  | done => simp at wide; omega
  | @step x y z t first rest =>
    have pos := Nat.two_pow_pos t
    unfold Quiet at first
    rw [Nat.pow_succ] at eq wide
    by_cases ordinary : y.s = 2*x.s
    · have hi' := rest.range.2
      rw [ordinary] at hi'
      have rel : (x.s+1)*(2^t*2) = (2*x.s+1)*2^t + 2^t := by grind
      omega
    · have yy : y.s = 2*x.s+1 := by omega
      have yq : y.q < y.s := by omega
      have rel : (x.s+1)*(2^t*2) = y.s*2^t + 2^t := by grind
      have := rest.low yq
      omega

/-- Potential applied immediately after each overflow. -/
def credit (r a : Nat) :=
  if 2*square r ≤ a then r+1 else if square r ≤ a then r else 0

theorem Gap.time (h : Gap b x z t) (bound : z.s < 2^m)
    (start : 2^k ≤ x.s) : t+1+k ≤ m := by
  have lo := h.range.1
  have prod := Nat.mul_le_mul_right (2^t) start
  rw [← Nat.pow_add] at prod
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
            (show 2^(k+t) < 2^m by omega)
  omega

theorem gap_length (band : Band b r) (h : Gap b x z t) (jump : Jump b z w)
    (start : 2^k ≤ x.s) :
    t+1+k ≤ 3*r+3+(if 2*square r ≤ w.s then 1 else 0) := by
  have size := band.size
  split
  · apply h.time _ start
    rw [Nat.pow_succ]
    change z.s < top r * 2
    unfold Jump at jump
    omega
  · rw [Nat.add_zero]
    apply h.time _ start
    change z.s < top r
    unfold Jump Band at *
    omega

theorem amortized (band : Band b r) (hs : 0 < x.s) (hq : x.q < b+x.s)
    (h : Gap b x z t) (jump : Jump b z w) :
    t+1+credit r x.s ≤ 2*r+3+credit r w.s := by
  by_cases huge : 2*square r ≤ x.s
  · have h2 : 2^(2*r+1) ≤ x.s := by rw [Nat.pow_succ]; unfold square at huge; omega
    have := gap_length band h jump h2
    unfold credit
    split at this <;> (repeat' split) <;> omega
  by_cases high : square r ≤ x.s
  · have := gap_length (k := 2*r) band h jump high
    unfold credit
    split at this <;> (repeat' split) <;> omega
  by_cases middle : small r ≤ x.s
  · have := gap_length (k := r) band h jump middle
    unfold credit
    split at this <;> (repeat' split) <;> omega
  have big := reset band hs (by omega) hq h jump
  have := gap_length (k := 0) band h jump (by simp; omega)
  unfold credit
  split at this <;> (repeat' split) <;> omega

theorem aligned (band : Band b r) (h : Walk b x t g)
    (hs : 0 < x.s) (hq : x.q < b+x.s) :
    t+credit r x.s ≤ (2*r+3)*g + (3*r+3) := by
  induction h with
  | @stop x z t gap last =>
    have final : z.s < 2^(3*r+3+1) := by
      rw [Nat.pow_succ]
      change z.s < top r * 2
      have := band.size
      omega
    by_cases high : square r ≤ x.s
    · have := gap.time (k := 2*r) final high
      have := band.1
      unfold credit
      (repeat' split) <;> omega
    · have := gap.time (k := 0) final (by simp; omega)
      unfold credit
      (repeat' split) <;> omega
  | more gap jump _ ih =>
    have := amortized band hs hq gap jump
    have rest := ih jump.1 jump.2.2.1
    rw [Nat.mul_succ]
    omega

theorem finite_walk (band : Band b r) (h : Walk b x t g) (hs : 0 < x.s) :
    t ≤ (2*r+3)*g + (4*r+3) := by
  cases h with
  | stop gap last =>
    have final : _ < 2^(3*r+3+1) := Nat.lt_of_lt_of_le last (by
      rw [Nat.pow_succ]
      change 2*b ≤ top r * 2
      have := band.size
      omega)
    have := gap.time (k := 0) final (by simp; omega)
    omega
  | more gap jump rest =>
    have := gap_length (k := 0) band gap jump (by simp; omega)
    have tail := aligned band rest jump.1 jump.2.2.1
    rw [Nat.mul_succ]
    unfold credit at tail
    split at this <;> (repeat' split at tail) <;> omega

/-! Connecting the walk equations to actual reverse-and-add. -/

/-- A canonical word with two digits available at each end. -/
structure Panel (b : Nat) where
  a : Fin b
  c : Fin b
  middle : Word b
  d : Fin b
  e : Fin b
  leading : 0 < a.val

def Panel.word (p : Panel b) := [p.a,p.c] ++ (p.middle ++ [p.d,p.e])
def Panel.ends (p : Panel b) : Ends := ⟨p.a.val+p.e.val, p.c.val+p.d.val⟩

theorem Panel.valid (p : Panel b) : 0 < p.ends.s ∧ p.ends.s < 2*b := by
  have := p.leading
  simp only [ends]
  omega

theorem Panel.lead (p : Panel b) : 0 < Coded.lead p.word := by
  simpa [Coded.lead,Panel.word] using p.leading

theorem word_bound (_hb : 1 < b) (w : Word b) : value w < b^w.length := by
  induction w with
  | nil => simp [value,fromLow]
  | cons a w ih =>
    change value ([a] ++ w) < _
    rw [value_append, List.length_cons, Nat.pow_succ]
    have hi := Nat.mul_le_mul_right (b^w.length) a.isLt
    have ha : value [a] = a.val := by simp [value,fromLow]
    rw [ha]
    rw [Nat.mul_comm (b^w.length) b]
    rw [Nat.succ_mul] at hi
    omega

theorem column {n : Nat} (hb : 1 < b) (hn : n < 2*b) :
    ∃ (e : Fin b) (v : Nat), v ≤ 1 ∧ n = e.val + b*v := by
  refine ⟨⟨n%b, Nat.mod_lt _ (by omega)⟩, n/b, ?_, (Nat.mod_add_div _ _).symm⟩
  have := (Nat.div_lt_iff_lt_mul (x := n) (by omega : 0 < b)).mpr hn
  omega

theorem fixed_width (hb : 1 < b) (k n : Nat) (h : n < b^k) :
    ∃ w : Word b, w.length = k ∧ value w = n := by
  induction k generalizing n with
  | zero =>
    simp at h
    exact ⟨[], by simp [value,fromLow,h]⟩
  | succ k ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨w,hw,hv⟩ := ih (n/b) ((Nat.div_lt_iff_lt_mul (by omega)).mpr h)
    let digit : Fin b := ⟨n%b, Nat.mod_lt _ (by omega)⟩
    refine ⟨w ++ [digit], by simp [hw], ?_⟩
    rw [value_append,hv]
    have hd : value [digit] = n%b := by simp [value,digit,fromLow]
    rw [hd]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n b

theorem mid_column (hb : 1 < b) (m : Word b) (c : Nat) (hc : c ≤ 1) :
    ∃ (m' : Word b) (h : Nat),
      m'.length = m.length ∧ h ≤ 1 ∧
      mirrorSum m + c = value m' + b^m.length*h := by
  have i := word_bound hb m
  have j := word_bound hb m.reverse
  rw [List.length_reverse] at j
  have hbound : mirrorSum m + c < 2*b^m.length := by unfold mirrorSum; omega
  let v := mirrorSum m + c
  have pos := Nat.pow_pos (n := m.length) (by omega : 0 < b)
  obtain ⟨m',hw,hv⟩ := fixed_width hb m.length _ (Nat.mod_lt v pos)
  have := (Nat.div_lt_iff_lt_mul pos).mpr hbound
  exact ⟨m', v/b^m.length, hw, by unfold v; omega, by rw [hv]; exact (Nat.mod_add_div _ _).symm⟩

theorem two_digits (a c : Fin b) : value [a,c] = a.val*b+c.val := by
  simp [value, fromLow, Nat.mul_comm, Nat.add_comm]

theorem four_sides (a c d e : Fin b) (m : Word b) :
    value ([a,c] ++ (m ++ [d,e])) =
      ((a.val*b+c.val)*b^m.length+value m)*b^2 + (d.val*b+e.val) := by
  rw [value_append, value_append, two_digits, two_digits]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_add]
  grind

theorem sum_digits (p : Panel b) :
    mirrorSum p.word =
      ((p.ends.s*b+p.ends.q)*b^p.middle.length+mirrorSum p.middle)*b^2 +
       (p.ends.q*b+p.ends.s) := by
  unfold mirrorSum Panel.word Panel.ends
  rw [four_sides]
  have eq : ([p.a,p.c] ++ (p.middle ++ [p.d,p.e])).reverse =
          [p.e,p.d] ++ (p.middle.reverse ++ [p.c,p.a]) := by simp
  rw [eq, four_sides, List.length_reverse]
  grind

theorem column_sum {s q B m m' d e a c i j h k u : Nat}
    (e1 : s = e + b*i) (e2 : q+i = d + b*j) (m0 : m+j = m'+B*h)
    (e3 : q+h = c+b*k) (e4 : s+k = a+b*u) :
    ((s*b+q)*B+m)*b^2 + (q*b+s) =
      u*(B*b^4) + (((a*b+c)*B+m')*b^2 + (d*b+e)) := by
  have high : s*b+q+h = a*b+c + b^2*u := by grind
  have low : q*b+s = d*b+e + b^2*j := by grind
  rw [low]
  grind

theorem digit_cases {n v d : Nat} (hc : v ≤ 1) (h : n = d+b*v) :
    (v = 0 ∧ n = d) ∨ (v = 1 ∧ n = d+b) := by
  rcases (show v=0 ∨ v=1 by omega) with rfl | rfl <;> simp_all

theorem no_overflow {a c d e : Fin b} {i j h k : Nat}
    (hs : 0 < x.s) (hi : i ≤ 1) (hj : j ≤ 1) (hh : h ≤ 1) (hk : k ≤ 1)
    (c1 : x.s = e.val+b*i) (c2 : x.q+i = d.val+b*j)
    (c3 : x.q+h = c.val+b*k) (c4 : x.s+k = a.val) :
    Quiet b x ⟨a.val+e.val,c.val+d.val⟩ := by
  have lo := digit_cases hi c1
  have inner := digit_cases hj c2
  have outer := digit_cases hk c3
  simp only [Quiet]
  omega

theorem overflow {a d : Fin b} {e i k : Nat}
    (hs : x.s < 2*b) (hi : i ≤ 1) (hk : k ≤ 1) (he : e < b)
    (c1 : x.s = e+b*i) (c4 : x.s+k = a.val+b) :
    Jump b x ⟨1+e,a.val+d.val⟩ := by
  have lo := digit_cases hi c1
  simp only [Jump]
  omega

theorem Panel.next (hb : 1 < b) (p : Panel b) :
    ∃ p' : Panel b, add hb (value p.word) = value p'.word ∧
      ((p'.word.length = p.word.length ∧ Quiet b p.ends p'.ends) ∨
       (p'.word.length = p.word.length+1 ∧ Jump b p.ends p'.ends)) := by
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
    refine ⟨v, ?_, Or.inl ⟨?_, no_overflow hp.1 hi hj hh hk c1 c2 c3 lo⟩⟩
    · simp only [Nat.zero_mul, Nat.zero_add, v, word, four_sides]
    · simp [v,word,hlen]
  · let one : Fin b := ⟨1,hb⟩
    let v : Panel b := ⟨one,a,c::m,d,e,Nat.zero_lt_succ 0⟩
    refine ⟨v, ?_, Or.inr ⟨?_, overflow (d := d) hp.2 hi hk e.isLt c1 up⟩⟩
    · change _ = value ([one] ++ ([a,c] ++ (m ++ [d,e])))
      rw [value_append, four_sides]
      have head : value [one] = 1 := by simp [value,fromLow,one]
      have len : ([a,c] ++ (m ++ [d,e])).length = m.length+4 := by simp
      rw [head,len,Nat.pow_add]
    · simp [v,word,hlen]

theorem Panel.walk (hb : 1 < b) (p : Panel b) (n : Nat) :
    ∃ g, Walk b p.ends n g ∧
      (digits hb (iterate hb (value p.word) n)).length = p.word.length+g := by
  induction n generalizing p with
  | zero =>
    refine ⟨0,.stop (.done _) p.valid.2,?_⟩
    rw [iterate,(correct hb p.word p.lead).2, List.length_reverse,Nat.add_zero]
  | succ n ih =>
    obtain ⟨v,hv,step⟩ := p.next hb
    obtain ⟨m,trace,len⟩ := ih v
    rw [iterate,hv,len]
    rcases step with ⟨same,quiet⟩ | ⟨longer,jump⟩
    · exact ⟨m,.prefix quiet trace,by omega⟩
    · refine ⟨m+1,?_,by omega⟩
      rw [show n+1=0+1+n by omega]
      exact .more (.done _) jump trace

theorem standard_form (hb : 1 < b) (n : Nat) :
    fromLow (digits hb n) = n ∧ (0 < n → 0 < lead (digits hb n).reverse) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h,digits,fromLow]
    have small := ih (n/b) (Nat.div_lt_self (by omega) hb)
    rw [digits, dite_eq_right h]
    constructor
    · rw [fromLow, small.1]
      exact Nat.mod_add_div _ _
    intro pos
    rw [List.reverse_cons]
    by_cases zero : n/b = 0
    · have hd : digits hb 0 = [] := by rw [digits, dite_eq_left rfl]
      have lo := Nat.mod_add_div n b
      rw [zero, Nat.mul_zero] at lo
      simp [zero,hd,lead]
      omega
    · exact lead_append _ _ (small.2 (by omega))

theorem panel_of_word (v : Word b) (h : 0 < lead v) (len : 4 ≤ v.length) :
    ∃ p : Panel b, p.word = v := by
  match v with
  | [] => simp at len
  | [_] => simp at len
  | a::c::tail =>
    have ha : 0 < a.val := by simpa [lead] using h
    have ht : 2 ≤ tail.reverse.length := by simp at len ⊢; omega
    have rev : tail = tail.reverse.reverse := by simp
    generalize tail.reverse = u at ht rev
    match u with
    | [] => simp at ht
    | [_] => simp at ht
    | e::d::m =>
      refine ⟨⟨a,c,m.reverse,d,e,ha⟩, ?_⟩
      simp [Panel.word,rev]

/-- Finite-time growth for every ordinary positive integer of at least
four digits. No condition on palindromes, schedules or periodicity. -/
theorem length_growth (hb : 1 < b) (band : Band b r) (n t : Nat)
    (length : 4 ≤ (digits hb n).length) :
    t ≤ (2*r+3)*((digits hb (iterate hb n t)).length - (digits hb n).length) + (4*r+3) := by
  obtain ⟨same,pos⟩ := standard_form hb n
  have hn : 0 < n := by
    by_cases h : n=0
    · simp [h,digits] at length
    · omega
  obtain ⟨p,hp⟩ := panel_of_word _ (pos hn) (by simpa using length)
  have hv : value p.word = n := by rw [hp,value,List.reverse_reverse,same]
  obtain ⟨m,trace,len⟩ := p.walk hb t
  have bound := finite_walk band trace p.valid.1
  rw [hv,hp,List.length_reverse] at len
  rw [len,Nat.add_sub_cancel_left]
  exact bound

theorem zero_digits (hb : 1 < b) (w : Word b) (h : value w = 0) :
    fromLow w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change value ([a] ++ w) = 0 at h
    rw [value_append, show value [a] = a.val by simp [value,fromLow]] at h
    have zero : a.val*b^w.length = 0 := by omega
    have leadzero := (Nat.mul_eq_zero.mp zero).resolve_right (Nat.ne_of_gt
      (Nat.pow_pos (by omega : 0 < b)))
    rw [fromLow, leadzero, ih (by omega), Nat.mul_zero]

theorem increasing (hb : 1 < b) {n : Nat} (hn : 0 < n) : n < add hb n := by
  have := (standard_form hb n).1
  unfold add
  by_cases h : value (digits hb n) = 0
  · have := zero_digits hb _ h
    omega
  · omega

/-- All positive starting integers. The short initial word allowance is
independent of time and vanishes on division by the step count. -/
theorem all_positive (hb : 1 < b) (band : Band b r) (n t : Nat) (pos : 0 < n) :
    t ≤ (2*r+3)*(digits hb (iterate hb n t)).length + (4*r+3) + (b^3-n) := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    by_cases len : 4 ≤ (digits hb n).length
    · have bound := length_growth hb band n (t+1) len
      have := Nat.mul_le_mul_left (2*r+3)
        (Nat.sub_le (digits hb (iterate hb n (t+1))).length (digits hb n).length)
      omega
    · have smalln : n < b^3 := by
        have bound := word_bound hb (digits hb n).reverse
        rw [value,List.length_reverse,List.reverse_reverse,(standard_form hb n).1] at bound
        exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega))
      have growth := increasing hb pos
      have next := ih (add hb n) (by omega)
      rw [iterate]
      omega

theorem band_example (hr : 0 < r) :
    1 < top r - 3*square r ∧ Band (top r - 3*square r) r := by
  have := factor r
  have := Nat.mul_le_mul_right (8*square r) (show 1 ≤ small r from Nat.two_pow_pos _)
  have := square_pos r
  unfold Band
  omega

#print axioms EndpointGrowth.reset
#print axioms EndpointGrowth.finite_walk
#print axioms EndpointGrowth.length_growth
#print axioms EndpointGrowth.band_example
#print axioms EndpointGrowth.all_positive

end EndpointGrowth
