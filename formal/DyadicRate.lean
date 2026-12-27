import DyadicHalf

/-!
A single finite-time bound on the entire dyadic interval. Length
increases are counted even when they follow a palindrome.
-/
namespace DyadicGap
open EndpointGrowth Coded
set_option maxHeartbeats 1500000
variable {b p d t r g a : Nat} {x y z : Ends} {f : Ends → Nat}

structure Plan (b p r a : Nat) (f : Ends → Nat) : Prop where
  pow : p=2^r
  high : b<16*p
  cap : ∀ x, f x≤6
  few : ∀ x, x.s<4 → f x≤4
  one : ∀ x, x.s=1 → f x≤2
  rich : ∀ {z y}, 16*p≤z.s → Rise b z y → 2≤f y
  cost : ∀ {x y z t}, Run b x z t → Rise b z y → 0<x.s → x.q<b+x.s →
    2*(t+1)+f x ≤ a+f y

theorem full (u : Zone b p d) (eq : p=2^r) :
    Plan b p r (2*r+6) (fun x => 2*credit b p d x) := by
  refine ⟨eq,u.large.2.2,?_,?_,?_,?_,?_⟩
  · intro x; unfold credit; split <;> grind
  · intro x hx; unfold credit; split <;> grind
  · intro x hx; unfold credit; split <;> grind
  · intro z y lo j
    have := u.threshold lo j.1
    omega
  · intro x y z t h j pos reset
    have := u.saving eq h j pos reset
    omega

theorem half (u : HalfZone b p) (eq : p=2^r) :
    Plan b p r (2*r+7) middleCredit := by
  have := u.sum
  have := u.size
  refine ⟨eq,by omega,?_,?_,?_,?_,fun h j => u.saving eq h j⟩
  · intro x; unfold middleCredit; split <;> grind
  · intro x _; unfold middleCredit; split <;> grind
  · intro x hx; simp [middleCredit,hx]
  · intro z y lo j
    have := j.1
    unfold Jump at this
    simp [middleCredit,show 4≤y.s by omega]

theorem last (u : LastZone b p) (eq : p=2^r) :
    Plan b p r (2*r+7) (lastCredit b) := by
  have := u.sum
  refine ⟨eq,by omega,?_,?_,?_,?_,fun h j => u.saving eq h j⟩
  · intro x; unfold lastCredit; split <;> grind
  · intro x hx; unfold lastCredit; split <;> grind
  · intro x hx; unfold lastCredit; split <;> grind
  · intro z y lo j
    have := (u.threshold lo j).1
    omega

def ordinaryCredit (x : Ends) : Nat := if 2≤x.s then 2 else 0

theorem ordinary (eq : p=2^r) (hi : b<16*p) :
    Plan b p r (2*r+8) ordinaryCredit := by
  have rich : ∀ {z y}, 16*p≤z.s → Rise b z y → 2≤ordinaryCredit y := by
    intro z y h j
    have := j.1
    unfold Jump at this
    simp [ordinaryCredit,show 2≤y.s by omega]
  refine ⟨eq,hi,?_,?_,?_,rich,?_⟩
  · intro x; unfold ordinaryCredit; split <;> omega
  · intro x _; unfold ordinaryCredit; split <;> omega
  · intro x _; unfold ordinaryCredit; split <;> omega
  · intro x y z t h j start _
    have := j.1
    unfold Jump at this
    have lim := h.gap.time (k:=0) (m:=r+5) (by rw [Nat.pow_add,←eq];omega) (by simpa)
    by_cases two : 2≤x.s
    · have lim2 := h.gap.time (k:=1) (m:=r+5) (by rw [Nat.pow_add,←eq];omega) two
      by_cases high : t=r+3
      · have large := h.lower two
        rw [high,Nat.pow_add,←eq] at large
        have := rich (by omega) j
        simp [ordinaryCredit,two] at *
        omega
      · rw [show ordinaryCredit x=2 by simp [ordinaryCredit,two]]
        omega
    · rw [show ordinaryCredit x=0 by simp [ordinaryCredit,two]]
      by_cases high : t=r+4
      · have large := h.lower start
        rw [high,Nat.pow_add,←eq] at large
        have := rich (by omega) j
        omega
      · omega

/-- Twice the allowed mean number of additions per new digit. -/
def rate (p d r : Nat) : Nat :=
  if 4*p<d ∨ d=1 ∨ d=3 then 2*r+8
  else if d=2 ∨ d=2*p+3 then 2*r+7
  else 2*r+6

theorem choose (eq : p=2^r) (size : 8≤p) (hi : b<16*p) (total : b+d=16*p) :
    ∃ f, Plan b p r (rate p d r) f := by
  unfold rate
  split
  · exact ⟨_,ordinary eq hi⟩
  · split
    · rename_i good
      rcases good with two|other
      · exact ⟨_, last ⟨size,by omega⟩ eq⟩
      · exact ⟨_, half ⟨size,by omega⟩ eq⟩
    · exact ⟨_, full (d:=d) ⟨size,total,by omega,by omega,by omega,r,eq⟩ eq⟩

theorem Plan.endBound (u : Plan b p r a f) (h : Run b x z t)
    (endval : z.s<2*b) (pos : 0<x.s) : 2*t+f x ≤ 2*r+10 := by
  have := u.high
  have lim := h.gap.time (k:=0) (m:=r+5) (by rw [Nat.pow_add,←u.pow];omega) (by simpa)
  rcases (show t=r+4 ∨ t=r+3 ∨ t≤r+2 by omega) with ht|ht|ht
  · have := h.small (k:=2) (by rw [ht,Nat.pow_add,←u.pow];omega)
    have := u.one x (by omega)
    omega
  · have := u.few x (h.small (k:=4) (by rw [ht,Nat.pow_add,←u.pow];omega))
    omega
  · have := u.cap x
    omega

theorem Plan.aligned (u : Plan b p r a f) (h : Trace b x t g) (pos : 0<x.s)
    (reset : x.q<b+x.s) : 2*t+f x ≤ a*g+(2*r+10) := by
  induction h with
  | stop gap final => simpa using u.endBound gap final pos
  | @more x z y t m g gap j _ ih =>
    have bound := u.cost gap j pos reset
    have := ih j.1.1 j.1.2.2.1
    rw [Nat.mul_succ]
    omega

theorem Plan.finite (u : Plan b p r a f) (h : Trace b x t g) (pos : 0<x.s)
    (minRate : 2*r+6≤a) : 2*t ≤ a*g+(2*r+12) := by
  cases h with
  | stop gap final =>
    have := u.endBound gap final pos
    omega
  | @more _ z y t m g gap j rest =>
    have := u.aligned rest j.1.1 j.1.2.2.1
    have high := u.high
    have lim := gap.gap.time (k:=0) (m:=r+5)
      (by rw [Nat.pow_add,←u.pow]; have := j.1.2.2.2.1;omega) (by simpa)
    rw [Nat.mul_succ]
    by_cases highGap : t=r+4
    · have lo := gap.lower pos
      rw [highGap,Nat.pow_add,←u.pow] at lo
      have := u.rich (by omega) j
      omega
    · omega

def price (b r : Nat) := rate (2^r) (16*2^r-b) r

theorem trace_bound (hr : 3≤r) (_lo : 8*2^r≤b) (hi : b<16*2^r)
    (h : Trace b x t g) (pos : 0<x.s) : 2*t ≤ price b r*g+(2*r+12) := by
  have size : 8≤2^r := Nat.pow_le_pow_right (by decide : 0<2) hr
  obtain ⟨f,plan⟩ := choose rfl size hi (d:=16*2^r-b) (by omega)
  apply plan.finite h pos
  unfold rate
  split <;> grind

theorem length_growth (hb : 1<b) (hr : 3≤r) (lo : 8*2^r≤b) (hi : b<16*2^r)
    (n t : Nat) (length : 4 ≤ (digits hb n).length) :
    2*t ≤ price b r*((digits hb (iterate hb n t)).length - (digits hb n).length)
              + (2*r+12) := by
  obtain ⟨same,pos⟩ := standard_form hb n
  have hn : 0 < n := by
    by_cases h : n=0
    · simp [h,digits] at length
    · omega
  obtain ⟨p,hp⟩ := panel_of_word _ (pos hn) (by simpa using length)
  have hv : value p.word = n := by rw [hp,value,List.reverse_reverse,same]
  obtain ⟨m,trace,len⟩ := traceOf hb p t
  have bound := trace_bound hr lo hi trace p.valid.1
  rw [hv,hp,List.length_reverse] at len
  rw [len,Nat.add_sub_cancel_left]
  exact bound

theorem all_positive (hb : 1<b) (hr : 3≤r) (lo : 8*2^r≤b) (hi : b<16*2^r)
    (n t : Nat) (pos : 0<n) :
    2*t ≤ price b r*(digits hb (iterate hb n t)).length + (2*r+12) + 2*(b^3-n) := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    by_cases len : 4 ≤ (digits hb n).length
    · have bound := length_growth hb hr lo hi n (t+1) len
      have := Nat.mul_le_mul_left (price b r)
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

#print axioms length_growth
#print axioms all_positive
end DyadicGap
