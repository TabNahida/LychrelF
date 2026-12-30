import ExtensionExact

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

variable {U : Grid}

theorem slope (x : Nat) (t : i≤j) :
    W (O x i)≤W (O x j) ∧ W (O x j)≤W (O x i)+(j-i) := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases r : i=j+1
    · simp [r]
    have a := ih (by omega)
    have b : W (O x j)≤W (O x (j+1)) ∧ W (O x (j+1))≤W (O x j)+1 :=
      Middle.length_step ten _
    omega

def Fresh (U : Grid) (i j : Nat) :=
  (U i j).c=1 ∧ ∀ t, t<i → (U t j).c=0

theorem Fresh.unique (s : Fresh U i j) (p : Fresh U t j) : i=t := by
  by_cases a : t<i
  · have := s.2 t a;have := p.1;omega
  by_cases b : i<t
  · have := p.2 i b;have := s.1;omega
  omega

/-- At every gain, the low stream at the old width fires for the
first time. This works even for the last gain of a finite board. -/
theorem fresh_gain (p : 0<x) (g : Board x n U) (r : i<53*n) (d : radix i=10) :
    Fresh U i (W (O x i)) := by
  obtain ⟨l,k⟩ := g.read p r
  constructor
  · rw [k _ (room r),DecimalPanel.right_edge (DecimalStrip.pos p i),l,d]
    rfl
  intro t h
  have b := slope x (show t≤i by omega)
  have a : t<53*n := by omega
  rw [(g.read p a).2 _ (by unfold Side;omega)]
  by_cases e : W (O x t)<W (O x i)
  · rw [DecimalStrip.past_cut (DecimalStrip.pos p t) e]
  have f := (slope x (show t+1≤i by omega)).1
  rw [step_width p] at f
  have u : W (O x i)=W (O x t) := by omega
  rw [u,DecimalPanel.right_edge (DecimalStrip.pos p t)]
  change gain (factor (O x t))=0
  omega

def count : Nat → Nat
  | 0 => 0
  | t+1 => count t+gain (radix t)

def phase (k : Nat) :=
  [0,2,4,7,9,11,14,16,20,24,26,28,31,34,35,36,41,42,43,47,48][k]?.getD 53

theorem table (a : k<21) : phase k<53 ∧ count (phase k)=k ∧ radix (phase k)=10 := by
  have h : (List.range 21).all (fun j =>
      decide (phase j<53 ∧ count (phase j)=j ∧ radix (phase j)=10))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr a))

theorem rotate (r i : Nat) : radix (53*r+i)=radix i := by
  rw [radix,radix,show (53*r+i)%53=i%53 by omega]

theorem count_period (r i : Nat) : count (53*r+i)=count (53*r)+count i := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    rw [←Nat.add_assoc,count,ih,rotate,show count (i+1)=count i+gain (radix i) from rfl,Nat.add_assoc]

theorem rounds (r : Nat) : count (53*r)=21*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ,count_period,ih,show count 53=21 by decide +kernel,Nat.mul_succ]

theorem Pattern.width (p : 0<x) (g : Pattern x n) (l : i≤53*n) :
    W (O x i)=W x+count i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step_width p,ih (by omega),g _ l,count,Nat.add_assoc]

theorem profile (p : 0<x) (g : Board x n U) (l : r<n) (a : k<21) :
    Fresh U (53*r+phase k) (W x+21*r+k) := by
  obtain ⟨b,c,d⟩ := table a
  have lt : 53*r+phase k<53*n := by omega
  have z := fresh_gain p g lt (by rw [rotate,d])
  have h := (finite_pattern p).mp ⟨U,g⟩
  rw [h.width p (by omega : 53*r+phase k≤53*n),count_period,rounds,c,
    ←Nat.add_assoc] at z
  exact z

end DecimalExtension
