import ResetPass

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


open Middle (pair low high next)
open DecimalSignal (At)

theorem root (p : 0<x) : cut x 0=⟨1,0⟩ := by
  have e := (Middle.grows ten x p).2
  unfold cut
  rcases Middle.bit ten (n:=x) (j:=0) with h|h
  · simp [h,Middle.lower,Middle.carry]
  simp [h,e h,Middle.lower,Middle.carry]

/-- The first j pair sums read from the most significant end,
evaluated at ten, before carrying. -/
def raw (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 10*raw x j + pair ten x j

def heads (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 10*heads x j + high ten (next 10 x) j

theorem tally (p : 0<x) (a : j≤W x) :
    raw x j + 1 = factor x * heads x j + (cut x j).a := by
  induction j with
  | zero => simp [raw,heads,root p]
  | succ j ih =>
    specialize ih (by omega)
    obtain ⟨_,_,_,h,_⟩ := DecimalStrip.at_cell (x:=x) (j:=j) a
    rw [raw,heads]
    rcases DecimalStrip.factor_cases x with m|m <;> simp only [m] at ih h ⊢ <;> omega

theorem value (p : 0<x) (a : j≤W x) (s : At x j) :
    raw x j + 1 = factor x * (heads x j + (cut x j).c) := by
  obtain ⟨c,_,l⟩ := s
  rw [tally p a,l,Nat.mul_add]
  rfl

theorem range (p : 0<x) (a : 0<j) :
    10^(j-1) ≤ heads x j ∧ heads x j < 10^j := by
  cases j with
  | zero => omega
  | succ j =>
    have pos : 0<next 10 x := DecimalStrip.pos p 1
    induction j with
    | zero =>
      have h := Middle.leading ten pos
      have k : high ten (next 10 x) 0 < 10 := Middle.small ten _ _
      simp [heads]; omega
    | succ j ih =>
      specialize ih (by omega)
      have h : high ten (next 10 x) (j+1)<10 := Middle.small ten _ _
      simp only [Nat.succ_sub_one] at *
      rw [heads,Nat.pow_succ 10 (j+1),Nat.pow_succ 10 j]
      rw [Nat.pow_succ] at ih
      omega

def Same (j x y : Nat) := ∀ i, i<j → pair ten x i=pair ten y i

theorem Same.first (s : Same (j+1) x y) : Same j x y := fun i h => s i (by omega)

theorem Same.unsigned (s : Same j x y) : raw x j=raw y j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [raw,raw,ih s.first,s j (by omega)]

theorem Same.units (s : Same j x y) : (cut x j).c=(cut y j).c ∧
    ∀ i, i<j → low ten (next 10 x) i=low ten (next 10 y) i := by
  change Middle.lower ten x j=Middle.lower ten y j ∧ _
  induction j with
  | zero => exact ⟨rfl,fun _ h => by omega⟩
  | succ j ih =>
    obtain ⟨l,e⟩ := ih s.first
    have p := Middle.low_column ten x j
    have q := Middle.low_column ten y j
    have a : low ten (next 10 x) j <10 := Middle.small ten _ _
    have b : low ten (next 10 y) j <10 := Middle.small ten _ _
    have := s j (by omega)
    constructor
    · omega
    intro i h
    by_cases k : i=j
    · subst i; omega
    exact e _ (by omega)

theorem decided (p : 0<x) (q : 0<y) (a : j≤W x) (b : j≤W y)
    (l : At x j) (h : At y j) (s : Same j x y) :
    factor x=factor y ∧ heads x j=heads y j := by
  have g : 0<j := by
    apply Classical.byContradiction
    intro u
    have eq : j=0 := by omega
    obtain ⟨c,_,v⟩ := l
    rw [eq,root p] at v
    have hc : 0=c := congrArg Gate.c v
    subst c
    have hc : 1=factor x * 0 := congrArg Gate.a v
    omega
  have z := value p a l
  rw [s.unsigned,value q b h,s.units.1] at z
  obtain ⟨m,n⟩ := range p g
  obtain ⟨r,t⟩ := range q g
  have e : 10^j=10^(j-1)*10 := by rw [← Nat.pow_succ,show (j-1).succ=j by omega]
  rcases DecimalStrip.factor_cases x with u|u <;>
    rcases DecimalStrip.factor_cases y with v|v <;> simp only [u,v] at z ⊢ <;> constructor <;> first | trivial | omega

theorem recover (a : heads x j=heads y j) :
    ∀ i, i<j → high ten (next 10 x) i=high ten (next 10 y) i := by
  induction j with
  | zero => intro i h; omega
  | succ j ih =>
    have r : high ten (next 10 x) j <10 := Middle.small ten _ _
    have t : high ten (next 10 y) j <10 := Middle.small ten _ _
    rw [heads,heads] at a
    intro i h
    by_cases k : i=j
    · subst i; omega
    exact ih (by omega) i (by omega)

theorem determines (p : 0<x) (q : 0<y) (a : j≤W x) (b : j≤W y)
    (l : At x j) (h : At y j) (s : Same j x y) :
    factor x=factor y ∧ cut x j=cut y j ∧ Same j (next 10 x) (next 10 y) := by
  obtain ⟨m,n⟩ := decided p q a b l h s
  obtain ⟨u,v⟩ := s.units
  refine ⟨m,?_,?_⟩
  · obtain ⟨c,_,f⟩ := l
    obtain ⟨d,_,g⟩ := h
    rw [f,g] at u
    change c=d at u
    rw [f,g,m,u]
  intro i r
  unfold pair
  rw [recover n i r,v i r]

end DecimalReset
