import StripCover
import ColumnTape

/-! The two-step decimal map, with a gain on the first step. -/
namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open Middle (high low upper lower pair)
abbrev T := Middle.next 10
abbrev H := high ten
abbrev L := low ten
abbrev U := upper ten
abbrev C := lower ten
abbrev Q := pair ten
set_option maxHeartbeats 1300000
variable {x y i j k m n r : Nat}

theorem bits (x i : Nat) : C x i ≤ 1 ∧ U x i ≤ 1 :=
  ⟨Middle.bit_bound ten _ _,Middle.bit_bound ten _ _⟩

theorem digits (x i : Nat) : L x i ≤ 9 ∧ H x i ≤ 9 :=
  ⟨Nat.le_of_lt_succ (Middle.small ten _ _),Nat.le_of_lt_succ (Middle.small ten _ _)⟩

theorem cols (v : i<W x) :
    Q x i+C x i=10*C x (i+1)+L (T x) i ∧
    Q x i+U x (i+1)=10*U x i+H (T x) (i+U x 0) :=
  ⟨Middle.low_column ten _ _,Middle.high_column ten _ _ v⟩

theorem gain (v : 0<W x) : W (T x) = W x + U x 0 :=
  (Middle.grows ten x (Middle.positive ten v)).1

theorem same (w : W x=W y) (z : T x=T y) (v : i<W x) : Q x i=Q y i := by
  have e : U x 0=U y 0 := by
    have a := gain (by omega : 0<W x)
    have b := gain (by omega : 0<W y)
    rw [z,w] at a
    omega
  have f (j : Nat) (h : j≤W x) : U x j=U y j ∧ C x j=C y j := by
    induction j with
    | zero => exact ⟨e,rfl⟩
    | succ j ih =>
      have p := ih (by omega)
      have a := cols (by omega : j<W x)
      have b := cols (by omega : j<W y)
      rw [z,e] at a
      have := bits x (j+1)
      have := bits y (j+1)
      omega
  have a := (cols v).1
  rw [z,(f i (by omega)).2,(f (i+1) v).2] at a
  exact Nat.add_right_cancel (a.trans (cols (by omega : i<W y)).1.symm)

/-- The high gate plus the low carry. The mathematical value is
shifted up by one so that even the exceptional value -1 is natural. -/
def mark (x i : Nat) := H (T x) i + 1 - U x i + C x i

theorem first (e : U x 0=1) (v : 0<W x) : mark x 0=1 := by
  have a : H (T x) 0=1 := (Middle.grows ten _ (Middle.positive ten v)).2 e
  unfold mark
  rw [a,e,show C x 0=0 from rfl]

theorem formula (e : U x 0=1) (v : i<W x) :
    mark x (i+1)+10*U x i = Q x i+1+C x (i+1) ∧
    Q (T x) i+2+11*C x (i+1) = mark x i+mark x (i+1)+11*U x i := by
  obtain ⟨a,b⟩ := cols v
  rw [e] at b
  have := bits x i
  have := bits x (i+1)
  change _ ∧ L (T x) i+H (T x) i+2+11*C x (i+1)=_
  unfold mark
  omega

theorem cases_at (e : U x 0=1) (v : i<W x) :
    (1≤mark x (i+1) ∧ mark x (i+1)≤10 ∧ U x i=C x (i+1)) ∨
    (mark x (i+1)=0 ∧ Q x i=9 ∧ U x i=1 ∧ C x (i+1)=0) ∨
    (mark x (i+1)=11 ∧ Q x i=9 ∧ U x i=0 ∧ C x (i+1)=1) := by
  obtain ⟨a,b⟩ := cols v
  have := bits x i
  have := bits x (i+1)
  have := (formula e v).1
  have := (digits (T x) i).1
  have := (digits (T x) (i+U x 0)).2
  have u : Q x i ≤ 18 := Nat.add_le_add (digits x i).1 (digits x i).2
  by_cases h : U x i=C x (i+1)
  · left; omega
  by_cases f : U x i=1
  · right; left; omega
  · right; right; omega

theorem decode (e : U x 0=1) (v : i<W x) :
    (Q (T x) i + 2 = mark x i ∧ mark x (i+1)=11) ∨
    (Q (T x) i = mark x i + 9 ∧ mark x (i+1)=0) ∨
    (Q (T x) i+2 = mark x i+mark x (i+1) ∧ 1≤mark x (i+1) ∧ mark x (i+1)≤10) := by
  have := cases_at e v
  have := (formula e v).2
  omega

def Family (w z x : Nat) := W x=w ∧ U x 0=1 ∧ T (T x)=z

variable {w z : Nat}

theorem invariance (a : Family w z x) (b : Family w z y) (v : i≤w) (hw : 0<w) :
    mark x i=mark y i := by
  obtain ⟨h,g,s⟩ := a
  obtain ⟨h',g',s'⟩ := b
  have f : W (T x)=w+1 := by rw [gain (by omega),g,h]
  have f' : W (T y)=w+1 := by rw [gain (by omega),g',h']
  induction i with
  | zero => rw [first g (by omega),first g' (by omega)]
  | succ i ih =>
    have eq := ih (by omega)
    have p := same (f.trans f'.symm) (s.trans s'.symm) (by omega : i<W (T x))
    have d := decode g (by omega : i<W x)
    have r := decode g' (by omega : i<W y)
    omega

theorem alternatives (a : Family w z x) (b : Family w z y) (v : i<w) :
    C x (i+1)+U y i=C y (i+1)+U x i ∧
    Q x i+9*U y i=Q y i+9*U x i := by
  have k := invariance a b (show i+1≤w from v) (by omega)
  obtain ⟨h,g,s⟩ := a
  obtain ⟨h',g',s'⟩ := b
  have u := cases_at g (by omega : i<W x)
  have u' := cases_at g' (by omega : i<W y)
  have l := (formula g (by omega : i<W x)).1
  have l' := (formula g' (by omega : i<W y)).1
  omega

/-- One integer from 0 through 10 encodes both digits. -/
def key (x i : Nat) := H x i + U x i

theorem key_range (x i : Nat) : key x i<11 := by
  have := digits x i
  have := bits x i
  unfold key; omega

theorem key_unique (a : Family w z x) (b : Family w z y) (v : i<w)
    (e : key x i=key y i) : L x i=L y i ∧ H x i=H y i := by
  have f := (alternatives a b v).2
  change L x i+H x i+9*U y i = L y i+H y i+9*U x i at f
  have := digits x i
  have := digits y i
  unfold key at e
  by_cases c : U x i=U y i <;> omega

theorem flip (v : i<W x) : H x i=L x (W x-1-i) := Middle.reflected _ v

theorem center_unique (a : Family w z x) (b : Family w z y) (v : 2*i+1=w) :
    L x i=L y i := by
  have f := (alternatives a b (by omega : i<w)).2
  change L x i+H x i+9*U y i = L y i+H y i+9*U x i at f
  have h := a.1
  have l := b.1
  rw [flip (by omega : i<W x),flip (by omega : i<W y),
    show W x-1-i=i by omega,show W y-1-i=i by omega] at f
  have := bits x i
  have := bits y i
  omega

theorem determined (a : Family w z x) (b : Family w z y)
    (e : ∀ i, i<w/2 → key x i=key y i) : x=y := by
  have h := a.1
  have l := b.1
  have low_eq : ∀ i, i<w → L x i=L y i := by
    intro i v
    by_cases f : i<w/2
    · exact (key_unique a b v (e i f)).1
    by_cases c : 2*i+1=w
    · exact center_unique a b c
    let j := w-1-i
    have small : j<w/2 := by unfold j; omega
    have d := (key_unique a b (by omega : j<w) (e j small)).2
    rw [flip (by omega : j<W x),flip (by omega : j<W y),
      show W x-1-j=i by unfold j; omega,show W y-1-j=i by unfold j; omega] at d
    exact d
  have fx : ColumnTape.num 10 w (L x)=x := h ▸ ColumnTape.represent ten x
  have fy : ColumnTape.num 10 w (L y)=y := l ▸ ColumnTape.represent ten y
  exact fx.symm.trans ((ColumnTape.equal low_eq).trans fy)

#print axioms alternatives
#print axioms determined

end DecimalKeys
