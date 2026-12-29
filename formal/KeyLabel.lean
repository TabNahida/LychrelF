import KeyUpper

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

variable {f : Nat → Nat}

/-- The uncarried choices are symmetric interior residues from 1 to 8. -/
structure Label (w : Nat) (f : Nat → Nat) : Prop where
  top : f 0=1
  small : ∀ i, i<w → 1≤f i ∧ f i≤8
  reflect : ∀ i, i<w → f (w-1-i)=f i

def Match (w : Nat) (f : Nat → Nat) (x : Nat) : Prop :=
  W x=w ∧ Q x 0=10 ∧ ∀ i, i<w → Q x i=f i ∨ Q x i=f i+9

theorem fixed (v : i<W x) :
    (Q x i≤8 → U x i=0 ∧ C x (i+1)=0) ∧
    (10≤Q x i → U x i=1 ∧ C x (i+1)=1) := by
  have := cols v
  have := bits x i
  have := bits x (i+1)
  have := digits (T x) i
  have := digits (T x) (i+U x 0)
  omega

theorem rise (size : 0<w) (h : Match w f x) : U x 0=1 :=
  ((fixed (by have := h.1; omega : 0<W x)).2 (Nat.le_of_eq h.2.1.symm)).1

theorem normal (d : Label w f) (h : Match w f x) (v : i<w) :
    U x i=C x (i+1) ∧ Q x i=f i+9*U x i := by
  have := d.small i v
  have := fixed (by have := h.1; omega : i<W x)
  rcases h.2.2 i v with a|a <;> omega

theorem marked (d : Label w f) (h : Match w f x) (v : i<w) :
    mark x (i+1)=f i+1 := by
  have a := normal d h v
  have b := (formula (rise (by omega) h) (by have := h.1; omega : i<W x)).1
  omega

theorem image_width (h : Match w f x) (v : 0<w) : W (T x)=w+1 := by
  rw [gain (by have := h.1; omega),rise v h,h.1]

theorem boundary (h : Match w f x) (v : 0<w) :
    L (T x) 0=0 ∧ H (T x) 0=1 ∧ Q (T x) 0=1 := by
  have hx : 0<W x := by have := h.1; omega
  have g := rise v h
  have l := (cols hx).1
  have := (digits (T x) 0).1
  have k : C x 0=0 := rfl
  have r : H (T x) 0=1 := (Middle.grows ten x (Middle.positive ten hx)).2 g
  have := h.2.1
  change _ ∧ _ ∧ L (T x) 0+H (T x) 0=1
  omega

theorem adjacent (d : Label w f) (h : Match w f x) (v : i+1<w) :
    Q (T x) (i+1)=f i+f (i+1) := by
  have := marked d h (by omega : i<w)
  have := marked d h v
  have := normal d h v
  have := (formula (rise (by omega) h) (by have := h.1; omega : i+1<W x)).2
  omega

theorem double (d : Label w f) (h : Match w f x) (g : Match w f y) (v : 0<w) :
    T (T x)=T (T y) := by
  have a := image_width h v
  have b := image_width g v
  apply restore (a.trans b.symm)
  intro i hi
  have c := (boundary h v).2.2
  have l := (boundary g v).2.2
  by_cases end0 : i=w
  · have m := mirror (by omega : 0<W (T x))
    have n := mirror (by omega : 0<W (T y))
    rw [a,Nat.sub_zero,Nat.add_sub_cancel] at m
    rw [b,Nat.sub_zero,Nat.add_sub_cancel] at n
    subst i
    exact (m.trans c).trans (n.trans l).symm
  cases i with
  | zero => exact c.trans l.symm
  | succ i =>
    exact (adjacent d h (by omega : i+1<w)).trans (adjacent d g (by omega)).symm

/-- Extract a base-11 symbol from the part of the index after the first digit. -/
def stream (a : Nat) : Nat → Nat
  | 0 => a%11
  | i+1 => stream (a/11) i

theorem symbol (a i : Nat) : stream a i <11 := by
  induction i generalizing a with
  | zero => rw [stream]; omega
  | succ i ih => rw [stream]; exact ih _

theorem value (h : a<11^m) : num 11 m (stream a)=a := by
  induction m generalizing a with
  | zero => simp only [Nat.pow_zero] at h; simp [num,show a=0 by omega]
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [num,show (fun i => stream a (i+1))=stream (a/11) by rfl,
        ih (by omega),stream]
    omega

def split (s v : Nat) := if v≤s then v else v-1
def digit (s v : Nat) := if v≤s then s-v else s+10-v
def mid (s : Nat) := if s%2=0 then s/2 else (s+9)/2

theorem split_ok (l : 1≤r) (u : r≤8) (v : i<11) :
    split r i≤9 ∧ digit r i≤9 ∧
    ((digit r i+split r i=r ∧ split r i=i) ∨
     (digit r i+split r i=r+9 ∧ split r i+1=i)) := by
  unfold digit split
  split <;> omega

theorem mid_ok (l : 1≤r) (u : r≤8) :
    mid r≤9 ∧ (mid r+mid r=r ∨ mid r+mid r=r+9) := by
  unfold mid
  split <;> omega

#print axioms double

end DecimalKeys
