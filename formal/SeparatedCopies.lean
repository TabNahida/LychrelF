import MiddleDigits

/-! Put separated copies along an orbit. All distances below are measured
between the low ends of blocks. The digit width bound is inclusive, so the
blocks may touch on the last row. -/
namespace Separated
open Coded (Word digits lead fromLow value)
open Ordinary (rev orbit)
open Middle (width low high pair)
variable {b x y s d t i : Nat} (hb : 1 < b)

private def blank (n : Nat) : Word b :=
  List.replicate n ⟨0, Nat.lt_trans Nat.zero_lt_one hb⟩

private theorem zeros (n : Nat) :
    (blank hb n).length = n ∧ fromLow (blank hb n) = 0 ∧ value (blank hb n) = 0 := by
  have z : fromLow (blank hb n) = 0 := by
    induction n with
    | zero => simp [blank,fromLow]
    | succ j ih =>
      rw [show blank hb (j+1) = ⟨0,by omega⟩ :: blank hb j by simp [blank,List.replicate_succ]]
      simp [fromLow,ih]
  exact ⟨by simp [blank],z,by simpa [value,blank] using z⟩

private def join (b x y d : Nat) := x*b^d+y

private theorem join_info (p : 0 < x) (room : width hb y ≤ d) :
    width hb (join b x y d) = width hb x+d ∧
    rev b (join b x y d) = rev b y*b^(width hb x+(d-width hb y))+rev b x ∧
    (∀ i, i < width hb y → low hb (join b x y d) i = low hb y i) ∧
    (∀ i, i < width hb x → high hb (join b x y d) i = high hb x i) := by
  let u := digits hb x
  let v := digits hb y
  let z := blank hb (d-v.length)
  obtain ⟨zl,a,c⟩ := zeros hb (d-v.length)
  have ul : fromLow u = x := (EndpointGrowth.standard_form hb x).1
  have vl : fromLow v = y := (EndpointGrowth.standard_form hb y).1
  have sz : v.length+(d-v.length) = d := Nat.add_sub_of_le room
  have e : fromLow (v ++ (z ++ u)) = join b x y d := by
    rw [Coded.fromLow_append,Coded.fromLow_append,ul,vl]
    change y + b^v.length * (fromLow z + b^z.length*x) = _
    rw [show fromLow z = 0 from a,show z.length = _ from zl,Nat.zero_add,
        ← Nat.mul_assoc,← Nat.pow_add,sz,join]
    grind
  have hh : 0 < lead (v ++ (z ++ u)).reverse := by
    rw [List.reverse_append,List.reverse_append,List.append_assoc]
    exact Coded.lead_append _ _ ((EndpointGrowth.standard_form hb x).2 p)
  have r := (Coded.fromLow_correct hb _ hh).2
  rw [e] at r
  refine ⟨?_,?_,?_,?_⟩
  · unfold width
    rw [r,List.length_append,List.length_append]
    change v.length+(z.length+u.length) = u.length+d
    rw [show z.length = _ from zl]
    omega
  · rw [Ordinary.reversal hb,r,Coded.value_append,Coded.value_append,
        List.length_append,show value z = 0 from c,show z.length = _ from zl,
        Ordinary.reversal hb,Ordinary.reversal hb]
    simp only [u,v,width,Nat.zero_mul,Nat.add_zero,Nat.add_comm]
  · intro j h
    unfold low Middle.atPos
    rw [r,List.getElem?_append_left h]
  · intro j h
    unfold high Middle.atPos
    rw [r,List.reverse_append,List.reverse_append,List.append_assoc,
        List.getElem?_append_left (by simpa [u,width] using h)]

def twin (b x d : Nat) := x*b^d+x
def surround (b x y s d : Nat) := (x*b^(s+d)+y)*b^d+x

/-- A single time slice of a layout. Its outer digits agree with x, and
reversing replaces each constituent by its own ordinary reversal. -/
structure Slice (hb : 1 < b) (x n r extra : Nat) : Prop where
  size : width hb n = width hb x+extra
  flip : rev b n = r
  ends : ∀ i, i < width hb x → low hb n i = low hb x i ∧ high hb n i = high hb x i

theorem twin_slice (p : 0 < x) (room : width hb x ≤ d) :
    Slice hb x (twin b x d) (twin b (rev b x) d) d := by
  obtain ⟨a,c,l,h⟩ := join_info hb p room
  rw [Nat.add_sub_of_le room] at c
  exact ⟨a,c,fun j u => ⟨l j u,h j u⟩⟩

theorem surround_slice (p : 0 < x) (q : 0 < y) (eq : width hb y = width hb x+s)
    (room : width hb x ≤ d) :
    Slice hb x (surround b x y s d) (surround b (rev b x) (rev b y) s d) (s+2*d) := by
  have f : width hb y ≤ s+d := by omega
  obtain ⟨a,c,_,h⟩ := join_info hb p f
  have pos : 0 < join b x y (s+d) := by unfold join; omega
  obtain ⟨a',c',l',h'⟩ := join_info hb pos room
  rw [show width hb x+(s+d-width hb y) = d by omega] at c
  rw [a, show width hb x+(s+d)+(d-width hb x) = (s+d)+d by omega, c, Nat.pow_add _ (s+d) d] at c'
  refine ⟨?_,?_,fun j u => ⟨l' j u,(h' j (by omega)).trans (h j u)⟩⟩
  · rw [a] at a'
    exact a'.trans (by omega)
  · exact c'.trans (by unfold surround; grind)

private theorem positive (p : 0 < x) (j : Nat) : 0 < orbit b x j := by
  induction j with
  | zero => exact p
  | succ j ih => rw [orbit]; omega

private theorem fitting (p : 0 < x) (room : width hb (orbit b x t) ≤ d)
    (u : i ≤ t) : width hb (orbit b x i) ≤ d := by
  induction t with
  | zero => simpa [show i=0 by omega] using room
  | succ j ih =>
    by_cases v : i = j+1
    · rwa [v]
    have r := (Middle.grows hb _ (positive (b := b) p j)).1
    change width hb (Middle.next b (orbit b x j)) ≤ d at room
    rw [r] at room
    exact ih (by omega) (by omega)

theorem twin_orbit (p : 0 < x) (room : width hb (orbit b x t) ≤ d) (u : i ≤ t) :
    orbit b (twin b x d) i = twin b (orbit b x i) d := by
  induction i with
  | zero => rfl
  | succ j ih =>
    have s := twin_slice hb (positive (b := b) p j) (fitting hb p room (by omega : j ≤ t))
    rw [orbit,orbit,ih (by omega),s.flip]
    unfold twin
    grind

theorem twin_preserves (p : 0 < x) (room : width hb (orbit b x t) ≤ d) (u : i ≤ t) :
    width hb (orbit b (twin b x d) i) = width hb (orbit b x i)+d ∧
    (∀ j, j < width hb (orbit b x i) →
      pair hb (orbit b (twin b x d) i) j = pair hb (orbit b x i) j) ∧
    (orbit b (twin b x d) i = rev b (orbit b (twin b x d) i) ↔
        orbit b x i = rev b (orbit b x i)) := by
  rw [twin_orbit hb p room u]
  have h := twin_slice hb (positive (b := b) p i) (fitting hb p room u)
  refine ⟨h.size,?_,?_⟩
  · intro j hj
    rw [pair,pair,(h.ends j hj).1,(h.ends j hj).2]
  · rw [h.flip]
    constructor
    · intro e
      apply Nat.eq_of_mul_eq_mul_right (show 0 < b^d+1 by omega)
      simpa only [twin,Nat.mul_add,Nat.mul_one] using e
    · intro e
      exact congrArg (fun a => twin b a d) e

/-- The inside can have a different orbit. Only the difference between
the two widths must stay constant up to the required time. -/
theorem surround_orbit (p : 0 < x) (q : 0 < y)
    (eq : ∀ j, j ≤ t → width hb (orbit b y j) = width hb (orbit b x j)+s)
    (room : width hb (orbit b x t) ≤ d) (u : i ≤ t) :
    orbit b (surround b x y s d) i = surround b (orbit b x i) (orbit b y i) s d := by
  induction i with
  | zero => rfl
  | succ j ih =>
    have z := surround_slice hb (positive p j) (positive q j) (eq j (by omega))
      (fitting hb p room (by omega : j ≤ t))
    rw [orbit,orbit,orbit,ih (by omega),z.flip]
    unfold surround
    simp only [Nat.add_mul]
    omega

private theorem inject (u v : Nat) (room : width hb u ≤ d)
    (e : surround b u v s d = surround b (rev b u) (rev b v) s d) :
    u = rev b u ∧ v = rev b v := by
  have a := EndpointGrowth.word_bound hb (digits hb u).reverse
  have c := EndpointGrowth.word_bound hb (digits hb u)
  rw [Coded.value,List.reverse_reverse,(EndpointGrowth.standard_form hb u).1,
      List.length_reverse] at a
  rw [← Ordinary.reversal hb] at c
  have r : b^(digits hb u).length ≤ b^d := Nat.pow_le_pow_right (by omega) room
  have k := congrArg (fun n => n % b^d) e
  simp only [surround,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a r),
             Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le c r)] at k
  refine ⟨k,?_⟩
  unfold surround at e
  conv at e => lhs; rw [k]
  have z := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < b) (n := d))
    (Nat.add_right_cancel e)
  exact Nat.add_left_cancel z

theorem surround_preserves (p : 0 < x) (q : 0 < y)
    (eq : ∀ j, j ≤ t → width hb (orbit b y j) = width hb (orbit b x j)+s)
    (room : width hb (orbit b x t) ≤ d) (u : i ≤ t) :
    width hb (orbit b (surround b x y s d) i) = width hb (orbit b x i)+(s+2*d) ∧
    (∀ j, j < width hb (orbit b x i) →
      pair hb (orbit b (surround b x y s d) i) j = pair hb (orbit b x i) j) ∧
    (orbit b (surround b x y s d) i = rev b (orbit b (surround b x y s d) i) ↔
        orbit b x i = rev b (orbit b x i) ∧ orbit b y i = rev b (orbit b y i)) := by
  rw [surround_orbit hb p q eq room u]
  have h := surround_slice hb (positive p i) (positive q i) (eq i u) (fitting hb p room u)
  refine ⟨h.size,?_,?_⟩
  · intro j hj
    rw [pair,pair,(h.ends j hj).1,(h.ends j hj).2]
  · rw [h.flip]
    constructor
    · exact inject hb _ _ (fitting hb p room u)
    · intro e
      conv => lhs; rw [e.1, e.2]

/-- Every sufficiently large length realizes the full palindrome schedule
of the original integer, with the original outside sums. -/
theorem all_widths {L : Nat} (p : 0 < x) (size : width hb x + width hb (orbit b x t) ≤ L) :
    ∃ n, 0 < n ∧ width hb n = L ∧
      (∀ j, j < width hb x → pair hb n j = pair hb x j) ∧
      (∀ j, j ≤ t →
        (orbit b n j = rev b (orbit b n j) ↔ orbit b x j = rev b (orbit b x j))) := by
  have room : width hb (orbit b x t) ≤ L-width hb x := by omega
  have a := twin_preserves hb p room (Nat.zero_le t)
  simp only [orbit] at a
  refine ⟨twin b x (L-width hb x),?_,a.1.trans (by omega),a.2.1,?_⟩
  · unfold twin
    omega
  · exact fun j u => (twin_preserves hb p room u).2.2

private theorem from_pairs (a c u v : Word b)
    (e : a.length = c.length) (f : u.length = v.length) (g : a.length = u.length)
    (h : ∀ i, i < a.length →
        Middle.atPos a i + Middle.atPos c i = Middle.atPos u i + Middle.atPos v i) :
    fromLow a + fromLow c = fromLow u + fromLow v := by
  induction a generalizing c u v with
  | nil =>
    have ec : c = [] := List.eq_nil_of_length_eq_zero e.symm
    have eu : u = [] := List.eq_nil_of_length_eq_zero g.symm
    have ev : v = [] := List.eq_nil_of_length_eq_zero (g.trans f).symm
    rw [ec,eu,ev]
  | cons j a ih =>
    cases c with
    | nil => simp at e
    | cons k c =>
      cases u with
      | nil => simp at g
      | cons l u =>
        cases v with
        | nil => simp at f
        | cons m v =>
          simp only [List.length_cons,Nat.succ.injEq] at e f g
          have s : j.val+k.val = l.val+m.val := h 0 (by simp)
          have r := ih c u v e f g (fun i hi => h (i+1) (by simp [hi]))
          simp only [fromLow]
          grind

/-- Individual digit splits may be changed independently, subject only to
a valid leading digit and the usual parity constraint at an odd center. -/
theorem redivide (w : width hb x = width hb y)
    (h : ∀ j, j < width hb x → pair hb x j = pair hb y j) (k : Nat) :
    orbit b x (k+1) = orbit b y (k+1) := by
  have eq := from_pairs (digits hb x) (digits hb x).reverse
    (digits hb y) (digits hb y).reverse (by simp) (by simp) w h
  rw [(EndpointGrowth.standard_form hb x).1,(EndpointGrowth.standard_form hb y).1] at eq
  induction k with
  | zero =>
    simp only [orbit,Ordinary.reversal hb,Coded.value]
    exact eq
  | succ k ih =>
    rw [orbit,ih,← orbit]

end Separated
