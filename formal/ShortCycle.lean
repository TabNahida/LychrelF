import ShortTable0
import ShortTable1
import ShortTable2
import ShortTable3
import ShortTable4
import ShortTable5
import ShortTable6
import ShortTable7
import ShortTable8
import ShortTable9
import ShortTable10

namespace DecimalRead.ShortPeriod
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- No rotation through fewer than p letters fixes this p-bit block. -/
def primitive (p w : Nat) : Bool :=
  each (p-1) fun i => w/2^(i+1)+(w%2^(i+1))*2^(p-(i+1)) != w

def digit (p w i : Nat) : Nat := w / 2^(p-1-i%p) % 2
def Matches (x p w n : Nat) : Prop := ∀ i, i<n → G (O x i)=digit p w i

def stamp (p w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*stamp p w n + digit p w n

theorem recorded : Matches x p w n ↔ bits x n=stamp p w n := by
  induction n with
  | zero => simp [Matches,bits,stamp]
  | succ n ih =>
    rw [extra,stamp]
    constructor
    · intro h
      rw [h n (by omega),(ih.mp (fun i hi => h i (by omega)))]
    intro h i hi
    have a : G (O x n)<2 := hiBound _ _
    have b : digit p w n<2 := Nat.mod_lt _ (by decide)
    by_cases eq : i=n
    · subst i; omega
    exact ih.mpr (by omega) i (by omega)

theorem slice (x : Nat) (fit : i+k≤n) :
    bits x n/2^i%2^k = bits (O x (n-(i+k))) k := by
  have a := Pulse.firstBits x (show n-i≤n by omega)
  rw [show n-(n-i)=i by omega] at a
  rw [a,show n-i=n-(i+k)+k by omega,Pulse.cut,Nat.add_comm,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (bounded _ _)]

def forbidden : List (Nat × Nat) := [
  (13,0b1000101000100),
  (15,0b100010100010100),
  (12,0b100010101000),
  (17,0b10001110001000111),
  (12,0b100100100100),
  (11,0b10010100101),
  (33,0b100101010010010101001001010100100),
  (13,0b1001100010011),
  (13,0b1010010010100),
  (35,0b10100100101010010010101001001010100),
  (37,0b1100011000110001100011000110001100011)]

theorem noWord (b : Nat × Nat) (mem : b ∈ forbidden) : banned b.1 b.2 := by
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban0
  · exact ban1
  · exact ban2
  · exact ban3
  · exact ban4
  · exact ban5
  · exact ban6
  · exact ban7
  · exact ban8
  · exact ban9
  · exact ban10

def shortTest (n v : Nat) : Bool :=
  (List.range (n-9)).any fun i => !language.testBit (v / 2^i % 1024)

def longTest (n v : Nat) : Bool :=
  forbidden.any fun b => (List.range (n+1-b.1)).any fun i => v / 2^i % 2^b.1 == b.2

def skip (p n w : Nat) : Bool :=
  !primitive p w || shortTest n (stamp p w n) || longTest n (stamp p w n)

theorem shortSound (hx : 0<x) (bad : shortTest n (bits x n)=true) : False := by
  obtain ⟨i,hi,r⟩ := List.any_eq_true.mp bad
  have f := List.mem_range.mp hi
  have h := contains (at_pos hx (n-(i+10)))
  rw [←slice _ (show i+10≤n by omega)] at h
  change language.testBit (bits x n/2^i%1024)=true at h
  simp [h] at r

theorem longSound (hx : 0<x) (bad : longTest n (bits x n)=true) : False := by
  obtain ⟨b,hb,t⟩ := List.any_eq_true.mp bad
  obtain ⟨i,hi,r⟩ := List.any_eq_true.mp t
  have f := List.mem_range.mp hi
  rw [slice _ (show i+b.1≤n by omega)] at r
  exact noWord _ hb _ (at_pos hx _) (eq_of_beq r)

/-- The bound applies to a prefix of the infinite word. The last
repetition can be incomplete. The second clause supplies a witness. -/
def Maximum (p t : Nat) :=
  (∀ x w n, 0<x → w<2^p → primitive p w=true → Matches x p w n → n≤t) ∧
  ∃ x w, 0<x ∧ w<2^p ∧ primitive p w=true ∧ Matches x p w t

theorem limit (all : each (2^p) (skip p (t+1))=true)
    (hx : 0<x) (hw : w<2^p) (hp : primitive p w=true) (attain : bits x t=stamp p w t) :
    Maximum p t := by
  refine ⟨?_,x,w,hx,hw,hp,recorded.mpr attain⟩
  intro y b n hy hb h hmatch
  by_cases le : n≤t
  · exact le
  have match1 : Matches y p b (t+1) := fun i hi => hmatch i (by omega)
  have r := extract all hb
  simp only [skip,h,Bool.not_true,Bool.false_or,Bool.or_eq_true,←recorded.mp match1] at r
  exact False.elim (r.elim (shortSound hy) (longSound hy))

end DecimalRead.ShortPeriod
