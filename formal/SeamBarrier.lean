import SeamMoves
import SeamSamples

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

/-- A decision diagram on successive pair sums. Bytes 0 and 1 are
terminal states. The first byte selects the root. No well-formedness or
ordering assumption on a table is needed, as the depth is explicit. -/
def root (a : Nat) := a%256
def branch (a v q : Nat) := if v<2 then v else
  (a >>> (8+152*(v-2)+8*q))%256

def accepts (a : Nat) (x : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0,v,_ => v=1
  | n+1,v,j => accepts a x n (branch a v (x j)) (j+1)

theorem constancy (a : Nat) (x : Nat → Nat) (n j : Nat) (l : v<2) : accepts a x n v j ↔ v=1 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [accepts,branch,l,ite_true,ih]

/-- Check a single implication, holding the input and output diagrams
fixed. Stop as soon as its premise is false or its conclusion is true. -/
def verify (a b : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,u,v => u == 0 || v == 1
  | n+1,z,u,v =>
    u == 0 || v == 1 || (short z).all fun e =>
      verify a b n e.inner (branch a u e.src) (branch b v e.dst)

variable {a b z : Nat}

open DecimalExtension (Sheet cell actual real_cell)
variable {S : Sheet}

theorem sound (c : ∀ i, j≤i → i<j+n → cell S t i) (h : letter S t j z)
    (e : verify a b n z u v=true)
    (s : accepts a (S.Q t) n u j) : accepts b (S.Q (t+1)) n v j := by
  induction n generalizing j z u v with
  | zero =>
    simp only [accepts] at s ⊢
    simpa [verify,s] using e
  | succ n ih =>
    simp only [verify,Bool.or_eq_true,beq_iff_eq] at e
    rcases e with (rfl|rfl)|w
    · have m := (constancy _ _ _ _ (by decide : 0<2)).mp s
      contradiction
    · exact (constancy _ _ _ _ (by decide : 1<2)).mpr rfl
    obtain ⟨q,l,src,dst,h'⟩ := cell_arc (c j (by omega) (by omega)) h
    rw [folded] at w
    have g := List.all_eq_true.mp w q l
    rw [src,dst] at g
    rw [accepts] at s ⊢
    exact ih (fun i a b => c i (by omega) (by omega)) h' g s

def carries (n z a b : Nat) := verify a b n z (root a) (root b)

/-- Starting at time i and depth j, require only k adjacent columns
for n rows. No reflection condition or left or right endpoint is
imposed on the sums. -/
def band (S : Sheet) (i j p k n : Nat) :=
  ∀ t, t<n → letter S (i+t) j (code (p+t)) ∧
    ∀ r, j≤r → r<j+k → cell S (i+t) r

def test (p k : Nat) (f : Nat → Nat) (t : Nat) :=
  carries k (code (p+t)) (f t) (f (t+1))

theorem exclusion {f : Nat → Nat} (start : root (f 0)=1) (stop : root (f n)=0)
    (steps : ∀ t, t<n → test p k f t=true) (S : Sheet) (i j : Nat) :
    ¬band S i j p k n := by
  intro h
  have all (t : Nat) (r : t≤n) : accepts (f t) (S.Q (i+t)) k (root (f t)) j := by
    induction t with
    | zero =>
      rw [start]
      exact (constancy _ _ _ _ (by decide : 1<2)).mpr rfl
    | succ t ih =>
      obtain ⟨l,c⟩ := h t r
      exact sound c l (steps t r) (ih (by omega))
  have a := all n (Nat.le_refl _)
  rw [stop] at a
  have := (constancy _ _ _ _ (by decide : 0<2)).mp a
  contradiction

def barrier := test 47 12

theorem from_real (p : 0<x) (s : copies x j t n) (k : Nat) :
    band (actual x) 0 j t k n := by
  intro a h
  rw [Nat.zero_add]
  exact ⟨s _ h,fun i _ _ => real_cell p _ i⟩

theorem blocked {f : Nat → Nat} (start : root (f 0)=1) (stop : root (f 84)=0)
    (steps : ∀ t, t<84 → barrier f t=true) (p : 0<x) : ¬copies x j 47 84 :=
  fun h => exclusion start stop steps _ _ _ (from_real p h 12)

section
variable (predicate : Nat → Bool)

def span (i n : Nat) := (List.range' i n).all predicate

def segment (a b : Nat) := ∀ t, a≤t → t<b → predicate t=true

variable {predicate}

theorem checked {a b : Nat} (h : span predicate a (b-a)=true) : segment predicate a b := by
  intro t l r
  exact List.all_eq_true.mp h _ (List.mem_range'_1.mpr (by omega))

theorem unite {a b c : Nat} (h : segment predicate a b) (q : segment predicate b c) : segment predicate a c := by
  intro t l r
  by_cases m : t<b
  · exact h t l m
  exact q t (by omega) r

end
end DecimalSeam
