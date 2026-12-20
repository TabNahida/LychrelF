import DecimalVisits

/-! Variable-length observations of opposite digit sums. The entries
past the end of the word on each side are zero. In particular, an
overflow on a short input is still carried into the next low column. -/
namespace FourPhase.Prefix
open Orbit

def q (n j : Nat) := x n j + y n j
def seg (f : Nat → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => f j :: seg f (j+1) k

theorem len (f : Nat → Nat) (j k : Nat) : (seg f j k).length = k := by
  induction k generalizing j <;> simp_all [seg]

theorem shorten (f : Nat → Nat) (j k : Nat) : (seg f j (k+1)).take k = seg f j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [seg,List.take_succ_cons,ih,seg.eq_2 f j]

theorem extend (f : Nat → Nat) (j k : Nat) :
    seg f j (k+1) = seg f j k ++ [f (j+k)] := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [seg,ih,seg.eq_2 f j, List.cons_append,Nat.add_right_comm j 1,Nat.add_assoc]

theorem padded (w : Decimal) (j : Nat) (hj : w.length ≤ j) : atPos w j = 0 := by
  simp [atPos,List.getElem?_eq_none hj]

theorem high_all (n j : Nat) :
    q n j + h n (j+1) = 10*h n j + y (next n) (j+δ n) := by
  by_cases a : j < size n
  · exact high j a
  have b := size_step n
  have d : size (next n) = size n + δ n := by unfold δ; omega
  unfold h
  rw [show size n-j=0 by omega,show size n-(j+1)=0 by omega]
  unfold q x y
  have le : (dec n).length ≤ j := Nat.le_of_not_lt a
  have le' : (dec (next n)).length ≤ j + δ n := by unfold size at *; omega
  rw [padded _ _ le,padded _ _ (by rw [List.length_reverse]; exact le),
      padded _ _ (by rw [List.length_reverse]; exact le')]
  rfl

structure Row where
  top : Nat
  low : List Nat
  high : List Nat

def sweep : List Nat → Nat → Nat → Row
  | [], _, e => ⟨e,[],[]⟩
  | a::as, c, e =>
    let r := sweep as ((a+c)/10) e
    ⟨(a+r.top)/10, (a+c)%10 :: r.low, (a+r.top)%10 :: r.high⟩

theorem exact_sweep (n j k : Nat) :
    sweep (seg (q n) j k) (carry (dec n) j) (h n (j+k)) =
      ⟨h n j, seg (x (next n)) j k, seg (y (next n)) (j+δ n) k⟩ := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have a : q n j + carry (dec n) j = 10*carry (dec n) (j+1)+x (next n) j := column n j
    have b := high_all n j
    have d : x (next n) j < 10 := small _ _
    have e : y (next n) (j+δ n) < 10 := small _ _
    rw [seg,sweep,show (q n j + carry (dec n) j)/10 = carry (dec n) (j+1) by omega,
        show j+k.succ=j+1+k by omega,ih,seg,seg]
    dsimp only
    rw [show (q n j + h n (j+1))/10 = h n j by omega,
        show (q n j + h n (j+1))%10 = y (next n) (j+δ n) by omega,
        show (q n j + carry (dec n) j)%10 = x (next n) j by omega,
        show j+1+δ n=j+δ n+1 by omega]

def shift (r : Row) (k : Nat) :=
  if r.top = 0 then r.high else (1::r.high).take k

theorem exact_shift {n : Nat} (pos : 0 < n) (k : Nat) :
    shift (sweep (seg (q n) 0 k) 0 (h n k)) k = seg (y (next n)) 0 k := by
  have d := size_step n
  have b := terminal n (δ:=δ n) (by unfold δ; omega)
    (show size (next n) = size n + δ n by unfold δ; omega)
    (leading (by unfold next; omega))
  have eq := exact_sweep n 0 k
  rw [Nat.zero_add,Nat.zero_add,show carry (dec n) 0 = 0 by rfl] at eq
  have e : h n 0 = δ n := b.1
  rw [eq,shift]
  dsimp only
  rw [e]
  split
  · rename_i a; rw [a]
  · have a : δ n = 1 := by unfold δ at *; omega
    have u : y (next n) 0 = 1 := b.2 a
    rw [a]
    cases k with
    | zero => rfl
    | succ k => rw [List.take_succ_cons,shorten,seg.eq_2 _ 0,u]

theorem zip (n j k : Nat) :
    List.zipWith (·+·) (seg (x n) j k) (seg (y n) j k) = seg (q n) j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [seg,seg,List.zipWith_cons_cons,ih,seg.eq_2 _ j]; rfl

def image (word : List Nat) (e : Nat) : List Nat × Nat :=
  let r := sweep word 0 e
  let s := shift r word.length
  (List.zipWith (·+·) r.low s, if r.low == s then 1 else 0)

theorem actual {n : Nat} (pos : 0 < n) (k : Nat) :
    (image (seg (q n) 0 k) (h n k)).1 = seg (q (next n)) 0 k ∧
    hit (next n) ≤ (image (seg (q n) 0 k) (h n k)).2 := by
  have eq := exact_sweep n 0 k
  rw [Nat.zero_add,show carry (dec n) 0 = 0 by rfl] at eq
  unfold image
  dsimp only
  rw [len,exact_shift pos,eq]
  dsimp only
  refine ⟨zip _ _ _,?_⟩
  unfold hit
  split
  · rename_i he
    have same : dec (next n) = (dec (next n)).reverse :=
      (Ordinary.palindrome (by decide) _).mp he
    have xy : x (next n) = y (next n) := by unfold x y; rw [←same]
    simp [xy]
  · exact Nat.zero_le _

#print axioms FourPhase.Prefix.high_all
#print axioms FourPhase.Prefix.exact_sweep
#print axioms FourPhase.Prefix.actual
end FourPhase.Prefix
