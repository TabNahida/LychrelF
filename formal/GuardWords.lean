import GuardFirst

/-!
The first output compares two independent strings digit by digit.
Most significant first, the input consists of k maximal digits, a
zero separator, X, any number of zeros, reversed complemented Y,
a zero separator, and k zeros.
-/
namespace Guard
open Coded
open Middle (width low high pair atPos)
open Maximum (top flip fill)
variable {b : Nat} (hb : 1 < b)

def zero : Fin b := ⟨0,by omega⟩
def zeros (u : Nat) : Word b := List.replicate u (zero hb)
def left (k : Nat) (X : Word b) := fill hb k ++ (zero hb :: X)
def right (k : Nat) (Y : Word b) := zeros hb k ++ (zero hb :: Y.map flip)
def word (k u : Nat) (X Y : Word b) :=
  left hb k X ++ zeros hb u ++ (right hb k Y).reverse
def input (k u : Nat) (X Y : Word b) := value (word hb k u X Y)
def Below (X Y : Word b) := ∀ i, i < X.length → atPos X i ≤ atPos Y i

variable {k u : Nat} {X Y : Word b}
theorem canonical (hk : 0 < k) (u : Nat) (X Y : Word b) :
    digits hb (input hb k u X Y) = (word hb k u X Y).reverse := by
  apply (correct hb (word hb k u X Y) _).2
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simp [lead,word,left,fill,List.replicate_succ,top]
  omega

theorem size (hk : 0 < k) (u : Nat) (eq : X.length = Y.length) :
    width hb (input hb k u X Y) = 2*(k+1+X.length)+u := by
  rw [width,canonical hb hk]
  simp only [word,left,right,fill,zeros,List.length_reverse,List.length_append,
    List.length_cons,List.length_replicate,List.length_map]
  omega

theorem outer (hk : 0 < k) (u : Nat) (eq : X.length = Y.length)
    {j : Nat} (h : j < k+1+X.length) :
    high hb (input hb k u X Y) j = atPos (left hb k X) j ∧
    low hb (input hb k u X Y) j = atPos (right hb k Y) j := by
  rw [high,low,canonical hb hk,List.reverse_reverse,word,List.reverse_append,
    List.reverse_reverse]
  have l : j < (left hb k X).length := by simp [left,fill]; omega
  have r : j < (right hb k Y).length := by simp [right,zeros]; omega
  unfold atPos
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left l,
    List.getElem?_append_left r]
  exact ⟨rfl,rfl⟩

theorem fixed (hk : 0 < k) (u : Nat) (eq : X.length = Y.length)
    {j : Nat} (h : j < k) :
    high hb (input hb k u X Y) j = b-1 ∧ low hb (input hb k u X Y) j = 0 := by
  obtain ⟨a,c⟩ := outer hb hk u eq (j:=j) (by omega)
  rw [a,c,left,right,fill,zeros,atPos,atPos,
    List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simp;omega)]
  simp [h,top,zero]

theorem head (hk : 0 < k) (u : Nat) (eq : X.length = Y.length) :
    Head hb (input hb k u X Y) k := by
  refine ⟨by rw [size hb hk u eq]; omega,?_,?_⟩
  · intro j h
    unfold pair
    rw [(fixed hb hk u eq h).1,(fixed hb hk u eq h).2,Nat.zero_add]
  · obtain ⟨a,c⟩ := outer hb hk u eq (j:=k) (by omega)
    rw [pair,a,c,left,right,atPos,atPos,
      List.getElem?_append_right (by simp [zeros]),List.getElem?_append_right (by simp [fill])]
    simp [fill,zeros,zero]

theorem payload (hk : 0 < k) (u : Nat) (eq : X.length = Y.length)
    {j : Nat} (h : j < X.length) :
    pair hb (input hb k u X Y) (k+1+j) < b ↔ atPos X j ≤ atPos Y j := by
  obtain ⟨a,c⟩ := outer hb hk u eq (j:=k+1+j) (by omega)
  rw [pair,a,c,left,right,atPos,atPos,
    List.getElem?_append_right (by simp [zeros];omega),
    List.getElem?_append_right (by simp [fill];omega)]
  have hj : j < Y.length := by omega
  simp only [zeros,fill,List.length_replicate,show k+1+j-k = j+1 by omega,
    List.getElem?_cons_succ,List.getElem?_map,atPos,
    List.getElem?_eq_getElem h,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some,Maximum.flip]
  have := Y[j].isLt
  omega

theorem center (hk : 0 < k) (u : Nat) (eq : X.length = Y.length)
    {j : Nat} (lo : k+1+X.length ≤ j) (hi : j < k+1+X.length+u) :
    high hb (input hb k u X Y) j = 0 := by
  rw [high,canonical hb hk,List.reverse_reverse,word,atPos]
  have l : (left hb k X).length = k+1+X.length := by simp [left,fill]; omega
  rw [List.getElem?_append_left (by simp [l,zeros];omega),
    List.getElem?_append_right (by omega),zeros,List.getElem?_replicate]
  simp [zero,show j-(left hb k X).length < u by omega]

theorem compare (hk : 0 < k) (u : Nat) (eq : X.length = Y.length) :
    Clear hb (input hb k u X Y) ↔ Below X Y := by
  have len := size hb hk u eq
  constructor
  · exact fun clear j h => (payload hb hk u eq h).mp (clear _ (by omega))
  intro good
  let n := input hb k u X Y
  let l := k+1+X.length
  change width hb n = 2*l+u at len
  have bound (j : Nat) (h : j < l) : pair hb n j < b := by
    unfold l at h
    by_cases p : j < k
    · have := (head hb hk u eq).edge j p
      unfold n
      omega
    by_cases s : j = k
    · rw [s]
      change pair hb (input hb k u X Y) k < b
      rw [(head hb hk u eq).gap]
      omega
    obtain ⟨i,e⟩ : ∃ i, j = k+1+i := ⟨j-(k+1),by omega⟩
    subst j
    exact (payload hb hk u eq (j:=i) (by omega)).mpr (good i (by omega))
  intro j h
  change j < width hb n at h
  change pair hb n j < b
  by_cases p : j < l
  · exact bound j p
  by_cases mid : j < l+u
  · have z : high hb n j = 0 := center hb hk u eq (by omega) mid
    rw [pair,z,Nat.add_zero]
    exact Middle.small hb _ _
  have a := bound (width hb n-1-j) (by omega)
  rw [pair,mirror hb n (by omega),
    show width hb n-1-(width hb n-1-j) = j by omega] at a
  rwa [pair,mirror hb n h,Nat.add_comm]

#print axioms Guard.compare
end Guard
