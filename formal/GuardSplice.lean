import GuardPad
import GuardCompare

/-! Place the two strings on opposite sides of the middle cut.
A copy of x on the left and zeroes on the right prepare Padded. -/
namespace Guard.Splice
open Coded
open Middle (width low high pair atPos)
open Ordinary (rev orbit)
variable {b : Nat} (hb : 1 < b) {x k u : Nat} {X Y : Word b}

def front (x k : Nat) := (digits hb x).reverse ++ zeros hb k
def bits (x k u : Nat) (X Y : Word b) :=
  (front hb x k ++ (zero hb :: X)) ++ zeros hb u ++ (right hb (width hb x+k) Y).reverse
def code (x k u : Nat) (X Y : Word b) := value (bits hb x k u X Y)

theorem len (x k : Nat) : (front hb x k).length = width hb x+k := by
  simp [front,width,zeros]

theorem lead_ok (p : 0 < x) (k u : Nat) (X Y : Word b) :
    0 < lead (bits hb x k u X Y) := by
  have s := (EndpointGrowth.standard_form hb x).2 p
  unfold bits front
  generalize (digits hb x).reverse = w at *
  cases w with
  | nil => simp [lead] at s
  | cons d l => simpa [lead] using s

theorem canonical (p : 0 < x) (k u : Nat) (X Y : Word b) :
    digits hb (code hb x k u X Y) = (bits hb x k u X Y).reverse :=
  (correct hb _ (lead_ok hb p k u X Y)).2

theorem length (p : 0 < x) (k u : Nat) (eq : X.length = Y.length) :
    width hb (code hb x k u X Y) = 2*(width hb x+k+1+X.length)+u := by
  rw [width,canonical hb p]
  simp only [bits,right,len,List.length_reverse,List.length_append,List.length_cons,
    List.length_map,zeros,List.length_replicate]
  omega

theorem outside (p : 0 < x) (k u : Nat) (eq : X.length = Y.length)
    {j : Nat} (h : j < width hb x+k+1+X.length) :
    high hb (code hb x k u X Y) j = atPos (front hb x k ++ (zero hb :: X)) j ∧
    low hb (code hb x k u X Y) j = atPos (right hb (width hb x+k) Y) j := by
  rw [high,low,canonical hb p,List.reverse_reverse,bits,List.reverse_append,List.reverse_reverse]
  have l : j < (front hb x k ++ (zero hb :: X)).length := by simp [len]; omega
  have r : j < (right hb (width hb x+k) Y).length := by simp [right,zeros]; omega
  unfold atPos
  rw [List.getElem?_append_left (by simp [len]; omega),List.getElem?_append_left l,
    List.getElem?_append_left r]
  exact ⟨rfl,rfl⟩

theorem border (p : 0 < x) (k u : Nat) (eq : X.length = Y.length)
    {j : Nat} (h : j ≤ width hb x+k) :
    low hb (code hb x k u X Y) j = 0 ∧
    high hb (code hb x k u X Y) j = if j < width hb x then high hb x j else 0 := by
  obtain ⟨a,c⟩ := outside hb p k u eq (j:=j) (by omega)
  rw [a,c,right,atPos,atPos]
  by_cases edge : j = width hb x+k
  · subst j
    rw [List.getElem?_append_right (by simp [zeros]),List.getElem?_append_right (by rw [len]; omega)]
    simp [len,zeros,zero]; omega
  have lt : j < width hb x+k := by omega
  rw [List.getElem?_append_left (by simp [zeros,lt]),List.getElem?_append_left (by rw [len];omega)]
  constructor
  · simp [zeros,zero,lt]
  unfold front
  split
  · rw [List.getElem?_append_left (by simp [width] at *;omega)]; rfl
  · rw [List.getElem?_append_right (by simp [width] at *;omega)]
    simp [zeros,zero,show j-(digits hb x).length < k by unfold width at *;omega]

theorem padded (p : 0 < x) (pal : x = rev b x) (k u : Nat) (eq : X.length = Y.length) :
    Padded hb (code hb x k u X Y) x k := by
  refine ⟨p,pal,by rw [length hb p k u eq]; omega,?_,?_⟩
  · intro j lt
    have a := border hb p k u eq (j:=j) (by omega)
    rw [pair,a.1,a.2,ite_eq_left lt,Nat.zero_add]
  · intro j lo hi
    have a := border hb p k u eq hi
    rw [pair,a.1,a.2,ite_eq_right (by omega),Nat.zero_add]

theorem payload (p : 0 < x) (k u : Nat) (eq : X.length = Y.length)
    {j : Nat} (lt : j < X.length) :
    pair hb (code hb x k u X Y) (width hb x+k+1+j) < b ↔ atPos X j ≤ atPos Y j := by
  obtain ⟨a,c⟩ := outside hb p k u eq (j:=width hb x+k+1+j) (by omega)
  rw [pair,a,c,right,atPos,atPos,
    List.getElem?_append_right (by simp [zeros]; omega),
    List.getElem?_append_right (by rw [len]; omega)]
  have hj : j < Y.length := by omega
  simp only [zeros,len,List.length_replicate,show width hb x+k+1+j-(width hb x+k) = j+1 by omega,
    List.getElem?_cons_succ,List.getElem?_map,atPos,
    List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hj,Option.map_some,
    Option.getD_some,Maximum.flip]
  have := Y[j].isLt
  omega

theorem middle (p : 0 < x) (k u : Nat) (eq : X.length = Y.length)
    {j : Nat} (lo : width hb x+k+1+X.length ≤ j) (hi : j < width hb x+k+1+X.length+u) :
    high hb (code hb x k u X Y) j = 0 := by
  rw [high,canonical hb p,List.reverse_reverse,bits,atPos]
  have l : (front hb x k ++ (zero hb :: X)).length = width hb x+k+1+X.length := by
    simp [len]; omega
  rw [List.getElem?_append_left (by rw [List.length_append,l];simp [zeros];omega),
    List.getElem?_append_right (by omega),zeros,List.getElem?_replicate]
  rw [ite_eq_left (by omega)]; rfl

theorem clear (p : 0 < x) (pal : x = rev b x) (k u : Nat) (eq : X.length = Y.length) :
    Clear hb (code hb x k u X Y) ↔ Below X Y := by
  have sz := length hb p k u eq
  constructor
  · exact fun c j h => (payload hb p k u eq h).mp (c _ (by omega))
  intro good
  let n := code hb x k u X Y
  let l := width hb x+k+1+X.length
  change width hb n = 2*l+u at sz
  have bound (j : Nat) (h : j < l) : pair hb n j < b := by
    unfold l at h
    by_cases edge : j ≤ width hb x+k
    · exact Padded.bound hb (padded hb p pal k u eq) edge
    let i := j-(width hb x+k+1)
    have fit : i < X.length := by unfold i; omega
    rw [show j = width hb x+k+1+i by unfold i;omega]
    exact (payload hb p k u eq fit).mpr (good i fit)
  intro j h
  change j < width hb n at h
  change pair hb n j < b
  by_cases a : j < l
  · exact bound j a
  by_cases mid : j < l+u
  · have z : high hb n j = 0 := middle hb p k u eq (Nat.le_of_not_gt a) mid
    rw [pair,z,Nat.add_zero]
    exact Middle.small hb _ _
  have w := bound (width hb n-1-j) (by omega)
  rw [pair,mirror hb n (by omega),show width hb n-1-(width hb n-1-j) = j by omega] at w
  rwa [pair,mirror hb n h,Nat.add_comm]

/-- Any prefix, followed by a zero separator, the data, central padding,
the other data in reverse complement order, and a final zero block. -/
def layout (a : Word b) (u : Nat) (X Y : Word b) :=
  value ((a ++ (zero hb :: X)) ++ zeros hb u ++ (right hb a.length Y).reverse)

def Valid (a : Word b) (t : Nat) : Prop :=
  0 < lead a ∧ ∀ (u : Nat) (X Y : Word b), X.length = Y.length →
    let n := layout hb a u X Y
    width hb n = 2*(a.length+1+X.length)+u ∧ n ≠ rev b n ∧
    (orbit b n 1 = rev b (orbit b n 1) ↔ Below X Y) ∧
    (∀ i, 2 ≤ i → i ≤ t+1 → orbit b n i ≠ rev b (orbit b n i)) ∧
    (Avoid b n (t+1) ↔ ¬Below X Y)

theorem valid (p : 0 < x) (pal : x = rev b x) (safe : Avoid b x k) :
    Valid hb (front hb x k) k := by
  constructor
  · have s := (EndpointGrowth.standard_form hb x).2 p
    unfold front
    generalize (digits hb x).reverse = w at *
    cases w with
    | nil => simp [lead] at s
    | cons d l => simpa [lead] using s
  intro u X Y eq
  have layout_eq : layout hb (front hb x k) u X Y = code hb x k u X Y := by
    rw [layout,len]; rfl
  dsimp only
  rw [layout_eq,len]
  have h := Padded.history hb (padded hb p pal k u eq) safe
  rw [clear hb p pal k u eq] at h
  refine ⟨length hb p k u eq,?_,h⟩
  intro start
  have z := (pal_iff hb _).mp start 0 (by rw [length hb p k u eq];omega)
  have a := border hb p k u eq (j:=0) (by omega)
  have w : 0 < width hb x := by
    by_cases e : width hb x = 0
    · have := Middle.within hb x
      rw [e,Nat.pow_zero] at this
      omega
    omega
  rw [a.1,a.2,ite_eq_left w] at z
  have := Middle.leading hb p
  omega

theorem valid_large (base : 4 ≤ b) {t : Nat} (hk : 0 < k) (le : t ≤ k) :
    Valid hb (Maximum.fill hb k) t := by
  constructor
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp [Maximum.fill,Maximum.top,lead,List.replicate_succ]; omega
  intro u X Y eq
  have len : (Maximum.fill hb k).length = k := by simp [Maximum.fill]
  dsimp only [layout]
  rw [len]
  exact comparison hb base hk eq le

theorem weaken {a : Word b} {t : Nat} (ok : Valid hb a k) (lt : t ≤ k) :
    Valid hb a t := by
  refine ⟨ok.1,?_⟩
  intro u X Y h
  obtain ⟨size,diff,step,later,avoid⟩ := ok.2 u X Y h
  refine ⟨size,diff,step,fun i e f => later i e (by omega),?_,?_⟩
  · exact fun miss hit => miss 1 (by omega) (by omega) (step.mpr hit)
  · exact fun bad j p q => avoid.mpr bad j p (by omega)

#print axioms Guard.Splice.valid
end Guard.Splice
