import NineOrbit

/-! An open end condition. After the prescribed number of additions only
the first n digits at each end of the middle must vanish. The rest can
be arbitrary. Unlike route, this does not force the entire output. -/
namespace Nine.Open
open Coded (value mirrorSum)
open PellMiddle
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def border (n : Nat) (w : W) :=
  ∃ v : W, w = List.replicate n 0 ++ (v ++ List.replicate n 0)

def path : Nat → Nat → Nat → W → Prop
  | 0, _, n, w => border n w
  | t+1, x, n, w => ∃ v, frame x w v ∧ path t (x/64) n v

def accepts (n : Nat) (x : Node) (w : W) := ∃ u ∈ x.states, path 9 u n w
noncomputable def total (r n : Nat) (x : Node) := tally (2*n+r) (accepts n x)

variable {t x y q n r : Nat} {w : W}

private theorem snoc (n : Nat) :
    List.replicate n (0 : D) ++ [0] = 0::List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,ih]

theorem more (e : border n w) : border (n+1) (pad 0 0 w) := by
  obtain ⟨v,rfl⟩ := e
  refine ⟨v,?_⟩
  unfold pad
  rw [List.replicate_succ,List.cons_append]
  simp only [List.append_assoc,snoc]

theorem less (e : border (n+1) w) : border n w := by
  obtain ⟨v,rfl⟩ := e
  refine ⟨pad 0 0 v,?_⟩
  rw [List.replicate_succ]
  conv => lhs; lhs; rw [← snoc n]
  simp only [pad,List.append_assoc,List.cons_append,List.nil_append]

theorem shrink (e : path t x (n+1) w) : path t x n w := by
  induction t generalizing x w with
  | zero => exact less e
  | succ t ih =>
    obtain ⟨v,a,m⟩ := e
    exact ⟨v,a,ih m⟩

theorem empty_end (h : route t x w) : path t x 0 w := by
  induction t generalizing x w with
  | zero => exact ⟨w,by simp⟩
  | succ t ih =>
    obtain ⟨v,e,u⟩ := h
    exact ⟨v,e,ih u⟩

theorem lift (i j : D) (qij : q=i.val+j.val) (e : link t x y q = true)
    (u : path t y n w) : path t x (n+1) (pad i j w) := by
  induction t generalizing x y q i j w with
  | zero =>
    simp only [link,beq_iff_eq] at e
    have a : i=0 := Fin.ext (by change i.val=0; omega)
    have b : j=0 := Fin.ext (by change j.val=0; omega)
    rw [a,b]
    exact more u
  | succ t ih =>
    simp only [link,Bool.and_eq_true] at e
    obtain ⟨v,h,c⟩ := u
    exact ⟨_,extend i j qij e.1 h,ih _ _ rfl e.2 c⟩

theorem move {u v : Node} (e : covers u v q=true) (len : 2 ≤ w.length)
    (s : PellRows.face [q] (accepts n v) w) : accepts (n+1) u w := by
  obtain ⟨i,j,r,rfl⟩ := PellCut.unpad w len
  rw [PellRows.pair,PellRows.face] at s
  obtain ⟨eq,y,m,h⟩ := s
  obtain ⟨x,k,a⟩ := List.any_eq_true.mp (List.all_eq_true.mp e y m)
  exact ⟨x,k,lift i j eq.symm a h⟩

theorem base {u : Node} (s : initial 0 u) : entry 0 u ≤ total 0 0 u := by
  apply Nat.le_trans s
  apply PellLengths.mono
  rintro v _ ⟨i,m,f⟩
  exact ⟨i,m,empty_end f⟩

theorem next {u : Node} (n r : Nat) : total r (n+1) u ≤ total (r+2) n u := by
  rw [total,total,show 2*(n+1)+r=2*n+(r+2) by omega]
  apply PellLengths.mono
  rintro v _ ⟨i,m,f⟩
  exact ⟨i,m,shrink f⟩

end Nine.Open
