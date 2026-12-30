import ExtensionBlock

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

open DecimalSignal (legal block projection_test Aligned)
variable {U : Grid} {S : Sheet}

theorem outer (top : S.G i 0=first) (law : cell S i 0) (h : 0<S.Q i 0)
    (g : S.D i=10 → (S.G i 1).a=0 ∨ (S.G i 1).c=1) :
    (S.G i 1).a ≤ S.Q i 0 ∧ 0<S.Q (i+1) 0 := by
  obtain ⟨e,_,u,a,b,w,r⟩ := law
  change S.D i=1 ∨ S.D i=10 at e
  change (S.G i 1).good (S.D i) at u
  change Cell (S.D i) (S.G i 0) (S.G i 1) (S.Q i 0) a b at w
  obtain ⟨_,_,_,s,t⟩ := w
  obtain ⟨c,_⟩ := u
  rw [top] at s t
  simp only [first] at s t
  rcases e with v|v
  · rw [v] at s c;omega
  have q := g v
  rw [v] at s c
  omega

theorem Board.make (p : 0<x) (a : 0<n) (h : Board x n U) :
    ∃ S, Cone x (53*n) S ∧ S.D=radix ∧ S.G=U := by
  obtain ⟨F,b⟩ := assemble h
  let T := grid U F
  have z (j) (l : j<W x+53*n) : T.Q 0 j=pair ten x j := by
    change (F 0 j 0).toNat=_
    rw [(b 0 j l).1,endAt,ite_eq_left a,h.initial a j l,Int.toNat_natCast]
  have d (i) (r : i<53*n) (h₀ : 0<T.Q i 0) := outer (S:=T) (h.first_cut i r)
    (stitch_cell b h i r 0 (by omega)) h₀ (h.growth i r)
  have lead (i) (t : i≤53*n) : 0<T.Q i 0 := by
    induction i with
    | zero => rw [z 0 (by omega)];exact Middle.outer_pos ten p
    | succ i ih => exact (d i t (ih (by omega))).2
  exact ⟨T,⟨z,fun i t => ⟨h.first_cut i t,(d i t (lead i (by omega))).1⟩,
    stitch_cell b h⟩,rfl,rfl⟩

theorem Board.read (p : 0<x) (h : Board x n U) (l : i<53*n) :
    factor (O x i)=radix i ∧ ∀ j, j<Side x (53*n) i → U i j=cut (O x i) j := by
  obtain ⟨S,f,r,g⟩ := h.make p (by omega)
  obtain ⟨z,t⟩ := f.data p l
  rw [←r,←g]
  exact ⟨z.symm,t⟩

def Pattern (x n : Nat) := ∀ i, i<53*n → factor (O x i)=radix i

theorem on_block (p : 0<x) (s : Pattern x n) (l : r<n) (j : Nat) :
    legal block (part (actual x).G r j) (part (actual x).G r (j+1))
      (pair ten (O x (53*r)) j) (pair ten (O x (53*(r+1))) j) := by
  refine walk.mpr ⟨fun i => (pair ten (O x (53*r+i)) j : Int),rfl,?_,?_⟩
  · rw [len,show 53*(r+1)=53*r+53 by omega]
  intro i k
  have t : i<53 := by rwa [len] at k
  have c := DecimalStrip.full_cell (DecimalStrip.pos p (53*r+i)) j
  rw [s _ (by omega),scale_at t] at c
  refine ⟨_,_,_,c,rfl,?_⟩
  simp [pair,Nat.add_comm,O,Ordinary.orbit,next]

theorem observed (p : 0<x) (s : Pattern x n) : Board x n (actual x).G := by
  have facts (r) (l : r<n) (j) := projection_test.mp (on_block p s l j)
  constructor
  · intro i t j _
    rw [←s _ t]
    exact DecimalStrip.valid _ _
  · intro i _
    exact DecimalPanel.left_edge (DecimalStrip.pos p i)
  · intro i l g
    change (cut (O x i) 1).a=0 ∨ (cut (O x i) 1).c=1
    have a := DecimalStrip.pos p i
    have w := DecimalStrip.full_cell a 0
    have v := (DecimalStrip.valid (O x i) 1).2
    have t := w.2.2.2.1
    have k := w.2.2.2.2
    have b := w.2.2.1
    have e : 0 < high ten (next 10 (O x i)) 0 :=
      Middle.leading ten (show 0<next 10 (O x i) by unfold next;omega)
    rw [s i l,g,DecimalPanel.left_edge a] at t
    rw [DecimalPanel.left_edge a] at k
    simp only [first,Nat.zero_add] at t k
    omega
  · intro a j _
    exact (facts 0 a j).1.symm
  · intro r t j _
    exact (facts r t j).2.2
  intro r t j _
  exact (facts r (by omega) j).2.1.symm.trans (facts (r+1) t j).1

theorem finite_pattern (p : 0<x) : (∃ U, Board x n U) ↔ Pattern x n := by
  exact ⟨fun ⟨_,h⟩ _ l => (h.read p l).1,fun s => ⟨_,observed p s⟩⟩

def Marked (x n : Nat) (U : Grid) :=
  ∀ i, i<53*n → ∃ j, j≤widthFrom x radix i ∧ ¬Aligned (radix i) (U i j)

theorem finite_marked (p : 0<x) :
    (∃ U, Board x n U ∧ Marked x n U) ↔ Pattern x n ∧ ∀ i, i<53*n → avoids x i := by
  constructor
  · rintro ⟨U,h,f⟩
    refine ⟨(finite_pattern p).mp ⟨_,h⟩,?_⟩
    intro i l
    obtain ⟨S,c,u,v⟩ := h.make p (by omega)
    apply (c.detect p l).mp
    rw [u]
    obtain ⟨j,k,g⟩ := f i l
    exact ⟨j,k,by rw [warning,u,v];exact g⟩
  rintro ⟨s,t⟩
  let U := (actual x).G
  have h := observed p s
  refine ⟨U,h,?_⟩
  intro i l
  obtain ⟨S,c,u,v⟩ := h.make p (by omega)
  obtain ⟨j,k,g⟩ := (c.detect p l).mpr (t i l)
  rw [warning,u,v] at g
  rw [u] at k
  exact ⟨j,k,g⟩

end DecimalExtension
