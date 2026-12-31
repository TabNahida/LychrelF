import EchoBand

namespace DecimalEcho
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalRead (A B C T O H L W G Same at_pos pos gain)
open Ordinary (rev)

/-- Two identical copies with precisely k zeros between them. -/
structure Double (n x k : Nat) : Prop where
  parts : Guard.Copies ten n x k
  size : W n = 2*W x+k

theorem Double.transfer (h : Double n x k) : Pal n ↔ Pal x := by
  have sz := h.size
  have eq := h.parts.same
  unfold W at sz
  rw [Pal,Pal,Guard.pal_iff ten,Guard.pal_iff ten]
  constructor
  · intro s i hi
    have c := eq i hi
    rw [←c.1,←c.2]
    exact s _ (by omega)
  intro s
  have e (j : Nat) (hj : j < width ten x) : low ten n j = high ten n j := by
    rw [(eq j hj).1,(eq j hj).2,s j hj]
  intro i hi
  by_cases b : i < width ten x
  · exact e i b
  by_cases c : i < width ten x+k
  · have z := h.parts.blank i (by omega) c
    unfold pair at z
    omega
  have v := e (width ten n-1-i) (by omega)
  rw [Guard.mirror ten n (by omega),show width ten n-1-(width ten n-1-i)=i by omega] at v
  rw [Guard.mirror ten n hi]
  exact v.symm

theorem Double.advance (h : Double n x k) (room : 0<k) :
    Double (T n) (T x) (k-G x) := by
  have c := h.parts
  have p := c.pos
  have z : G n=G x := Guard.Budget.equalRise c (Or.inl room)
  have u := h.size
  have p' : 0<n := Middle.positive ten (by change 0<W n; have : 0<W x := Middle.width_pos ten p; omega)
  have b : G x < 2 := hiBound _ _
  have m : Guard.Budget.cost n x k = G x := by
    have f : upper ten n (width ten x+k) = G x := by
      have r : width ten n-(width ten x+k)=width ten x := by unfold W at u; omega
      rw [upper,r]
      exact Guard.Budget.atStart c
    rw [Guard.Budget.cost,f]
    exact Nat.max_self _
  constructor
  · rw [←m]
    exact Guard.Budget.preserved c (by omega)
  rw [gain p',gain p,z,u]
  omega

theorem Double.later (h : Double n x k) (room : t≤k) :
    ∃ j, t+j ≥ k ∧ Double (O n t) (O x t) j := by
  induction t with
  | zero => exact ⟨k,by omega,h⟩
  | succ i ih =>
    obtain ⟨j,hj,v⟩ := ih (by omega)
    have a : G (O x i) < 2 := hiBound _ _
    exact ⟨_,by omega,v.advance (by omega)⟩

theorem Double.tracks (h : Double n x k) (room : t≤k) : Tracks n x t := by
  constructor
  · intro i hi
    obtain ⟨j,hj,u⟩ := h.later (t:=i) (by omega)
    exact Guard.Budget.equalRise u.parts (Or.inl (by omega))
  · intro i hi
    obtain ⟨_,_,u⟩ := h.later (t:=i) (by omega)
    exact u.parts.same

end DecimalEcho
