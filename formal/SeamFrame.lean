import SeamLane

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open DecimalPanel (Fits first)
variable {q z w : Nat} {r : Frame}

def wire (r : Frame) (j : Nat) : Gate := ⟨lane r.A j,lane r.C j⟩

structure Valid (n q z w : Nat) (r : Frame) : Prop where
  edge : wire r 0=first ∧ (wire r 1).a≤lane q 0
  seam : wire r n=gate z
  gates : ∀ j, j≤n → (wire r j).good (radix z)
  digits : ∀ j, j<n → Cell (radix z) (wire r j) (wire r (j+1)) (lane q j)
    (lane r.H j) (lane r.L j) ∧ lane w j=lane r.H j+lane r.L j

theorem mode (z : Nat) : radix z=1 ∨ radix z=10 := by
  unfold radix
  split <;> simp

theorem Valid.cells (v : Valid n q z w r) (j : Nat) (h : j<n) :
    Fits ⟨radix z,wire r j,wire r (j+1)⟩ (lane q j) (lane w j) :=
  ⟨mode z,v.gates j (by omega),v.gates (j+1) h,_,_,v.digits j h⟩

theorem sound (h : test n q z w r=true) : Valid n q z w r := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  obtain ⟨lq,la,lc,ll,lh,a,c,e,x,y,H,L,out⟩ := h
  have d := mode z
  have A (i : Nat) (k : i≤n) := bound la (by omega : i<n+1)
  have C (i : Nat) (k : i≤n) := bound lc (by omega : i<n+1)
  have good (i : Nat) (k : i≤n) : (wire r i).good (radix z) := ⟨A i k,C i k⟩
  refine ⟨⟨by simp [wire,first,head,a,c],by simpa only [wire,head] using e⟩,
    by simp only [wire,x,y],good,?_⟩
  intro j u
  refine ⟨⟨bound lq u,bound lh u,bound ll u,?_,?_⟩,?_⟩
  · have f := congrArg (fun b => lane b j) H
    rw [weighted (by
      intro i b
      rw [drop _ (by omega)]
      have := bound lq (by omega : i<n)
      have := A i (by omega)
      omega),drop _ u,
      linear (by
        intro i b
        rw [←shift,copies (by omega)]
        have p := A (i+1) (by omega)
        have v := bound lh (by omega : i<n)
        rcases d with l|l <;> rw [l] <;> omega),
      ←shift,copies u,Nat.add_comm (lane r.A (j+1))] at f
    exact f
  · have f := congrArg (fun b => lane b j) L
    rw [←Nat.one_mul (r.C%P n),weighted (by
      intro i b
      rw [drop _ (by omega)]
      have := bound lq (by omega : i<n)
      have := C i (by omega)
      omega),drop _ u,Nat.one_mul,weighted (by
        intro i b
        rw [←shift]
        have := bound ll (by omega : i<n)
        have := C (i+1) (by omega)
        omega),←shift] at f
    exact f
  · rw [out,←Nat.one_mul r.L,weighted (by
      intro i b
      have := bound lh (by omega : i<n)
      have := bound ll (by omega : i<n)
      omega),Nat.one_mul,Nat.one_mul]

end DecimalSeam.Bytes
