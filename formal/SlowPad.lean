import SlowEdge

/-! Split the actual digit list. Once the two exterior equations hold,
one ordinary step supplies every padded step by cancellation. -/
namespace Slow
open Middle Coded RunShell
set_option maxHeartbeats 2600000
variable {b d e x y g : Nat} {hb : 1<b} {u v : Slice}

def expand (b d : Nat) (u : Slice) (k : Nat) :=
  (ends b d).wrap b ((tile b d).copies b u k)

structure View (b d x : Nat) (u : Slice) : Prop where
  small : d<b
  sound : u.sound b
  eq : (expand b d u 0).val=x

theorem View.info (hb : 1<b) (z : View b d x u) (k : Nat) :
    let n := (expand b d u k).val
    0<n ∧ width hb n=u.len+4+2*k ∧ digits hb n ≠ (digits hb n).reverse ∧
      Ordinary.rev b n=(expand b d u k).back := by
  have a := shape hb z.small
  have h := outside hb a.1 a.2.1 (copies_ok hb (smallTile hb d) z.sound k)
  have w : (tile b d).w=1 := by unfold tile;split <;> rfl
  dsimp only
  refine ⟨h.1,?_,h.2.2.1,(Ordinary.reversal hb _).trans h.2.2.2⟩
  unfold Middle.width expand
  rw [h.2.1]
  simp only [PairBlock.wrap,copies_len,w,ends]
  omega

theorem View.basic (hb : 1<b) (z : View b d x u) :
    width hb x=u.len+4 ∧ Ordinary.rev b x=((ends b d).wrap b u).back := by
  have a := z.info hb 0
  dsimp only at a
  rw [z.eq] at a
  exact ⟨a.2.1,a.2.2.2⟩

private theorem border {w : Word b} (h : 4≤w.length) :
    ∃ (a c f g : Fin b) (m : Word b), w=[a,c]++m++[f,g] := by
  cases w with
  | nil => simp at h
  | cons a w =>
    cases w with
    | nil => simp at h
    | cons c w =>
      have t : w.length≥2 := by simp at h;omega
      generalize e : w.reverse=u
      have l : 2≤u.length := by rw [←e,List.length_reverse]; exact t
      have eq : w=u.reverse := by rw [←e,List.reverse_reverse]
      match u with
      | [] => simp at l
      | [_] => simp at l
      | g::f::m =>
        exact ⟨a,c,f,g,m.reverse,by simp [eq]⟩

theorem present (a : At hb x d) (w : 4≤width hb x) : ∃ u, View b d x u := by
  obtain ⟨i,j,k,l,m,h⟩ := border (w:=(digits hb x).reverse)
    (by rw [List.length_reverse];exact w)
  have f := congrArg List.reverse h
  rw [List.reverse_reverse] at f
  have g : (digits hb x) = [l,k]++m.reverse++[j,i] := by simpa using f
  have hi : high hb x 0=i.val ∧ high hb x 1=j.val := by simp [high,h,atPos]
  have lo : low hb x 0=l.val ∧ low hb x 1=k.val := by simp [low,g,atPos]
  have vi : i.val=head d := hi.1.symm.trans a.1
  have vj := hi.2.symm.trans a.2.2.1
  have vk := lo.2.symm.trans a.2.2.2
  have vl := lo.1.symm.trans a.2.1
  have first : value [i,j]=b*head d+d := by simp [value,fromLow,vi,vj,Nat.add_comm]
  have last : value [k,l]=b*(d-1)+d := by simp [value,fromLow,vk,vl,Nat.add_comm]
  have n : value (digits hb x).reverse=x := by
    rw [value,List.reverse_reverse];exact (EndpointGrowth.standard_form hb x).1
  rw [h,value_append,value_append,first,last] at n
  exact ⟨⟨m.length,value m,value m.reverse⟩,by rw [←vl];exact l.isLt,⟨m,rfl,rfl,rfl⟩,n⟩

theorem removeLayer (hb : 1<b) {p q : PairBlock} {i : RunShell.Cut}
    (link : Link b g zero i p q)
    (size : b^u.len*g=b^v.len)
    (hit : (p.wrap b u).val+(p.wrap b u).back=(q.wrap b v).val) : Fits b g i u v := by
  obtain ⟨w,top,low⟩ := link
  simp only [zero,Nat.mul_zero,Nat.add_zero] at top low
  simp only [PairBlock.wrap,← w,← size] at hit
  refine ⟨size,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0<b) (n:=p.w))
  grind

theorem lift {bit : Nat} (hb : 1<b) (a : View b d x u) (c : View b e y v)
    (step : next b x=y) (len : b^(width hb x)*g=b^(width hb y))
    (link : Link b g zero (out b bit) (ends b d) (ends b e))
    (inner : Link b g (out b bit) (out b bit)
      (tile b d) (tile b e)) (k : Nat) :
    next b (expand b d u k).val=(expand b e v k).val := by
  obtain ⟨m,p⟩ := a.basic hb
  rw [m,(c.basic hb).1,Nat.pow_add,Nat.pow_add,Nat.mul_right_comm] at len
  have z := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0<b)) len
  have h : ((ends b d).wrap b u).val+((ends b d).wrap b u).back=((ends b e).wrap b v).val := by
    rw [← p]
    exact (congrArg (·+Ordinary.rev b x) a.eq).trans (step.trans c.eq.symm)
  have r := (layer link (run inner (removeLayer hb link z h) k)).2
  simp only [zero,Nat.zero_mul,Nat.add_zero] at r
  rw [next,(a.info hb k).2.2.2]
  exact r

#print axioms lift
end Slow
