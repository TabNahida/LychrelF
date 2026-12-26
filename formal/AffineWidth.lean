import AffineRows
import IntersectionWidth

/-!
A path over base 16a with a variable number of ordinary additions.
Here a = 2^j. For j positive, enter a frame at t = 1, double until
2t = a, then exit it. The zero case bypasses the loop. Fixed frames
are evaluated at t = 1. Each path ends at the power-of-two family.
-/
namespace AffineWidth
open Coded Intersection AffineRows

def full : Range := ⟨1,false⟩
def bits (a b c d : Ends) (i : Bit) :=
  if i.1 then (if i.2 then d else c) else (if i.2 then b else a)

def goal (u v h : Nat) : Frame :=
  let hi (n : Nat) := List.replicate n (base-1)
  let lo (n : Nat) := List.replicate n (0:L)
  ⟨⟨[1,0] ++ hi u,lo u ++ [0,0]⟩,fun _ => ⟨hi h,lo h⟩,
   hi v ++ [base-1,base-2,base-1] ++ lo v⟩

variable {a j n k h u v : Nat} (ha : 1 < 16*a)

theorem goal_row : (goal u v h).row ha 1 = target ha u v h := by
  have z : dig ha 1 0 = PowerBases.digit ha false := by
    apply Fin.ext
    simp [dig,PowerBases.digit]
  have f : dig ha 1 (base-1) = PowerBases.digit ha true := by
    apply Fin.ext
    have hlt := Nat.mod_eq_of_lt (show 16*a-1 < 16*a by omega)
    simp only [dig,eval_sub,eval_base,eval_one,PowerBases.digit,ite_true]
    rw [show (↑(16*a : Nat)-(1:Int)).toNat = 16*a-1 by omega,hlt]
  have init : AffineRows.read ha 1 [1,0] = PowerBases.asWord ha [1,0] := by
    simp [AffineRows.read,dig,PowerBases.asWord]
  have mid : AffineRows.read ha 1 [base-1,base-2,base-1] =
      PowerBases.asWord ha [16*a-1,16*a-2,16*a-1] := by
    have two : (2:L).eval a 1 = 2 := by change L.eval ⟨0,0,2⟩ _ _ = _; simp [L.eval]
    simp only [AffineRows.read,dig,PowerBases.asWord,List.map_cons,List.map_nil,eval_sub,eval_base,
               eval_one,two]
    simp only [show (↑(16*a : Nat)-(1:Int)).toNat = 16*a-1 by omega,
        show (↑(16*a : Nat)-(2:Int)).toNat = 16*a-2 by omega]
  have end0 : AffineRows.read ha 1 [0,0] = PowerBases.asWord ha [0,0] := by
    simp [AffineRows.read,dig,PowerBases.asWord]
  unfold target
  simp only [PowerBases.a,← init,← mid,← end0]
  simp only [goal,Frame.row,Ends.toPair,AffineRows.read,List.map_append,List.map_replicate,
    List.map_cons,List.map_nil,z,f,band,Pair.wrap,List.cons_append,List.nil_append,List.append_assoc]

def Route {b : Nat} (goal r : Row b) : Prop :=
  ∃ (path : Links b) (last : Coeff), Chain goal r path last

variable {ha} {dest : Row (16*a)} {x y : Frame}

private theorem prepend {b : Nat} {r s g : Row b} {m : Coeff}
    (move : Edge m r s) (ne : Asym s) (tail : Route g s) : Route g r := by
  obtain ⟨path,last,good⟩ := tail
  exact ⟨(m,s)::path,last,move,ne,good⟩

theorem valid (ha : 1 < 16*a) : Inside full a 1 :=
  ⟨by decide,by change 1*1 ≤ a; omega,by intro h; contradiction⟩

theorem finish (m : Carry) (last : transition full m x (goal u v h)) :
    Route (target ha u v h) (x.row ha 1) := by
  have e := edge ha (valid ha) last
  rw [goal_row] at e
  exact ⟨[],_,e⟩

theorem more (m : Carry) (y : Frame) (ok : transition full m x y)
    (ne : y.ends.mismatch full) (tail : Route dest (y.row ha 1)) :
    Route dest (x.row ha 1) :=
  prepend (edge ha (valid ha) ok) (Ends.different ha ne (valid ha)) tail

theorem loop (eq : a = 2^j) (r y : Frame) (bypass enter step leave : Carry)
    (zero : Edge (bypass.coeff 1 1) (x.row (a:=1) (by decide) 1) (y.row (a:=1) (by decide) 1))
    (first : transition ⟨2,false⟩ enter x (r.sub 0 1))
    (again : transition ⟨4,false⟩ step r (r.sub 2 0))
    (exit : transition ⟨2,true⟩ leave r (y.sub 0 1))
    (inside : r.ends.mismatch ⟨2,false⟩)
    (outside : y.ends.mismatch full) (tail : Route dest (y.row ha 1)) :
    Route dest (x.row ha 1) := by
  have ne := Ends.different ha outside (valid ha)
  have run (i t : Nat) (ht : 1 ≤ t) (sz : a = t * 2^(i+1)) :
      Route dest (r.row ha t) := by
    induction i generalizing t with
    | zero =>
      have e : a = 2*t := by simp at sz; omega
      have h : Inside ⟨2,true⟩ a t := ⟨ht,Nat.le_of_eq e.symm,fun _ => e⟩
      have link := edge ha h exit
      rw [Frame.sub_row,Nat.zero_mul,Nat.zero_add] at link
      exact prepend link ne tail
    | succ i ih =>
      have eq' : a = 2*t * 2^(i+1) := by rw [sz,Nat.pow_succ _ (i+1)]; grind
      have low : 2 ≤ 2^(i+1) := by
        have := Nat.two_pow_pos i
        rw [Nat.pow_succ]
        omega
      have le : 4*t ≤ a := by
        have := Nat.mul_le_mul_left (2*t) low
        omega
      have h : Inside ⟨4,false⟩ a t := ⟨ht,le,by intro h; contradiction⟩
      have link := edge ha h again
      rw [Frame.sub_row,Nat.add_zero] at link
      have ok : Inside ⟨2,false⟩ a (2*t) :=
        ⟨by omega,by change 2*(2*t) ≤ a; omega,by intro h; contradiction⟩
      exact prepend link (Ends.different ha inside ok) (ih _ (by omega) eq')
  cases j with
  | zero =>
    have one : a = 1 := by simpa using eq
    subst a
    exact prepend zero ne tail
  | succ j =>
    have h : Inside ⟨2,false⟩ a 1 :=
      ⟨by decide,by change 2*1 ≤ a; have := Nat.two_pow_pos j; rw [eq,Nat.pow_succ]; omega,
       by intro h; contradiction⟩
    have link := edge ha h first
    rw [Frame.sub_row] at link
    exact prepend link (Ends.different ha inside h) (run j 1 (by decide) (by simpa))

def Uniform (ha : 1 < 16*a) (n k h : Nat) := ∃ p, WidePlan ha p n k h

theorem plan (x y : Frame) (m : Carry) (u v : Nat)
    (start : transition full m x y) (ne : x.ends.mismatch full)
    (det : Detector (y.row ha 1)) (ind : Independent (x.row ha 1) n (n+k) h)
    (left : x.core.length = k) (right : y.core.length = k)
    (tail : Route (target ha u v h) (y.row ha 1)) :
    Uniform ha n k h := by
  obtain ⟨path,last,chain⟩ := tail
  refine ⟨⟨x.row ha 1,y.row ha 1,m.coeff a 1,path,last,u,v,h⟩,
    ⟨edge ha (valid ha) start,Ends.different ha ne (valid ha),det,chain⟩,ind,?_,?_⟩
  · simpa only [Frame.row,read_length] using left
  · simpa only [Frame.row,read_length] using right

theorem Uniform.width {d m lower : Nat} (eq : a = 2^j)
    (ok : Uniform ha n k h) (len : 2*n+k+2*h*m = d) (le : lower ≤ m) :
    AtWidth ha d lower := by
  obtain ⟨p,good⟩ := ok
  exact WidePlan.width (j:=j+3) (by rw [eq,Nat.pow_add _ j 4,Nat.mul_comm]) good len le

#print axioms AffineWidth.loop
#print axioms AffineWidth.Uniform.width
end AffineWidth
