import PellCollar

/-! After three steps the odd-width construction consists of three
equally spaced copies of 7436. -/
namespace PellCollar
open PellMiddle
open Coded (mirrorSum value lead)
open PellFront (T)
open Separated (surround)
open Ordinary (orbit rev)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {w : W} {g r i : Nat}

private theorem centered (g : Nat) :
    ∃ v : W, v.length=2*g+3 ∧ value v=676*10^g ∧ v.reverse=v := by
  induction g with
  | zero => exact ⟨[6,7,6],rfl,rfl,rfl⟩
  | succ g ih =>
    obtain ⟨w,n,e,s⟩ := ih
    refine ⟨pad 0 0 w,by rw [length]; omega,?_,?_⟩
    · rw [val,e,Nat.pow_succ]
      simp [Nat.mul_assoc]
    · simp [pad,s]

def spacing (g : Nat) := 10^(g+3)

private theorem square (h : w.length=2*g+3) : scale w*1000=spacing g^2 := by
  simp only [spacing,scale,h,← Nat.pow_mul,show (g+3)*2=2*g+3+3 by omega,
    Nat.pow_add 10 (2*g+3) 3]

private theorem third (g : Nat) :
    T (1676*spacing g^2+676*spacing g+675) = 7436*(spacing g^2+spacing g+1) := by
  obtain ⟨v,n,e,s⟩ := centered g
  have h := PellFinish.boxed [1,6,7,6] [6,7,5] v (by decide)
  change T ((1676*scale v+value v)*1000+675) =
    (1676*scale v+value v)*1000+675+((576*scale v+value v.reverse)*10000+6761) at h
  have eq := square n
  have k : value v*1000=676*spacing g := by
    rw [spacing,e,Nat.pow_add,Nat.mul_assoc]
  rw [s] at h
  have a : 1676*spacing g^2+676*spacing g+675=(1676*scale v+value v)*1000+675 := by
    omega
  rw [a,h]
  omega

private theorem second {u : W} (len : u.length=2*g+3)
    (p : mirrorSum u+1=scale u+676*10^g) :
    T ((887*scale u+value u)*1000+887) = 1676*spacing g^2+676*spacing g+675 := by
  have h := PellFinish.boxed [8,8,7] [8,8,7] u (by decide)
  change T ((887*scale u+value u)*1000+887) =
    (887*scale u+value u)*1000+887+((788*scale u+value u.reverse)*1000+788) at h
  have eq := square len
  have k : 10^g*1000=spacing g := by rw [spacing,Nat.pow_add]
  rw [h]
  unfold mirrorSum at p
  omega

theorem actual (len : w.length=2*g+9) (m : family g w) :
    value w ≠ rev 10 (value w) ∧ T (value w) ≠ rev 10 (T (value w)) ∧
    T (T (value w)) ≠ rev 10 (T (T (value w))) ∧
    T (T (T (value w))) = surround 10 7436 7436 0 (g+3) := by
  obtain ⟨s,_,r⟩ := PellRows.size m.1
  have z := PellCut.actual (show PellFront.W (value w)=2*3+(2*g+3) by omega)
  rw [(Coded.correct ten w m.1).2,List.reverse_reverse] at z
  obtain ⟨_,h,e⟩ := z
  obtain ⟨q,b⟩ := (PellRows.fits [7,18,7] (band 0 0 g) w (by simp; omega)).mp m.2
  have a : DecimalDelay.seen (value w) 3=[7,18,7] := by rw [DecimalDelay.seen,r]; exact q
  obtain ⟨u,t,k,d⟩ := realize h b
  have sc : scale u=scale (PellCut.center 3 w) := by rw [scale,t]; rfl
  rw [a] at e
  change T (value w) = (887*scale (PellCut.center 3 w)+mirrorSum (PellCut.center 3 w))*1000+887 at e
  simp only [Nat.add_zero,Nat.zero_mul,Nat.zero_add] at k
  rw [k,← sc] at e
  have y : T (T (value w))=1676*spacing g^2+676*spacing g+675 := by
    rw [e,second (t.trans h) d]
  have j := congrArg T y
  rw [third] at j
  have even (v : Nat) (a : v=rev 10 v) : T v = v+v := congrArg (v+·) a.symm
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,?_⟩
  · have := even _ h
    omega
  · have := even _ h
    have l : spacing g = 10^g*1000 := by rw [spacing,Nat.pow_add]
    omega
  · have := even _ h
    omega
  · rw [j,surround,Nat.zero_add]
    unfold spacing
    grind

theorem agrees (len : w.length=2*g+9) (m : family g w)
    (room : PellFront.W (orbit 10 196 r) ≤ g+3) : PellBound.agrees w r := by
  intro i hi
  obtain ⟨a,b,c,e⟩ := actual len m
  by_cases lo : 3 ≤ i
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
    have z : orbit 10 (value w) 3=surround 10 7436 7436 0 (g+3) := e
    rw [PellOrbit.offset,PellOrbit.start] at room
    rw [PellOrbit.offset,PellOrbit.offset 196,z,PellOrbit.start]
    have p : 0 < 7436 := by decide
    have f := Separated.surround_preserves ten (s:=0) p p (fun _ _ => rfl) room
      (show d ≤ t by omega)
    simpa only [and_self] using f.2.2
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact iff_of_false a (by decide +kernel)
    · exact iff_of_false b (by decide +kernel)
    · exact iff_of_false c (by decide +kernel)

end PellCollar
