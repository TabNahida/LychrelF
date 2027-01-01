import PellRows

/-! A sufficient condition on an arbitrary fixed-width centre. The first
addition stays within the centre. The second one carries out and its last
digit can be incremented without another carry. -/
namespace PellSlot
open Coded (mirrorSum value)
open PellMiddle
open PellCut (sums)
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def eligible (v : W) := 5 ≤ sums v 0 ∧ sums v 0 ≤ 8

def ready (v : W) :=
  ∃ (y z : W) (j : D), y.length=v.length ∧ mirrorSum v=value y ∧
    v.length=z.length+1 ∧ j.val+1 < 10 ∧
    mirrorSum y=(scale z+value z)*10+j.val

private theorem head (i j : D) (w : W) : sums (pad i j w) 0 = i.val+j.val := by
  simp [sums,pad,Middle.atPos,Nat.add_comm]
  rfl

theorem sufficient (v : W) (len : 2 ≤ v.length) (e : eligible v) : ready v := by
  obtain ⟨i,j,w,rfl⟩ := PellCut.unpad v len
  rw [eligible,head] at e
  let q := i.val+j.val
  let c := mirrorSum w / scale w
  have hc : c ≤ 1 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (size w)).mpr
    have := small w
    omega
  obtain ⟨u,s,r⟩ := EndpointGrowth.fixed_width ten w.length
    (mirrorSum w % scale w) (Nat.mod_lt _ (size w))
  have eq : c*scale w+value u=mirrorSum w := by rw [r]; exact Nat.div_add_mod' _ _
  let a : D := ⟨q+c,by unfold q; omega⟩
  let b : D := ⟨q,by unfold q; omega⟩
  let k : D := ⟨a.val+b.val-10,by omega⟩
  have sk : a.val+b.val=k.val+10 ∧ k.val ≤ 7 := by
    have bound : 10 ≤ a.val+b.val ∧ a.val+b.val ≤ 17 := by
      change 10 ≤ q+c+q ∧ q+c+q ≤ 17
      have u : 5 ≤ q ∧ q ≤ 8 := e
      exact ⟨Nat.add_le_add (Nat.le_trans u.1 (Nat.le_add_right _ _)) u.1,
        Nat.add_le_add (Nat.add_le_add u.2 hc) u.2⟩
    change a.val+b.val = a.val+b.val-10+10 ∧ a.val+b.val-10 ≤ 7
    omega
  have hs : scale u=scale w := by simp [scale,s]
  let t := k.val*scale w+mirrorSum u+1
  have ht : t < 10^(w.length+1) := by
    have := Nat.mul_le_mul_right (scale w) sk.2
    have l := small u
    rw [hs] at l
    rw [Nat.pow_succ]
    change t < scale w*10
    unfold t
    omega
  obtain ⟨z,l,d⟩ := EndpointGrowth.fixed_width ten (w.length+1) t ht
  refine ⟨pad a b u,z,k,by simp [s],?_,by simp [l],by omega,?_⟩
  · rw [both,val,hs]
    change (q*scale w+mirrorSum w)*10+q=((q+c)*scale w+value u)*10+q
    rw [Nat.add_mul q c, Nat.add_assoc (q*scale w),eq]
  · have sz : scale z=scale w*10 := by simp [scale,l,Nat.pow_succ]
    rw [both,sk.1,hs,sz,d,Nat.add_mul k.val 10]
    unfold t
    omega

theorem single (v : W) (len : v.length=1) (e : eligible v) : ready v := by
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
  have h : sums [i] 0=i.val+i.val := by rfl
  rw [eligible,h] at e
  rcases (show i.val=3 ∨ i.val=4 by omega) with h|h
  · have : i=3 := Fin.ext h
    subst i
    exact ⟨[6],[],2,rfl,rfl,rfl,by decide,rfl⟩
  · have : i=4 := Fin.ext h
    subst i
    exact ⟨[8],[],6,rfl,rfl,rfl,by decide,rfl⟩

private theorem constant {α : Type} (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length*n := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem all (n : Nat) : tally n (fun _ => True) = 10^n := by
  match n with
  | 0 => simp [tally]
  | 1 => simp [tally,constant]
  | n+2 =>
    rw [tally]
    simp only [all n,constant]
    rw [show allPairs.length=100 by decide +kernel,Nat.pow_add]
    exact Nat.mul_comm _ _

theorem count (n : Nat) : tally (n+2) eligible = 30*10^n := by
  let f := fun u : D × D => if 5 ≤ u.1.val+u.2.val ∧ u.1.val+u.2.val ≤ 8 then 1 else 0
  have val : (allPairs.map f).sum = 30 := by decide +kernel
  have h (u : D × D) : tally n (fun w => eligible (pad u.1 u.2 w)) =
      f u*10^n+f u*0 := by
    by_cases e : 5 ≤ u.1.val+u.2.val ∧ u.1.val+u.2.val ≤ 8
    · simp only [eligible,head,e,true_and,f,ite_true,all,Nat.one_mul,Nat.mul_zero,Nat.add_zero]
    · simp only [eligible,head,e,f,ite_false,empty,Nat.zero_mul,Nat.add_zero]
  rw [tally]
  simp only [h]
  rw [linear,val,Nat.mul_zero,Nat.add_zero]

end PellSlot
