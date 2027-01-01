import NineOpen

/-! Two additional sums can force all prescribed carries at the
boundary of an arbitrary middle. At every addition we cover *both*
high carries from that middle, with no independence assumption. -/
namespace Nine.Open
open Coded (value mirrorSum)
open PellMiddle
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {q u x y z k t : Nat} {w : W}

def inner (x q u : Nat) := (u+(q+a x)/10)/10
def descend (x q k : Nat) :=
  (q+a x)/10+2*k+4*(if delay x=0 then 0 else (q+k)%10+1)

def test (x q u k : Nat) (f : Nat → Nat → Bool) : Bool :=
  let y := descend x q ((u+k)/10)
  let z := descend y u k
  a z == inner x q u && b z == k && allowed x y q && allowed y z u &&
    f ((high x y q).val+(low x q).val) ((high y z u).val+(low y u).val)

def force : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | t+1, x, q, u =>
      test x q u 0 (force t (x/64)) && test x q u 1 (force t (x/64))

private theorem centre (w : W) (c : Nat) (p : c ≤ 1) :
    ∃ k, k ≤ 1 ∧ ∀ z, a z=c → b z=k → ∃ r, frame z w r := by
  let m := mirrorSum w+c
  have h := size w
  have e : m < 2*scale w := by have := small w; unfold m; omega
  refine ⟨m/scale w,?_,?_⟩
  · apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul h).mpr e
  · intro z lo hi
    obtain ⟨v,len,num⟩ := EndpointGrowth.fixed_width ten w.length (m%scale w) (Nat.mod_lt _ h)
    refine ⟨_,v,len,?_,rfl⟩
    rw [lo,hi,num]
    exact (Nat.div_add_mod' m (scale w)).symm

theorem forced (i j d e : D) (q0 : q=i.val+j.val) (q1 : u=d.val+e.val)
    (h : force t x q u = true) (w : W) :
    path t x 0 (pad i j (pad d e w)) := by
  induction t generalizing x i j d e q u w with
  | zero => exact ⟨pad i j (pad d e w),by simp⟩
  | succ t ih =>
    have c : inner x q u ≤ 1 := by unfold inner a; omega
    obtain ⟨k,p,step⟩ := centre w _ c
    have ok : test x q u k (force t (x/64)) = true := by
      simp only [force,Bool.and_eq_true] at h
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · exact h.1
      · exact h.2
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨r,f⟩ := step _ ok.1.1.1.1 ok.1.1.1.2
    have ff := extend i j q0 ok.1.1.2 (extend d e q1 ok.1.2 f)
    exact ⟨_,ff,ih _ _ _ _ rfl rfl ok.2 r⟩

end Nine.Open
