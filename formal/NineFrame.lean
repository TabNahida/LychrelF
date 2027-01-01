import NineStep

/-! Glue eight places at each end to an arbitrary accepted middle.
The side conditions check canonical widths and a mismatch at each
intermediate time, even if the middle happens to be symmetric. -/
namespace Nine
open Coded (value mirrorSum lead)
open PellMiddle
open PellFront (T)
open Ordinary (orbit rev)
abbrev Box := Coded.Pair 10
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {h l t x n : Nat} {w r : W} {p z : Box}

def shape (z : Box) := z.l.length=8 ∧ z.r.length=8 ∧ 0 < lead z.l

def glue (x h l : Nat) (z : Box) := shape z ∧ h+b x=value (z.l ++ saved x) ∧
    l=a x*10^8+value z.r

instance (z : Box) : Decidable (shape z) := by unfold shape; infer_instance
instance (x h l : Nat) (z : Box) : Decidable (glue x h l z) := by unfold glue; infer_instance

def side (p : Box) (v : W) := value (p.wrap v)

theorem attach (e : glue x h l z) (m : frame x w r) :
    (h*scale w+mirrorSum w)*10^8+l=side z r := by
  obtain ⟨v,s,f,rfl⟩ := m
  obtain ⟨⟨_,k,_⟩,i,j⟩ := e
  have form : z.wrap (saved x ++ v) = (z.l ++ saved x) ++ (v ++ z.r) := by
    simp [Coded.Pair.wrap]
  rw [side,form,Coded.value_append,Coded.value_append v z.r,List.length_append,s,k,Nat.pow_add,
      ← i,j]
  change (h*scale w+mirrorSum w)*10^8+(a x*10^8+value z.r) =
    (h+b x)*(scale w*10^8)+(value v*10^8+value z.r)
  grind

private theorem same (p : Box) (w : W) (s : shape p) :
    T (side p w)=mirrorSum (p.wrap w) := by
  have a : 0 < lead (p.wrap w) := Coded.lead_append _ _ s.2.2
  have r : rev 10 (value (p.wrap w)) = value (p.wrap w).reverse := by
    rw [Ordinary.reversal ten,(Coded.correct ten _ a).2]
  exact congrArg (value (p.wrap w) + ·) r

theorem advance_box (s : shape p) (e : glue x (value p.l+value p.r.reverse)
    (value p.r+value p.l.reverse) z) (m : frame x w r) :
    T (side p w) = side z r := by
  rw [same _ _ s,Coded.sum_wrap _ _ (s.1.trans s.2.1.symm),s.1,← attach e m,scale]
  grind

theorem distinct (w : W) (s : shape p) (e : p.l ≠ p.r.reverse) :
    side p w ≠ rev 10 (side p w) := by
  intro hp
  have u := (Ordinary.palindrome ten _).mp hp
  have a : 0 < lead (p.wrap w) := Coded.lead_append _ _ s.2.2
  rw [side,(Coded.correct ten _ a).2,List.reverse_reverse] at u
  have eq := congrArg (List.take 8) u
  apply e
  have t (v u : W) (h : v.length=8) : (v ++ u).take 8 = v := by
    rw [← h,List.take_left]
  rw [Coded.Pair.wrap,List.reverse_append,List.reverse_append,List.append_assoc,
    t _ _ (by rw [List.length_reverse,s.2.1]),t _ _ s.1] at eq
  exact eq.symm

def extra : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => (saved x).length + extra t (x/64)

def early : Nat → Nat → Prop
  | 0, _ => True
  | t+1, n => n ≠ rev 10 n ∧ early t (T n)

def target (g : Nat) := 10755470*(10^(g+8)+1)

def guide : Nat → Nat → Box → List Box → Bool
  | 0, _, p, _ => decide (shape p ∧ value p.l=10755470 ∧ value p.r=10755470)
  | _+1, _, _, [] => false
  | t+1, x, p, z::zs =>
      decide (shape p ∧ p.l ≠ p.r.reverse ∧
        glue x (value p.l+value p.r.reverse) (value p.r+value p.l.reverse) z)
      && guide t (x/64) z zs

theorem shift (t n : Nat) : orbit 10 n (t+1)=orbit 10 (T n) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit,ih,orbit.eq_2 10 (T n)]

theorem realize {zs : List Box} (u : guide t x p zs = true) (e : route t x w) :
    early t (side p w) ∧ orbit 10 (side p w) t = target (w.length+extra t x) := by
  induction t generalizing x w p zs with
  | zero =>
    simp only [guide,decide_eq_true_eq] at u
    refine ⟨trivial,?_⟩
    change value w=0 at e
    rw [orbit,side,Coded.val_wrap _ _ (u.1.1.trans u.1.2.1.symm),
      u.1.1,u.2.1,u.2.2,e,target,extra,Nat.add_zero,Nat.pow_add]
    grind
  | succ t ih =>
    cases zs with
    | nil => simp [guide] at u
    | cons z zs =>
      simp only [guide,Bool.and_eq_true,decide_eq_true_eq] at u
      obtain ⟨r,h,c⟩ := e
      have k := advance_box u.1.1 u.1.2.2 h
      obtain ⟨f,g⟩ := ih u.2 c
      rw [early,shift,k,extra]
      refine ⟨⟨distinct w u.1.1 u.1.2.1,f⟩,g.trans ?_⟩
      obtain ⟨v,l,_,rfl⟩ := h
      congr 1
      rw [List.length_append,l]; omega

end Nine
