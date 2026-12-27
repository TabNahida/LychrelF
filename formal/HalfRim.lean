import HalfBoard

/-! Peel one whole ring. Its vertices can be renamed, retaining every old
    name and input sum. It is unnecessary to choose carries periodically. -/
namespace Half
open Coded
set_option maxHeartbeats 2900000

def Period {α : Type} (h : Nat) (f : Nat → α) := ∀ i, f (i+h)=f i

variable {h n k : Nat} {u : Nat → Nat} {B : Board}

theorem flat (p : 0<h) (e : Period h u) (inc : ∀ i, u i≤u (i+1)) (i : Nat) :
    u i=u (i+1) := by
  have mono (j : Nat) : u (i+1)≤u (i+1+j) := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (inc _)
  have d := mono (h-1)
  rw [show i+1+(h-1)=i+h by omega,e] at d
  exact Nat.le_antisymm (inc i) d

theorem constant {α : Type} {f : Nat → α} (e : ∀ i, f i=f (i+1)) (i : Nat) :
    f i=f 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (e i).symm.trans ih

structure Rim where
  a : Bit
  x : Bits
  b : Bit

def Rim.word (r : Rim) := frame r.a r.x r.b
def Rim.s (r : Rim) := r.a.val+r.b.val
theorem Rim.tri (r : Rim) : r.s ∈ Half.tri := inTri (by unfold s;omega)

noncomputable def rim (x : Bits) : Rim :=
  if h : 2≤x.length then
    Classical.choose (show ∃ r : Rim, x=r.word from
      let ⟨a,u,b,e⟩ := Half.split x h
      ⟨⟨a,u,b⟩,e⟩)
  else ⟨0,[],0⟩

theorem rimEq {x : Bits} (d : 2≤x.length) : x=(rim x).word := by
  unfold rim
  rw [dite_eq_left d]
  exact Classical.choose_spec (show ∃ r : Rim, x=r.word from
    let ⟨a,u,b,e⟩ := Half.split x d
    ⟨⟨a,u,b⟩,e⟩)

variable {r v : Nat → Rim} {a b : Gate}

theorem exposed {x y : Rim} (d : Window a b x.word y.word) :
    ∃ p q, Window p q x.x y.x ∧ Exit.mk y.s p q ∈ windows a b x.s := by
  obtain ⟨i,w,j,p,q,e,g,t⟩ := d.split
  obtain ⟨rfl,rfl,rfl⟩ := frameInj e
  exact ⟨p,q,g,t⟩

theorem Rim.eqSum {x y : Rim} (d : x.x.length=y.x.length) (g : x.s=y.s)
    (m : mirrorSum x.x=mirrorSum y.x) : mirrorSum x.word=mirrorSum y.word := by
  unfold word
  unfold s at g
  rw [frameSum,frameSum,d,g,m]

def kind : Bits → Nat
  | [] => 0
  | i::_ => i.val+1
theorem smallKind (x : Bits) : kind x ∈ tri := by
  cases x with
  | nil => exact inTri (by decide)
  | cons => apply inTri;rw [kind];omega

theorem atCenter {x y : Bits} {i j : Bit} (same : x.length=y.length)
    (lim : x.length<2) (p : Window a b x (frame i y j)) :
    (i.val+j.val,kind y) ∈ endsAt a b (kind x) := by
  match x with
  | [] =>
    obtain rfl := List.length_eq_zero_iff.mp same.symm
    exact p.nil
  | [u] =>
    obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp same.symm
    exact p.one
  | u::w::t => simp at lim;omega

theorem kindInj {x y : Bits} (same : x.length=y.length)
    (lim : x.length<2) (g : kind x=kind y) : x=y := by
  match x with
  | [] => exact (List.length_eq_zero_iff.mp same.symm).symm
  | [u] =>
    obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp same.symm
    rw [kind,kind] at g
    rw [show u=f by apply Fin.ext;omega]
  | u::w::t => simp at lim;omega

def Ring (B : Board) (k : Nat) (u : Nat → Nat) (r : Nat → Rim) :=
  ∀ i, ∃ p q, Arc.mk (u i) (u (i+1)) (r i).s p q ∈ (B k).rows ∧
    Window p q (r i).x (r (i+1)).word

def Fixed (u : Nat → Nat) (r : Nat → Rim) :=
  ∀ i, u i=u (i+1) ∧ mirrorSum (r i).word=mirrorSum (r (i+1)).word

theorem Ring.short (g : Good B) (p : 0<h) (pu : Period h u) (pr : Period h r)
    (l : ∀ i, (r i).x.length=n) (d : n<2) (e : Ring B k u r) : Fixed u r := by
  let f i := (B k).score (u i) (r i).s (kind (r i).x)
  have per : Period h f := by intro i;unfold f;rw [pu,pr]
  have ok (i : Nat) : f i<f (i+1) ∨
      (u i=u (i+1) ∧ (r i).s=(r (i+1)).s ∧ kind (r i).x=kind (r (i+1)).x) := by
    obtain ⟨a,b,m,c⟩ := e i
    exact (g.safe k _ m).1 _ (smallKind _) _
      (atCenter ((l i).trans (l (i+1)).symm) (by rw [l];exact d) c)
  have mono (i : Nat) : f i≤f (i+1) := by
    rcases ok i with t|⟨t,a,b⟩
    · exact Nat.le_of_lt t
    · unfold f;rw [t,a,b];exact Nat.le_refl _
  intro i
  obtain ⟨a,b,c⟩ := (ok i).resolve_left (Nat.not_lt.mpr (Nat.le_of_eq (flat p per mono i).symm))
  have length := (l i).trans (l (i+1)).symm
  exact ⟨a,Rim.eqSum length b (congrArg mirrorSum (kindInj length (by rw [l];exact d) c))⟩

end Half
