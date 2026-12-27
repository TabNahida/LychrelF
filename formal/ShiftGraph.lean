import ShiftEdge
import CutDecode

/-! Only seven cuts and their digitwise complements can lie on a
successful path, for any base 2^r. This file derives their transitions
from the column equations, including the transient states. -/
namespace Shift
open PowerCuts PowerRoots
set_option maxHeartbeats 2500000
variable {b m : Nat} {s t z : Cut} {x y : List Nat}

def A : Cut := ⟨1,0,0,0,1,0⟩
def B : Cut := ⟨0,0,0,0,0,1⟩
def C (m : Nat) : Cut := ⟨0,m,0,m,1,0⟩
def D : Cut := C 0
def E : Cut := ⟨0,1,0,0,0,1⟩
def F : Cut := ⟨1,1,0,0,1,1⟩
def G : Cut := ⟨0,0,0,0,0,0⟩

def Finish (b : Nat) (s : Cut) := s=E ∨ s=inv b E

inductive Walk (b : Nat) : Cut → List Nat → List Nat → Cut → Prop where
  | stop (s : Cut) : Walk b s [] [] s
  | go {s t z : Cut} {x y : List Nat} :
      Edge b s t → Walk b t x y z → Walk b s (s.h::x) (t.l::y) z

theorem Walk.valid (w : Walk b s x y z) :
    PowerBases.allowed b x ∧ PowerBases.allowed b y := by
  induction w with
  | stop => simp [PowerBases.allowed]
  | go h _ ih =>
    have t := h.limits
    simp [PowerBases.allowed] at ih ⊢
    exact ⟨⟨t.1,ih.1⟩,⟨t.2.2.2.2.2.2.2.1,ih.2⟩⟩

theorem Walk.invert (w : Walk b s x y z) :
    Walk b (inv b s) (bar b x) (bar b y) (inv b z) := by
  induction w with
  | stop => exact .stop _
  | go h _ ih => exact .go h.invert ih

theorem restore (l : s.h < b) (r : s.l < b) (a : s.a < b) (f : s.f < b)
    (u : s.u ≤ 1) (v : s.v ≤ 1) : inv b (inv b s) = s := by
  cases s
  simp [inv] at *
  omega

theorem Finish.restore (hb : 1 < b) (p : Finish b z) : inv b (inv b z) = z := by
  rcases p with rfl|rfl <;> simp [inv,E] <;> omega

theorem Finish.invert (hb : 1 < b) (p : Finish b z) : Finish b (inv b z) := by
  obtain rfl|rfl := p
  · exact Or.inr rfl
  · exact Or.inl (Finish.restore hb (Or.inl rfl))

/-- With zero earlier carries on both sides the initial pair sum
is the leading digit of the pair sum just before the final addition. -/
theorem flat (hb : 1 < b) (h : Edge b s t) (a : s.a=0) (f : s.f=0) :
    t.f=0 ∧ t.h<b ∧ t.a<b ∧ t.u≤1 ∧ t.v≤1 ∧
    s.h+t.l≤s.u ∧ (s.l<s.v → s.h=0) ∧
    ∃ r, ((s.h+t.l=0 ∧ r=t.a) ∨ (s.h+t.l=1 ∧ r=b+t.a)) ∧
    ((s.u=0 ∧ r+t.u=t.h) ∨ (s.u=1 ∧ r+t.u=b+t.h)) ∧
    ((t.v=0 ∧ r+s.v=s.l) ∨ (t.v=1 ∧ r+s.v=b+s.l)) := by
  obtain ⟨_,_,r,p,c⟩ := h
  have j := (p.stuck a).1 f
  have k := p.total
  simp [a,f,j] at k
  have lim := p.bounds
  unfold Col at c
  have w : s.h+t.l ≤ 1 := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_left b (show 2≤s.h+t.l by omega)
    omega
  have eq : (s.h+t.l=0 ∧ r=t.a) ∨ (s.h+t.l=1 ∧ r=b+t.a) := by
    rcases Nat.eq_zero_or_pos (s.h+t.l) with e|e
    · left; rw [e] at k; simp_all
    · have e1 : s.h+t.l=1 := by omega
      right; rw [e1] at k; simp_all
  refine ⟨j,by omega,by omega,by omega,by omega,by omega,by omega,r,eq,c.2.2.2.2.2.2.2⟩

theorem usable (hb : 1 < b) (p : Finish b z) (w : Walk b s x y z)
    (a : s.a=0) (f : s.f=0) :
    s.h ≤ s.u ∧ (s.l < s.v → s.h=0) := by
  cases w with
  | stop =>
    rcases p with rfl|rfl <;> simp [E,inv] at * <;> omega
  | go h _ =>
    have t := flat hb h a f
    omega

theorem climb (hb : 1 < b) (p : Finish b z) (h : Edge b (C m) t)
    (w : Walk b t x y z) (bit : m=0 ∨ m%2=1) :
    (m=b-1 ∧ t=C t.l ∧ (t.l=0 ∨ t.l%2=1)) ∨ (m=0 ∧ (t=E ∨ t=F)) := by
  have lim := h.limits
  obtain ⟨_,_,r,q,col⟩ := h
  have st := q.stuck rfl
  have eq := q.total
  simp only [C, Nat.zero_add] at st eq col lim
  unfold Col at col
  have ru : r+t.u=b+t.h := by omega
  have rv : r=b*t.v+m := by
    rcases (show t.v=0 ∨ t.v=1 by omega) with u|u <;> simp [u] <;> omega
  have eq' : b*(t.v+t.f)=b*t.l+t.a := by rw [Nat.mul_add]; omega
  have u := congrArg (· % b) eq'
  rw [Nat.add_comm (b*t.l), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show t.a<b by omega)] at u
  simp at u
  have dl : t.v+t.f=t.l := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<b by omega)
    omega
  rcases (show t.v=0 ∨ t.v=1 by omega) with v|v
  · left
    simp [v] at rv
    refine ⟨by omega,?_,by omega⟩
    cases t; simp [C] at *; omega
  · right
    simp [v] at rv
    have nt : t.f=0 := by omega
    have head := (usable hb p w (by omega) nt).1
    refine ⟨by omega,?_⟩
    cases t; simp [E,F] at *; omega

theorem endsOnly (hb : 1 < b) (p : Finish b z)
    (w : Walk b (C m) x y z) (bit : m=0 ∨ m%2=1) :
    m=0 ∨ m=b-1 := by
  cases w with
  | stop => simp [Finish,C,E,inv] at p; omega
  | go h w => have := climb hb p h w bit; omega

theorem fromC (hb : 1 < b) (odd : (b-1)%2=1) (p : Finish b z)
    (h : Edge b (C (b-1)) t) (w : Walk b t x y z) :
    t=D ∨ t=C (b-1) := by
  rcases climb hb p h w (Or.inr odd) with ⟨_,e,bits⟩|bad
  · rw [e] at w ⊢
    rcases endsOnly hb p w bits with h|h <;> rw [h] <;> simp [D]
  · omega

theorem fromD (hb : 1 < b) (p : Finish b z)
    (h : Edge b D t) (w : Walk b t x y z) : t=E ∨ t=F := by
  rcases climb hb p h w (Or.inl rfl) with bad|⟨_,r⟩
  · omega
  · exact r


theorem nextB (hb : 1 < b) (p : Finish b z) (h : Edge b s t) (w : Walk b t x y z)
    (i : s=A ∨ s=F) : t=B := by
  have facts := flat hb h (by rcases i with rfl|rfl <;> rfl)
    (by rcases i with rfl|rfl <;> rfl)
  obtain ⟨nt,_,_,_,_,_,_,r,j⟩ := facts
  have use := usable hb p w (by rcases i with rfl|rfl <;> simp [A,F] at * <;> omega) nt
  cases t
  rcases i with rfl|rfl <;> simp [A,F,B] at * <;> omega

theorem fromB (hb : 1 < b) (h : Edge b B t) : t=inv b (C (b-1)) := by
  obtain ⟨_,_,_,_,_,_,_,r,j⟩ := flat hb h rfl rfl
  cases t; simp [B,C,inv] at *; omega

theorem spring (hb : 1 < b) (h : Edge b s t) (i : s=E ∨ s=G) : t=A ∨ t=G := by
  have facts := flat hb h (by rcases i with rfl|rfl <;> rfl)
    (by rcases i with rfl|rfl <;> rfl)
  obtain ⟨_,_,_,_,_,_,_,r,j⟩ := facts
  cases t
  rcases i with rfl|rfl <;> simp [A,E,G] at * <;> omega

end Shift
