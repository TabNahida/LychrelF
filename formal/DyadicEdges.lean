import DyadicRate

/-!
The exact two-pair graph, with a free incoming carry from the interior.
The constructions below certify cycles in this graph only.
-/
namespace DyadicGap.Local
open EndpointGrowth
set_option maxHeartbeats 1400000
variable {b p t g m n k r : Nat} {x y z : Ends}

def Valid (b : Nat) (x : Ends) : Prop :=
  0<x.s ∧ x.s+1<2*b ∧ x.q+1<2*b

/-- The freely chosen bit h enters the high copy of the second pair.
k leaves it, i leaves the low copy of the outer pair. -/
inductive Edge (b : Nat) (x y : Ends) : Nat → Prop
  | keep (h k : Nat) (src : Valid b x)
      (hi : h≤1) (ki : k≤1) (kl : b*k≤x.q+h) (ku : x.q+h<b*k+b)
      (stable : x.s+k<b) (outer : y.s=2*x.s+k) (inner : (x.q<b ∧ y.q+b*k=2*x.q+h) ∨
               (b≤x.q ∧ y.q+b*k+b=2*x.q+h)) :
      Edge b x y 0
  | carry (h k i : Nat) (src : Valid b x)
      (hi : h≤1) (ki : k≤1) (kl : b*k≤x.q+h) (ku : x.q+h<b*k+b)
      (ii : i≤1) (il : b*i≤x.s) (iu : x.s<b*i+b)
      (grow : b≤x.s+k) (outer : y.s+b*i=x.s+1)
      (inner : (x.q+i<b ∧ y.q+b=x.s+k+(x.q+i)) ∨
               (b≤x.q+i ∧ y.q+2*b=x.s+k+(x.q+i))) : Edge b x y 1

theorem Edge.flat (e : Edge b x y 0) : Flat b x y := by
  cases e with
  | keep h k v hi ki =>
    unfold Flat Quiet
    unfold Valid at v
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega

theorem Edge.rise (e : Edge b x y 1) : Rise b x y := by
  cases e with
  | carry h k i v hi ki _ _ ii =>
    unfold Rise Jump
    unfold Valid at v
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega

theorem Edge.source (e : Edge b x y g) : Valid b x := by
  cases e <;> assumption

theorem Edge.target (e : Edge b x y g) : Valid b y := by
  cases e with
  | keep h k v hi ki =>
    unfold Valid at *
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega
  | carry h k i v hi ki _ _ ii =>
    unfold Valid at *
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega

inductive Path (b : Nat) : Ends → Ends → Nat → Nat → Prop
  | nil {x : Ends} : Valid b x → Path b x x 0 0
  | cons {x y z : Ends} {i t g : Nat} :
      Edge b x y i → Path b y z t g → Path b x z (t+1) (i+g)

theorem Path.first (w : Path b x y t g) : Valid b x := by
  cases w with
  | nil h => exact h
  | cons e _ => exact e.source

theorem Path.append (w : Path b x y t g) (u : Path b y z m n) :
    Path b x z (t+m) (g+n) := by
  induction w with
  | nil => simpa
  | @cons x y v i t g e _ ih =>
    rw [show t+1+m=t+m+1 by omega,Nat.add_assoc i]
    exact .cons e (ih u)

theorem Edge.single (e : Edge b x y g) : Path b x y 1 g :=
  Path.cons e (.nil e.target)

theorem Path.snoc (w : Path b x y t g) (e : Edge b y z n) :
    Path b x z (t+1) (g+n) := w.append e.single

theorem Path.trace (w : Path b x y t g) : Trace b x t g := by
  induction w with
  | nil v => exact .stop (.done _) (by unfold Valid at v;omega)
  | @cons x y z i t g e _ ih =>
    rcases (show i=0 ∨ i=1 by cases e <;> simp) with rfl|rfl
    · rw [Nat.zero_add]; exact .prefix e.flat ih
    · rw [show t+1=0+1+t by omega,Nat.add_comm 1 g]
      exact .more (.done _) e.rise ih

theorem Path.repeatCycle (w : Path b x x t g) (k : Nat) : Path b x x (t*k) (g*k) := by
  induction k with
  | zero => simpa using Path.nil w.first
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.append w

theorem cycle_bound (hr : 3≤r) (lo : 8*2^r≤b) (hi : b<16*2^r)
    (w : Path b x x t g) : 2*t≤price b r*g := by
  let k := 2*r+13
  have extra : 2*r+12<k := by unfold k;omega
  have bound := trace_bound hr lo hi (w.repeatCycle k).trace w.first.1
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at bound
  apply Nat.le_of_not_lt
  intro bad
  have high := Nat.mul_le_mul_right k (show price b r*g+1≤2*t by omega)
  rw [Nat.add_mul,Nat.one_mul] at high
  omega

/-- Read the low bits of the two carry words backwards. A final
distance greater than 2^t from 2b keeps every intermediate second
sum in range and excludes the special b-1 to b-1 branch. -/
theorem rectangle {s q S Q D H : Nat}
    (pos : 0<s) (outer : S+1<2*b) (inner : Q+2^t<2*b)
    (dk : D<2^t) (hh : H<2^t)
    (first : S=s*2^t+D) (second : Q+2*b*D=q*2^t+H) :
    Path b ⟨s,q⟩ ⟨S,Q⟩ t 0 := by
  induction t generalizing S Q D H with
  | zero =>
    simp at *
    subst D H S
    simp at second
    subst Q
    exact .nil (by simp [Valid];omega)
  | succ t ih =>
    rw [Nat.pow_succ] at inner dk hh first second
    have splitD := (Nat.mod_add_div D 2).symm
    have splitH := (Nat.mod_add_div H 2).symm
    let k := D%2
    let h := H%2
    have kd : D=k+2*(D/2) := splitD
    have hd : H=h+2*(H/2) := splitH
    have kb : k<2 := Nat.mod_lt _ (by decide)
    have hb : h<2 := Nat.mod_lt _ (by decide)
    let u := s*2^t+D/2
    let v := (Q+2*b*k)/2
    have ss : S=2*u+k := by unfold u; grind
    have ar : Q+2*b*k + 2*(2*b*(D/2)) = 2*(q*2^t+H/2)+h := by grind
    have qq : Q+2*b*k=2*v+h := by unfold v; omega
    have vq : v+2*b*(D/2)=q*2^t+H/2 := by omega
    have kk : k=0 ∨ k=1 := by omega
    have vp : v+2^t<2*b := by
      rcases kk with c|c <;> rw [c] at qq <;> simp only [Nat.mul_zero,Nat.mul_one] at qq <;> omega
    have up : u+1<2*b := by omega
    have step := ih up vp (D:=D/2) (H:=H/2) (by omega) (by omega) rfl vq
    have us : 0<u := by
      unfold u
      have := Nat.mul_pos pos (Nat.two_pow_pos t)
      omega
    have a := Nat.two_pow_pos t
    have vld : Valid b ⟨u,v⟩ := by simp only [Valid]; omega
    have e : Edge b ⟨u,v⟩ ⟨S,Q⟩ 0 := by
      refine .keep h k vld (by omega) (by omega) ?_ ?_ ?_ ss ?_
      all_goals
        clear_value v k
        rcases kk with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega
    exact step.snoc e

/-- The b-1 branch can persist for an arbitrary number of quiet steps. -/
theorem hold {s S : Nat} (pos : 0<s) (hi : S+1<2*b)
    (exactS : S+1=(s+1)*2^t) :
    Path b ⟨s,b-1⟩ ⟨S,b-1⟩ t 0 := by
  induction t generalizing S with
  | zero =>
    simp at exactS
    subst S
    exact .nil (by simp only [Valid];omega)
  | succ t ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at exactS
    let u := (s+1)*2^t-1
    have pu : 0<u := by
      have := Nat.mul_le_mul_right (s+1) (show 1≤2^t from Nat.two_pow_pos t)
      rw [Nat.mul_comm (2^t)] at this
      unfold u
      omega
    have eq : u+1=(s+1)*2^t := by unfold u at *; omega
    have w := ih (S:=u) (by omega) eq
    apply w.snoc (n:=0)
    exact .keep 1 1 (by simp only [Valid];omega) (by omega) (by omega)
      (by simp;omega) (by simp;omega) (by simp only;omega)
      (by simp only;omega) (by simp;omega)

theorem miss {s : Nat} (lo : 0<s) (hi : s<b) :
    Edge b ⟨s,b-1⟩ ⟨2*s,2*b-2⟩ 0 := by
  refine .keep 0 0 ?_ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Valid,Nat.mul_zero] <;> omega

/-- Append a zero carry to the outer sum, then a one, then overflow. -/
theorem land {s : Nat} (lo : 0<s) (eq : b+3=4*(s+1)*2^t) :
    Path b ⟨s,b-1⟩ ⟨1,b-1⟩ (t+3) 1 := by
  let j := (s+1)*2^t-1
  have mul := Nat.mul_le_mul_left (s+1) (show 1≤2^t from Nat.two_pow_pos t)
  rw [Nat.mul_one] at mul
  have cut : j+1=(s+1)*2^t := by unfold j;omega
  rw [Nat.mul_assoc,←cut] at eq
  have u := hold (b:=b) (t:=t) lo (S:=j) (by omega) cut
  have v := u.snoc (miss (by omega) (by omega))
  have e : Edge b ⟨2*j,2*b-2⟩ ⟨b,2*b-3⟩ 0 := by
    refine .keep 1 1 ?_ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_one] <;> omega
  have grow : Edge b ⟨b,2*b-3⟩ ⟨1,b-1⟩ 1 := by
    refine .carry 0 1 1 ?_ (by omega) (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_one] <;> omega
  exact (v.snoc e).snoc grow

end DyadicGap.Local
