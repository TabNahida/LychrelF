import DyadicEdges

/-!
Sharpness at the one-step threshold in the exact projected graph.
Here p=2^r, so the next power of two is 16p.
-/
namespace DyadicGap.Local
open EndpointGrowth
set_option maxHeartbeats 1800000
variable {b p t g m n k r : Nat} {x y z : Ends}

/-- In the lower half of the block, the required incoming carries
are the digits of the remainder in one Euclidean division. -/
theorem lowerCycle (eq : p=2^r) (size : 8≤p) (lo : 8*p≤b) (hi : b<12*p) :
    ∃ x, Path b x x (r+4) 1 := by
  let M := 8*p
  have pow : 2^(r+3)=M := by unfold M;rw [Nat.pow_add,←eq]; omega
  by_cases same : b=M
  · have high : 1<b := by omega
    let x : Ends := ⟨1,0⟩
    have left : Path b x ⟨b,b-1⟩ (r+3) 0 := by
      apply rectangle (D:=0) (H:=b-1)
      all_goals (try simp only [pow,Nat.mul_zero,Nat.zero_mul,Nat.one_mul]) <;> omega
    have e : Edge b ⟨b,b-1⟩ x 1 := by
      refine .carry 0 0 1 ?_ (by omega) (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Valid,x,Nat.mul_zero,Nat.mul_one] <;> omega
    exact ⟨x,left.snoc e⟩
  let D := b-M
  have ml : 64≤M := by unfold M; omega
  have dl : 1≤D := by unfold D M at *;omega
  have du : 2*D+2≤M := by unfold D M; omega
  let A := 2*b*D-1
  have floor := Nat.mul_le_mul_left (2*b) dl
  rw [Nat.mul_one] at floor
  have ceiling := Nat.mul_le_mul_left b du
  rw [Nat.mul_add,show b*(2*D)=2*b*D by grind] at ceiling
  let q := A/(M-1)
  let H := A%(M-1)
  have rem : H+(M-1)*q=A := Nat.mod_add_div _ _
  have hr : H<M-1 := Nat.mod_lt _ (by omega)
  have ql : 0<q := by
    by_cases zero : q=0
    · rw [zero,Nat.mul_zero] at rem
      unfold A at rem
      unfold M at *
      omega
    · exact Nat.pos_of_ne_zero zero
  have qu : q<b := by
    apply Nat.lt_of_not_le
    intro bad
    have big := Nat.mul_le_mul_left (M-1) bad
    rw [Nat.mul_comm (M-1) b,Nat.mul_sub,Nat.mul_one] at big
    unfold A at rem
    omega
  let x : Ends := ⟨1,q⟩
  have left : Path b x ⟨b,q-1⟩ (r+3) 0 := by
    apply rectangle (D:=D) (H:=H)
    · decide
    · omega
    · rw [pow];unfold M; omega
    · rw [pow];omega
    · rw [pow];omega
    · rw [pow,Nat.one_mul];unfold D M;omega
    · rw [pow]
      have mul : (M-1)*q+q=q*M := by
        rw [Nat.mul_comm (M-1),←Nat.mul_succ,show (M-1).succ=M by omega]
      unfold A at rem
      omega
  have e : Edge b ⟨b,q-1⟩ x 1 := by
    refine .carry 0 0 1 ?_ (by omega) (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,x,Nat.mul_zero,Nat.mul_one] <;> omega
  exact ⟨x,left.snoc e⟩

theorem oneCycle (eq : p=2^r) (size : 8≤p) (dist : b+1=16*p) :
    Path b ⟨2,1⟩ ⟨2,1⟩ (r+4) 1 := by
  have pow : 2^(r+3)=8*p := by rw [Nat.pow_add,←eq];omega
  have left : Path b ⟨2,1⟩ ⟨16*p,b-1⟩ (r+3) 0 := by
    apply rectangle (D:=0) (H:=8*p-2)
    all_goals (try simp only [pow,Nat.mul_zero,Nat.one_mul]) <;> omega
  have e : Edge b ⟨16*p,b-1⟩ ⟨2,1⟩ 1 := by
    refine .carry 0 0 1 ?_ (by omega) (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_zero,Nat.mul_one] <;> omega
  exact left.snoc e

theorem threeCycle (eq : p=2^r) (dist : b+3=16*p) :
    Path b ⟨1,b-1⟩ ⟨1,b-1⟩ (r+4) 1 :=
  land (t:=r+1) (by decide) (by rw [Nat.pow_succ,←eq];omega)

theorem twoCycle (eq : p=2^r) (size : 8≤p) (dist : b+2=16*p) :
    Path b ⟨2,1⟩ ⟨2,1⟩ (2*r+7) 2 := by
  have pow : 2^(r+3)=8*p := by rw [Nat.pow_add,←eq];omega
  have left : Path b ⟨2,1⟩ ⟨16*p,b-4⟩ (r+3) 0 := by
    apply rectangle (D:=0) (H:=8*p-6)
    all_goals (try simp only [pow,Nat.mul_zero,Nat.one_mul]) <;> omega
  have e : Edge b ⟨16*p,b-4⟩ ⟨3,b-1⟩ 1 := by
    refine .carry 0 0 1 ?_ (by omega) (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_zero,Nat.mul_one] <;> omega
  have right : Path b ⟨3,b-1⟩ ⟨16*p-1,b-1⟩ (r+2) 0 := by
    apply hold (by decide) (by omega)
    rw [Nat.pow_add,←eq]
    omega
  have f : Edge b ⟨16*p-1,b-1⟩ ⟨2,1⟩ 1 := by
    refine .carry 0 0 1 ?_ (by omega) (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_zero,Nat.mul_one] <;> omega
  rw [show 2*r+7=r+4+(r+3) by omega]
  exact (left.snoc e).append (right.snoc f)

/-- The fourth exceptional distance. The first gap goes from outer
sum 1 to 3, the second back to 1. -/
theorem middleCycle (eq : p=2^r) (hr : 3≤r) (dist : b+3=14*p) :
    Path b ⟨1,b-1⟩ ⟨1,b-1⟩ (2*r+7) 2 := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hr
  let u := 2^v
  have pos : 1≤u := Nat.two_pow_pos v
  have pu : p=8*u := by rw [eq,hv,Nat.pow_add]
  have pow : 2^(v+4)=16*u := by unfold u;rw [Nat.pow_add];omega
  have beginGap : Path b ⟨1,b-1⟩ ⟨6,2*b-2⟩ 2 0 := by
    have w : Path b ⟨1,b-1⟩ ⟨3,b-1⟩ 1 0 := hold (by decide) (by omega) (by decide)
    exact w.snoc (miss (by decide) (by omega))
  have block : Path b ⟨6,2*b-2⟩ ⟨112*u-1,196*u-10⟩ (v+4) 0 := by
    apply rectangle (D:=16*u-1) (H:=4*u-4)
    · decide
    · omega
    · rw [pow];omega
    · rw [pow];omega
    · rw [pow];omega
    · rw [pow];omega
    · rw [pow, Nat.mul_sub,Nat.mul_one,Nat.sub_mul]
      have l := Nat.mul_le_mul_left (2*b) (show 1≤16*u by omega)
      rw [Nat.mul_one] at l
      have h := Nat.mul_le_mul_right (16*u) (show 2≤2*b by omega)
      omega
  have up : Edge b ⟨112*u-1,196*u-10⟩ ⟨3,84*u-3⟩ 1 := by
    refine .carry 0 1 1 ?_ (by omega) (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_one] <;> omega
  have a : Edge b ⟨3,84*u-3⟩ ⟨6,168*u-5⟩ 0 := by
    refine .keep 1 0 ?_ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_zero] <;> omega
  have e : Edge b ⟨6,168*u-5⟩ ⟨13,b-1⟩ 0 := by
    refine .keep 0 1 ?_ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Valid,Nat.mul_one] <;> omega
  have close : Path b ⟨13,b-1⟩ ⟨1,b-1⟩ (v+1+3) 1 := by
    apply land (by decide)
    rw [Nat.pow_succ]
    unfold u at *
    omega
  have left := (beginGap.append block).snoc up
  have right := (a.single.snoc e).append close
  rw [show 2*r+7=(2+(v+4)+1)+(2+(v+1+3)) by omega]
  exact left.append right

def FullStep (b r : Nat) : Prop :=
  ∀ {x t g}, Path b x x t g → t≤(r+3)*g

def HalfStep (b r : Nat) : Prop :=
  ∀ {x t g}, Path b x x t g → 2*t≤(2*r+7)*g

theorem classification (hr : 3≤r) (eq : p=2^r) (lo : 8*p≤b) (hi : b<16*p) :
    (FullStep b r ↔ 12*p≤b ∧ b+4≤16*p ∧ b+3≠14*p) ∧
    (HalfStep b r ↔ 12*p≤b ∧ b+1≠16*p ∧ b+3≠16*p) := by
  have size : 8≤p := by rw [eq];exact Nat.pow_le_pow_right (by decide : 0<2) hr
  have bound : ∀ {x t g}, Path b x x t g → 2*t≤rate p (16*p-b) r*g := by
    subst p
    exact fun w => cycle_bound hr lo hi w
  have bad : (b<12*p ∨ b+1=16*p ∨ b+3=16*p) → ¬HalfStep b r := by
    rintro (l|m|n) h
    · obtain ⟨x,w⟩ := lowerCycle eq size lo l
      have := h w
      omega
    · have := h (oneCycle eq size m)
      omega
    · have := h (threeCycle eq n)
      omega
  have part : HalfStep b r ↔ 12*p≤b ∧ b+1≠16*p ∧ b+3≠16*p := by
    constructor
    · intro h
      have := mt bad (show ¬¬HalfStep b r from fun nn => nn h)
      omega
    · intro ok x t g w
      have le : rate p (16*p-b) r≤2*r+7 := by unfold rate;split <;> (try split) <;> omega
      exact Nat.le_trans (bound w) (Nat.mul_le_mul_right g le)
  refine ⟨⟨?_,?_⟩,part⟩
  · intro h
    have half : HalfStep b r := by
      intro x t g w
      have := h w
      rw [Nat.add_mul,Nat.mul_assoc]
      rw [Nat.add_mul] at this
      omega
    have ok := part.mp half
    have d2 : b+2≠16*p := by
      intro d
      have := h (twoCycle eq size d)
      omega
    have mid : b+3≠14*p := by
      intro d
      have := h (middleCycle eq hr d)
      omega
    omega
  · intro ok x t g w
    have le : rate p (16*p-b) r=2*r+6 := by unfold rate;split <;> (try split) <;> omega
    have := bound w
    rw [le,Nat.add_mul,Nat.mul_assoc] at this
    rw [Nat.add_mul]
    omega

#print axioms classification
end DyadicGap.Local
