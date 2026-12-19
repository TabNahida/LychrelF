import FiveCode

/-!
For admitted five-digit classes halving never lands in an unused middle
slot before the leading sum vanishes. The entire same-width depth is
determined by the leading sum and divisibility of a single integer.
-/
namespace FiveDepth
open Ordinary PowerBases PowerAncestors EvenEntrance FiveChains FiveCode
variable {b n m x y z X Y Z t : Nat}

theorem no_gap (hb : 1 < b) (post : holds b m X Y Z) (meet : visitsA b m)
    (enough : 2 ≤ X) (even : code b X Y Z % 2 = 0) (odd : X%2=1) : Y+2 < 2*b := by
  obtain ⟨_,_,_,_,ok,rfl,rfl,rfl⟩ := post
  have limits := ok
  simp [canonical,allowed] at limits
  by_cases e : b%2=0
  · have := even_center hb e ok meet
    omega
  obtain ⟨_,t,hit⟩ := meet
  have top := (all_odd hb (by omega : b=2*(b/2)+1) ok hit).1
  apply Nat.lt_of_not_ge
  intro bad
  have high := top (by omega)
  have parity : radix b % 2 = 1 := by
    have nz : 0 < b*(2*b) := Nat.mul_pos (by omega) (by omega)
    have h : b*(2*b)%2=0 := by rw [Nat.mul_mod]; simp
    unfold radix
    omega
  unfold code at even
  rw [Nat.add_mod,Nat.mul_mod,parity,odd,Nat.add_mod (b*_) Z,Nat.mul_mod b,
    show b%2=1 by omega,Nat.one_mul] at even
  omega

theorem half (hb : 1 < b) (post : holds b m X Y Z) (meet : visitsA b m)
    (enough : 2 ≤ X) (even : code b X Y Z % 2 = 0) :
    ∃ n y z, holds b n (X/2) y z ∧ code b X Y Z = 2*code b (X/2) y z := by
  have good := (exists_iff hb).mp ⟨_,post⟩
  unfold valid at good
  have top := no_gap hb post meet enough even
  let a := radix b
  let r := a*(X%2)+(b*Y+Z)
  have eq : code b X Y Z = 2*(a*(X/2))+r := by
    have hx : a*X = a*(2*(X/2)+X%2) := by rw [show 2*(X/2)+X%2=X by omega]
    unfold code r a at *
    rw [hx,Nat.mul_add]
    ac_rfl
  have cap : r < 2*(b*(2*b-1)) := by
    have h : b*(2*b-1)+b = b*(2*b) := by rw [← Nat.mul_succ]; congr 1; omega
    by_cases i : X%2 = 1
    · have le := Nat.mul_le_mul_left b (show Y+2 ≤ 2*b-1 by have := top i; omega)
      rw [Nat.mul_add,Nat.mul_two] at le
      unfold r a radix
      rw [i,Nat.mul_one]
      omega
    have le := Nat.mul_le_mul_left b (show Y+1 ≤ 2*b-1 by omega)
    rw [Nat.mul_succ] at le
    unfold r
    rw [show X%2=0 by omega,Nat.mul_zero]
    omega
  let y := r/2/b
  let z := r/2%b
  have hy : y < 2*b-1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    (by rw [Nat.mul_comm]; omega)
  have hz : z < b := Nat.mod_lt _ (by omega)
  obtain ⟨n,input⟩ := (exists_iff hb).mpr (show valid b (X/2) y z by unfold valid; omega)
  refine ⟨n,y,z,input,?_⟩
  have dec : b*y+z = r/2 := Nat.div_add_mod _ _
  change code b X Y Z = 2*(a*(X/2)+(b*y+z))
  rw [dec]
  omega

theorem limits (hb : 1 < b) (input : holds b n x y z) :
    b^4 ≤ n ∧ n < b^5 := by
  obtain ⟨_,_,_,_,ok,rfl,_⟩ := input
  exact ⟨leading ok,(bound hb ok.1).1⟩

theorem previous (hb : 1 < b) (input : holds b n x y z)
    (post : holds b (orbit b n (t+1)) X Y Z) :
    ∃ i j k, holds b (orbit b n t) i j k := by
  have low : b^4 ≤ orbit b n t := by
    clear post
    induction t with
    | zero => exact (limits hb input).1
    | succ t ih => rw [orbit]; omega
  have pos : 0 < orbit b n t := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low
  have high : orbit b n t < b^5 := by
    have := (limits hb post).2
    rw [orbit] at this
    omega
  obtain ⟨ds,ok,val,_⟩ := word_of hb pos
  have h : b^(ds.length-1) < b^5 := Nat.lt_of_le_of_lt (leading ok) (val ▸ high)
  have l : b^4 < b^ds.length := Nat.lt_of_le_of_lt (val ▸ low) (bound hb ok.1).1
  rw [Nat.pow_lt_pow_iff_right hb] at h l
  obtain ⟨a,c,e,f,g,rfl⟩ := split5 (by omega : ds.length = 5)
  exact ⟨_,_,_,a,c,f,g,ok,val,rfl,rfl⟩

theorem lift {p : Nat} (hb : 1 < b) (input : holds b n x y z)
    (post : holds b p X Y Z) (meet : visitsA b p) (eq : code b X Y Z = 2*code b x y z) :
    visitsA b n := by
  have next := (law hb input post meet).mpr eq
  obtain ⟨_,i,h⟩ := transfer hb post next meet
  exact ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (limits hb input).1, i+1,
    by rw [VanLandingham.shift,h]⟩

theorem recover_input (hb : 1 < b) (input : holds b n x y z) :
    x = (decode b (code b x y z)).1 ∧
    y = (decode b (code b x y z)).2.1 ∧ z = (decode b (code b x y z)).2.2 := by
  have ok := (exists_iff hb).mp ⟨_,input⟩
  obtain ⟨h1,h2,h3⟩ := recover hb ok.2.2.1 ok.2.2.2 x
  exact ⟨h1.symm,h2.symm,h3.symm⟩

theorem same_code (hb : 1 < b) (input : holds b n x y z) (post : holds b m X Y Z)
    (eq : code b X Y Z = code b x y z) : holds b n X Y Z := by
  obtain ⟨h1,h2,h3⟩ := recover_input hb post
  rw [eq] at h1 h2 h3
  obtain ⟨a,c,e⟩ := recover_input hb input
  rw [h1,h2,h3,← a,← c,← e]
  exact input

theorem size (hb : 1 < b) (input : holds b n x y z) (post : holds b m X Y Z)
    (eq : code b X Y Z = 2^t*code b x y z) : 2^t ≤ X := by
  have ok := (exists_iff hb).mp ⟨_,input⟩
  have good := (exists_iff hb).mp ⟨_,post⟩
  obtain ⟨low,pos⟩ := FiveCode.split hb good.2.2.1 good.2.2.2
  apply Nat.le_of_not_gt
  intro bad
  have le := Nat.mul_le_mul_left (radix b) bad
  rw [Nat.mul_succ,Nat.mul_comm (radix b) (2^t)] at le
  have le' := Nat.mul_le_mul_left (radix b) ok.1
  rw [Nat.mul_one] at le'
  have le'' := Nat.mul_le_mul_left (2^t) (show radix b ≤ code b x y z by unfold code; omega)
  rw [← eq] at le''
  unfold code at le''
  omega

theorem injective_word (hb : 1 < b) (input : holds b n x y z) (post : holds b n X Y Z) :
    code b X Y Z = code b x y z := by
  obtain ⟨_,_,_,_,ok,rfl,rfl,rfl⟩ := input
  obtain ⟨_,_,_,_,good,eq,rfl,rfl⟩ := post
  have same := same_word hb ok good eq
  simp at same
  grind

/-- One test for an arbitrary number of steps. Only the requested
output class needs to be known to enter A. -/
theorem iterate_iff (hb : 1 < b) (input : holds b n x y z)
    (post : holds b m X Y Z) (meet : visitsA b m) (t : Nat) :
    holds b (orbit b n t) X Y Z ↔ code b X Y Z = 2^t*code b x y z := by
  induction t generalizing m X Y Z with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,orbit]
    exact ⟨injective_word hb input,same_code hb input post⟩
  | succ t ih =>
    constructor
    · intro hit
      obtain ⟨i,j,k,h⟩ := previous hb input hit
      rw [orbit] at hit
      have eq := (law hb h post meet).mp hit
      have back := lift hb h post meet eq
      have almost := (ih h back).mp h
      rw [eq,almost,Nat.pow_succ]
      ac_rfl
    · intro eq
      have enough := size hb input post eq
      rw [Nat.pow_succ] at eq enough
      have nz := Nat.two_pow_pos t
      obtain ⟨p,j,l,h,step⟩ := half hb post meet (by omega)
        (by rw [eq,Nat.mul_right_comm]; omega)
      have back := lift hb h post meet step
      have next := (ih h back).mpr (by rw [Nat.mul_right_comm] at eq; omega)
      rw [orbit]
      exact (law hb next post meet).mpr step

/-- Exact maximum inverse depth within width five. -/
theorem depth_iff (hb : 1 < b) (post : holds b m X Y Z) (meet : visitsA b m) (t : Nat) :
    (∃ n x y z, holds b n x y z ∧ holds b (orbit b n t) X Y Z) ↔
      2^t ≤ X ∧ 2^t ∣ code b X Y Z := by
  constructor
  · rintro ⟨n,x,y,z,input,hit⟩
    have eq := (iterate_iff hb input post meet t).mp hit
    exact ⟨size hb input post eq,_,eq⟩
  · induction t generalizing m X Y Z with
    | zero =>
      intro _
      exact ⟨_,_,_,_,post,post⟩
    | succ t ih =>
      rw [Nat.pow_succ]
      rintro ⟨le,q,div⟩
      have nz := Nat.two_pow_pos t
      rw [Nat.mul_right_comm] at div
      obtain ⟨p,j,k,h,step⟩ := half hb post meet (by omega) (by omega)
      have back := lift hb h post meet step
      obtain ⟨n,x,y,z,input,next⟩ := ih h back ⟨by omega,q,by omega⟩
      refine ⟨_,_,_,_,input,?_⟩
      rw [orbit]
      exact (law hb next post meet).mpr step

#print axioms FiveDepth.no_gap
#print axioms FiveDepth.half
#print axioms FiveDepth.iterate_iff
#print axioms FiveDepth.depth_iff

end FiveDepth
