import FiveChains

/-!
An injective integer coordinate that doubles on every five-to-five
step of a trajectory entering A. Its inverse needs one halving and
a range check. All five-digit states here use the actual center digit.
-/
namespace FiveCode
open Ordinary PowerBases PowerAncestors EvenEntrance FiveChains
variable {b n u v w p q a c e f g x y z X Y Z t : Nat}

def radix (b : Nat) := b*(2*b)-1
def code (b x y z : Nat) := radix b*x + (b*y+z)

def holds (b n x y z : Nat) :=
  ∃ u v p q, canonical b [u,v,z,p,q] ∧ n = read b [u,v,z,p,q] ∧ u+q=x ∧ v+p=y

theorem split (hb : 1 < b) (hy : y < 2*b-1) (hz : z < b) :
    b*y+z < radix b ∧ 0 < radix b := by
  have le := Nat.mul_le_mul_left b (show y+2 ≤ 2*b by omega)
  rw [Nat.mul_add] at le
  unfold radix
  omega


theorem recover (hb : 1 < b) (hy : y < 2*b-1) (hz : z < b) (x : Nat) :
    let t := code b x y z
    t / radix b = x ∧ t % radix b / b = y ∧ t % radix b % b = z := by
  obtain ⟨low,pos⟩ := split hb hy hz
  have bp : 0 < b := by omega
  simp only [code,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt hz]
  rw [Nat.mul_comm (radix b),Nat.mul_comm b y]
  simp [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.add_mul_div_right _ _ bp,
    Nat.div_eq_of_lt hz,Nat.div_eq_of_lt (show z+y*b < radix b by rw [Nat.add_comm,Nat.mul_comm]; exact low)]

theorem even_center (hb : 1 < b) (even : b%2 = 0) (ok : canonical b [a,c,e,f,g])
    (meet : visitsA b (read b [a,c,e,f,g])) : e+1=b ∧ (a+g)+(c+f)+2=2*b := by
  obtain ⟨pos,t,hit⟩ := meet
  have row := (even_ancestors hb even pos t).mp (hit.trans (start_value b))
  match t with
  | 0 =>
    have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
    have bad := same_word hb ok valid row
    simp [start] at bad
  | 1 =>
    obtain ⟨_,_,_,_,_,_,valid,eq,_⟩ := row
    have bad := same_word hb ok valid eq
    simp at bad
  | _+2 =>
    obtain ⟨_,_,_,_,_,_,valid,eq,_,_⟩ := row
    have same := same_word hb ok valid eq
    simp [five] at same
    omega

theorem balanced_carries (hb : 1 < b) (ok : canonical b [a,c,e,f,g])
    (meet : visitsA b (read b [a,c,e,f,g]))
    (pos : 0 < x) (step : same b x y z (a+g) (c+f) e) :
    ∃ j k, j ≤ 1 ∧ k ≤ 1 ∧ a+g=2*x+j ∧ c+f+2*b*j=2*y+k ∧ e+b*k=2*z+j := by
  obtain ⟨j,k,l,hj,hk,hl,hx,hy,hz,jb,lb⟩ := step
  by_cases eq : l=j
  · subst l
    rw [show b*(j+j)=2*b*j by grind] at hy
    exact ⟨j,k,hj,hk,hx,hy,hz⟩
  have carries : j=0 ∧ l=1 ∧ k=1 := by omega
  rw [carries.1,carries.2.1] at hy
  rw [carries.2.2,Nat.mul_one] at hz
  by_cases even : b%2=0
  · have := even_center hb even ok meet
    omega
  obtain ⟨_,t,hit⟩ := meet
  have bad := (all_odd hb (by omega : b=2*(b/2)+1) ok hit).2.2 (by omega)
  omega

theorem double (hb : 1 < b) (input : canonical b [u,v,w,p,q])
    (output : canonical b [a,c,e,f,g]) (meet : visitsA b (read b [a,c,e,f,g]))
    (eq : read b [u,v,w,p,q]+rev b (read b [u,v,w,p,q]) = read b [a,c,e,f,g]) :
    code b (a+g) (c+f) e = 2*code b (u+q) (v+p) w := by
  have pos : 0 < u := input.2
  obtain ⟨j,k,_,_,hx,hy,hz⟩ := balanced_carries hb output meet (by omega)
    (step_five hb input output eq).1
  have bound : 0 < b*(2*b) := Nat.mul_pos (by omega) (by omega)
  have d : radix b+1 = b*(2*b) := Nat.sub_add_cancel bound
  unfold code
  grind

theorem unpack {r R s : Nat} (lr : r < s) (lR : R < s)
    (double : s*X+R = 2*(s*x+r)) :
    ∃ j : Nat, j ≤ 1 ∧ X=2*x+j ∧ R+s*j=2*r := by
  have low : 2*x ≤ X := by
    apply Nat.le_of_not_gt
    intro lt
    have bound := Nat.mul_le_mul_left s lt
    rw [Nat.mul_succ,show s*(2*x)=2*(s*x) by ac_rfl] at bound
    omega
  have high : X < 2*x+2 := by
    apply Nat.lt_of_not_le
    intro le
    have bound := Nat.mul_le_mul_left s le
    rw [Nat.mul_add,show s*(2*x)=2*(s*x) by ac_rfl] at bound
    omega
  refine ⟨X-2*x,by omega,by omega,?_⟩
  rw [Nat.mul_sub,show s*(2*x)=2*(s*x) by ac_rfl]
  have mul := Nat.mul_le_mul_left s low
  rw [show s*(2*x)=2*(s*x) by ac_rfl] at mul
  omega

theorem carries (hb : 1 < b) (hy : y < 2*b-1) (hz : z < b)
    (hY : Y < 2*b-1) (hZ : Z < b) (eq : code b X Y Z = 2*code b x y z) :
    ∃ j k, j ≤ 1 ∧ k ≤ 1 ∧ X=2*x+j ∧ Y+2*b*j=2*y+k ∧ Z+b*k=2*z+j := by
  obtain ⟨j,hj,hx,r⟩ := unpack (split hb hy hz).1 (split hb hY hZ).1 eq
  have div : b*(Y+2*b*j)+Z=b*(2*y)+(2*z+j) := by
    have bound : 0 < b*(2*b) := Nat.mul_pos (by omega) (by omega)
    have d : radix b+1=b*(2*b) := Nat.sub_add_cancel bound
    grind
  have low : 2*y ≤ Y+2*b*j := by
    apply Nat.le_of_not_gt
    intro lt
    have bound := Nat.mul_le_mul_left b lt
    rw [Nat.mul_succ] at bound
    omega
  have high : Y+2*b*j < 2*y+2 := by
    apply Nat.lt_of_not_le
    intro le
    have bound := Nat.mul_le_mul_left b le
    rw [Nat.mul_add b (2*y)] at bound
    omega
  refine ⟨j,Y+2*b*j-2*y,hj,by omega,hx,by omega,?_⟩
  rw [Nat.mul_sub]
  have mul := Nat.mul_le_mul_left b low
  omega

/-- Conversely, any canonical five-digit splitting of the halved
coordinate adds to a word in the prescribed output class. -/
theorem realize (hb : 1 < b) (input : canonical b [u,v,w,p,q])
    (hX : X < 2*b-1) (hY : Y < 2*b-1) (hZ : Z < b)
    (eq : code b X Y Z = 2*code b (u+q) (v+p) w) :
    holds b (read b [u,v,w,p,q] + rev b (read b [u,v,w,p,q])) X Y Z := by
  have bounds := input
  simp [canonical,allowed] at bounds
  obtain ⟨j,k,hj,hk,hx,hy,hz⟩ := carries hb (by omega) (by omega) hY hZ eq
  rw [show 2*b*j = 2*(b*j) by ac_rfl] at hy
  have lim : b*j ≤ v+p := by omega
  let ds := [u+q+j,v+p+k-b*j,Z,v+p-b*j,u+q]
  have ok : canonical b ds := by simp [ds,canonical,allowed]; omega
  refine ⟨_,_,_,_,ok,?_,by omega,by omega⟩
  rw [reverse hb input]
  change _ = read b ds
  unfold ds
  have a1 := Nat.sub_add_cancel lim
  have a2 := Nat.sub_add_cancel (by omega : b*j ≤ v+p+k)
  simp [PowerBases.read]
  grind

theorem value (hb : 1 < b) (h : holds b n x y z) :
    n + rev b n = x*(b^4+1)+y*(b^3+b)+2*z*b^2 := by
  obtain ⟨_,_,_,_,ok,rfl,rfl,rfl⟩ := h
  rw [reverse hb ok]
  simp [PowerBases.read]
  grind

theorem transfer {m : Nat} (hb : 1 < b)
    (old : holds b n x y z) (new : holds b m x y z)
    (meet : visitsA b n) : visitsA b m := by
  have same := (value hb old).trans (value hb new).symm
  obtain ⟨_,_,_,_,ok,rfl,_⟩ := old
  obtain ⟨_,_,_,_,valid,rfl,_⟩ := new
  obtain ⟨_,t,hit⟩ := meet
  cases t with
  | zero =>
    have target : canonical b (start b) := by simp [canonical,allowed,start]; omega
    have bad := same_word hb ok target hit
    simp [start] at bad
  | succ t =>
    refine ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading valid),t+1,?_⟩
    rw [VanLandingham.shift,same,← VanLandingham.shift] at hit
    exact hit

/-- The prescribed output is a class known to reach A. The actual
output may be a different splitting of the same two sums. -/
theorem law {m : Nat} (hb : 1 < b) (input : holds b n x y z) (post : holds b m X Y Z)
    (meet : visitsA b m) :
    holds b (n+rev b n) X Y Z ↔ code b X Y Z = 2*code b x y z := by
  constructor
  · intro next
    have passes := transfer hb post next meet
    obtain ⟨_,_,_,_,ok,rfl,rfl,rfl⟩ := input
    obtain ⟨_,_,_,_,valid,eq,rfl,rfl⟩ := next
    rw [eq] at passes
    exact double hb ok valid passes eq
  · obtain ⟨_,_,_,_,ok,rfl,rfl,rfl⟩ := input
    obtain ⟨_,_,_,_,valid,rfl,rfl,rfl⟩ := post
    simp [canonical,allowed] at valid
    exact realize hb ok (by omega) (by omega) (by omega)

def valid (b x y z : Nat) : Prop :=
  0 < x ∧ x < 2*b-1 ∧ y < 2*b-1 ∧ z < b

theorem exists_iff (hb : 1 < b) : (∃ n, holds b n x y z) ↔ valid b x y z := by
  constructor
  · rintro ⟨n,u,v,p,q,ok,_,rfl,rfl⟩
    simp [canonical,allowed] at ok
    unfold valid
    omega
  · intro h
    let u := min x (b-1)
    let v := min y (b-1)
    unfold valid at h
    exact ⟨_,u,v,y-v,x-u,by simp [canonical,allowed,u,v]; omega,rfl,by omega,by omega⟩

def decode (b r : Nat) :=
  (r / radix b, r % radix b / b, r % radix b % b)

theorem roundtrip (_hb : 1 < b) (r : Nat) :
    let (x,y,z) := decode b r
    code b x y z = r := by
  simp only [decode,code,Nat.div_add_mod]

/-- Exact existence criterion for the preceding five-digit class. -/
theorem predecessor {m : Nat} (hb : 1 < b) (post : holds b m X Y Z) (meet : visitsA b m) :
    let r := code b X Y Z
    let (x,y,z) := decode b (r/2)
    (∃ n u v w, holds b n u v w ∧ holds b (n+rev b n) X Y Z) ↔
    r%2=0 ∧ valid b x y z := by
  let r := code b X Y Z
  constructor
  · rintro ⟨n,u,v,w,h,yes⟩
    have eq : r=2*code b u v w := (law hb h post meet).mp yes
    have ok : valid b u v w := (exists_iff hb).mp ⟨n,h⟩
    obtain ⟨e1,e2,e3⟩ := recover hb ok.2.2.1 ok.2.2.2 u
    have half : code b X Y Z / 2 = code b u v w := by unfold r at eq; omega
    rw [half,e1,e2,e3]
    exact ⟨by unfold r at eq; omega,ok⟩
  · intro h
    obtain ⟨even,good⟩ := h
    obtain ⟨n,input⟩ := (exists_iff hb).mpr good
    refine ⟨n,_,_,_,input,(law hb input post meet).mpr ?_⟩
    have check := roundtrip hb (code b X Y Z / 2)
    dsimp only [decode] at check ⊢
    omega

#print axioms FiveCode.recover
#print axioms FiveCode.balanced_carries
#print axioms FiveCode.double
#print axioms FiveCode.realize
#print axioms FiveCode.law
#print axioms FiveCode.predecessor

end FiveCode
