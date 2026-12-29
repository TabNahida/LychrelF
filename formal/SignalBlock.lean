import SignalBound

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}

/-- The canonical 53-step record advanced four places. -/
def block : List Int :=
  [10,1,10,1,10,1,1,10,1,10,1,10,1,1,10,1,
   10,1,1,1,10,1,1,1,10,1,10,1,10,1,1,10,
   1,1,10,10,10,1,1,1,1,10,10,10,1,1,1,10,
   10,1,1,1,1]

def cap : List Int → Int
  | [] => 37
  | 10::10::10::_ => 49
  | 10::10::_ => 43
  | 10::_ => 37
  | _ => 30

def checks : List Int → Bool
  | [] => true
  | d::w => decide ((d=1 ∨ d=10) ∧ 0≤cap (d::w) ∧ cap (d::w)≤49 ∧
      d*(10+cap w)≤(d+1)*cap (d::w)) && checks w

theorem checked (p : checks w = true) : Safe w (cap w) 37 := by
  induction w with
  | nil => exact .end' _ (by decide) (by decide)
  | cons d w ih =>
    rw [checks,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨⟨e,f,g,h⟩,r⟩ := p
    exact .step e f g h (ih r)

theorem block_safe : Safe block 37 37 := checked (w:=block) (by decide +kernel)

def factor : List Int → Int
  | [] => 1
  | d::w => if d=10 then 2*factor w else factor w

def suffixes : List Int → Bool
  | [] => true
  | _::w => decide (factor w ∣ H w) && suffixes w

theorem smooth (p : suffixes w = true) (x : Nat → Int) :
    factor w ∣ score w x := by
  induction w generalizing x with
  | nil => simp [factor]
  | cons d w ih =>
    rw [suffixes,Bool.and_eq_true,decide_eq_true_eq] at p
    have v : factor w ∣ H w*x 0 + score w (rest x) :=
      Int.dvd_add (Int.dvd_mul_of_dvd_left p.1) (ih p.2 (rest x))
    rw [score,factor]
    split
    · next e => rw [e]; exact Int.mul_dvd_mul (by decide) v
    exact Int.dvd_mul_of_dvd_right v

def C : Int := 2^21
def A : Int := 2^11*11^21
def B : Int := 5^21

theorem block_H : H block=C*A := by decide +kernel
theorem block_D : D block=C*B := by decide +kernel

theorem block_factor : factor block=C := by decide +kernel
theorem block_suffixes : suffixes block=true := by decide +kernel

theorem block_smooth (x : Nat → Int) : C ∣ score block x :=
  block_factor ▸ smooth block_suffixes x

theorem H_append (u v : List Int) : H (u++v)=H u*H v := by
  induction u <;> simp [*,H,Int.mul_assoc]

theorem D_append (u v : List Int) : D (u++v)=D u*D v := by
  induction u <;> simp [*,D,Int.mul_assoc]

def skip (n : Nat) (x : Nat → Int) (j : Nat) := x (j+n)

theorem score_append (u v : List Int) (x : Nat → Int) :
    score (u++v) x=H v*score u x+D u*score v (skip u.length x) := by
  induction u generalizing x with
  | nil => simp [score,D,show skip 0 x=x from rfl]
  | cons d u ih =>
    have e : skip u.length (rest x)=skip (d::u).length x := by
      funext j; simp [skip,rest,Nat.add_assoc]
    rw [List.cons_append,score,H_append,ih,e,score,D]
    grind

def rounds : Nat → List Int
  | 0 => []
  | n+1 => block ++ rounds n

def N (n : Nat) : Int := A^n-B^n

theorem len (n : Nat) : (rounds n).length=53*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds,List.length_append,ih,show block.length=53 from rfl]; omega

theorem safe (n : Nat) : Safe (rounds n) 37 37 := by
  induction n with
  | zero => exact .end' _ (by decide) (by decide)
  | succ n ih => exact block_safe.append ih

theorem gain (p : 0<n) : 10∈rounds n := by
  cases n with
  | zero => omega
  | succ => exact List.mem_append_left _ List.mem_cons_self

theorem height (n : Nat) : H (rounds n) = C^n*A^n := by
  induction n with
  | zero => simp [rounds,H]
  | succ n ih =>
    rw [rounds,H_append,block_H,ih,Int.pow_succ,Int.pow_succ]; grind

theorem depth (n : Nat) : D (rounds n) = C^n*B^n := by
  induction n with
  | zero => simp [rounds,D]
  | succ n ih =>
    rw [rounds,D_append,block_D,ih,Int.pow_succ,Int.pow_succ]; grind

theorem det (n : Nat) : H (rounds n)-D (rounds n)=C^n*N n := by
  rw [height,depth,N,Int.mul_sub]

theorem smooth_rounds (n : Nat) (x : Nat → Int) : C^n ∣ score (rounds n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [rounds,score_append,Int.pow_succ,height,block_D]
    apply Int.dvd_add
    · exact Int.mul_dvd_mul (by simp) (block_smooth x)
    rw [Int.mul_comm (C^n)]
    exact Int.mul_dvd_mul (by simp) (ih _)

theorem odd (p : 0<n) : N n%2=1 := by
  have i (k : Nat) : B^k%2=1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Int.pow_succ,Int.mul_emod,ih,show B%2=1 by decide]; decide
  cases n with
  | zero => omega
  | succ n =>
    rw [N,Int.sub_emod,i,Int.pow_succ,Int.mul_emod,show A%2=0 by decide]
    omega

theorem coprime_two (p : a%2=1) (z : 2^n ∣ a*b) : 2^n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,e⟩ := z
    rw [Int.pow_succ,Int.mul_right_comm] at e
    have m : (a*b)%2=0 := by omega
    rw [Int.mul_emod,p] at m
    have b2 : b=2*(b/2) := by omega
    have e2 : a*(b/2)=2^n*k := by
      rw [b2,Int.mul_left_comm] at e
      omega
    obtain ⟨t,f⟩ := ih (b:=b/2) ⟨k,e2⟩
    exact ⟨t,by rw [b2,f,Int.pow_succ,Int.mul_right_comm]; omega⟩

/-- Testing just the odd part of the determinant suffices at these gates. -/
theorem criterion (p : 0<n) (v : Small (rounds n) x)
    (o : N n ∣ score (rounds n) x) : Silent (rounds n) x := by
  apply integral_criterion (safe n) v (gain p)
  obtain ⟨t,g⟩ := o
  have y := smooth_rounds n x
  rw [g,C,← Int.pow_mul] at y
  obtain ⟨k,e⟩ := coprime_two (odd p) y
  rw [det,C,← Int.pow_mul,g,e]
  exact ⟨k,by grind⟩

end DecimalSignal
