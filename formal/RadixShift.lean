import PowerBases

/-! Long stretches of exact multiplication by the base on strict
Lychrel trajectories. The two runs may have unequal lengths. -/
namespace RadixShift
open Coded Ordinary PowerBases
variable {b t r : Nat}
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def run (b k : Nat) := List.replicate k (b-1)

theorem readAppend (b : Nat) (l r : List Nat) :
    PowerBases.read b (l ++ r) = PowerBases.read b l * b^r.length + PowerBases.read b r := by
  induction l with
  | nil => simp [PowerBases.read]
  | cons x xs ih =>
    rw [List.cons_append,PowerBases.read,PowerBases.read,ih,List.length_append,Nat.pow_add]
    grind -verbose

theorem readRun (hb : 1 < b) (k : Nat) :
    PowerBases.read b (run b k) = b^k-1 := by
  induction k with
  | zero => simp [run,PowerBases.read]
  | succ k ih =>
    rw [show run b (k+1) = (b-1)::run b k from List.replicate_succ,
      PowerBases.read,ih,show (run b k).length = k by simp [run], Nat.pow_succ',Nat.sub_mul,Nat.one_mul]
    have := Nat.pow_pos (n:=k) (by omega : 0 < b)
    have := Nat.mul_le_mul_right (b^k) hb
    omega

def base (b k : Nat) : Frame :=
  ⟨[1,0],[b-1,b-1] ++ run b k ++ [b-2,b-1],[0,0],true⟩

def stage (b k t : Nat) : Frame :=
  ⟨[t,t],[b-t,b-1-t] ++ run b k ++ [b-1-t,b-1-t],[t-1,t],false⟩

theorem baseOk (hb : 1 < b) (k : Nat) : (base b k).ok b := by
  simp [Frame.ok,base,run,allowed,PowerBases.read]
  grind -verbose

theorem stageOk (ht : 0 < t) (lt : t < b) (k : Nat) : (stage b k t).ok b := by
  simp [Frame.ok,stage,run,allowed,PowerBases.read]
  grind -verbose

theorem size (b k : Nat) : (run b k).length = k := by simp [run]
theorem symmRun (b k : Nat) : (run b k).reverse = run b k := by simp [run]

local macro "calc_run" h:term : tactic =>
  `(tactic| (simp [base,stage,Frame.calc,Frame.turn,Frame.run,PowerBases.read,readAppend,
                  readRun $h, size,symmRun,Nat.pow_add]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul]
             grind -verbose))

theorem beginStep (hb : 1 < b) (k : Nat) : edge b (base b k) (stage b k 1) := by
  intro u
  have pos := Nat.pow_pos (n:=k) (by omega : 0 < b)
  calc_run hb

theorem doubleStep (ht : 0 < t) (small : 2*t < b) (k : Nat) :
    edge b (stage b k t) (stage b k (2*t)) := by
  intro u
  have hb : 1 < b := by omega
  have pos := Nat.pow_pos (n:=k) (by omega : 0 < b)
  calc_run hb

theorem lastStep (ht : 0 < t) (eq : b = 2*t) (k : Nat) (u : Nat) :
    (stage b k t).calc b u + (stage b k t).turn.calc b u = b*(base b k).calc b u := by
  subst b
  have hb : 1 < 2*t := by omega
  have pos := Nat.pow_pos (n:=k) (by omega : 0 < 2*t)
  calc_run hb

theorem slide (hb : 1 < b) (j k : Nat) :
    b*(base b (k+1)).num b j = (base b k).num b (j+1) := by
  have pos (i : Nat) := Nat.pow_pos (n:=i) (by omega : 0 < b)
  have p := pos k
  have q := pos j
  have w := Nat.mul_pos p (show 0 < b by omega)
  have z := Nat.mul_pos q (show 0 < b by omega)
  simp [Frame.num,base,Frame.calc,Frame.run,Frame.turn,PowerBases.read,readAppend,
    readRun hb,size,Nat.pow_succ]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  repeat rw [Int.ofNat_sub (by omega)]
  try simp only [Int.natCast_mul]
  grind -verbose

theorem reset (hb : 1 < b) (j : Nat) :
    b*(base b 0).num b j = (a b).num b (j+1) := by
  have p := Nat.pow_pos (n:=j) (by omega : 0 < b)
  have z := Nat.mul_pos p (show 0 < b by omega)
  simp [Frame.num,base,a,run,Frame.calc,Frame.run,Frame.turn,PowerBases.read,Nat.pow_succ]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul]
  repeat rw [Int.ofNat_sub (by omega)]
  try simp only [Int.natCast_mul]
  grind -verbose

theorem gap (hb : 1 < b) (j : Nat) :
    (d b).num b j = b*(a b).num b j + (b^2-1)*b^(j+2) := by
  have p := Nat.pow_pos (n:=j) (by omega : 0 < b)
  have w := Nat.pow_pos (n:=2) (by omega : 0 < b)
  simp [Frame.num,d,a,Frame.calc,Frame.run,Frame.turn,PowerBases.read,Nat.pow_add]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  repeat rw [Int.ofNat_sub (by omega)]
  try simp only [Int.natCast_add, Int.natCast_mul]
  grind -verbose

variable {hb : 1 < b}

theorem sweep (ht : 0 < t) (eq : b = 2*(t*2^r)) (j k : Nat) :
    segment hb ((stage b k t).num b j) (r+1) (b*(base b k).num b j) := by
  induction r generalizing t with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at eq
    exact one (stageOk ht (by omega) k) j (lastStep ht eq k (b^j-1))
  | succ r ih =>
    have scale : t*2^(r+1) = 2*t*2^r := by rw [Nat.pow_succ]; ac_rfl
    rw [scale] at eq
    have high := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos r)
    have lt : 2*t < b := by omega
    rw [Nat.add_comm (r+1) 1]
    exact (step (stageOk ht (by omega) k) (doubleStep ht lt k) j).join (ih (by omega) eq)

theorem block (eq : b = 2^(r+1)) (j k : Nat) :
    segment hb ((base b k).num b j) (r+2) (b*(base b k).num b j) := by
  have path := sweep (hb:=hb) (t:=1) (r:=r) (by decide)
    (by rw [eq,Nat.pow_succ',Nat.one_mul]) j k
  rw [show r+2 = 1+(r+1) by omega]
  exact (step (baseOk hb k) (beginStep hb k) j).join path

theorem route (eq : b = 2^(r+1)) (j k : Nat) :
    segment hb ((base b k).num b j) ((r+2)*(k+1)) ((a b).num b (j+k+1)) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.mul_one,Nat.add_zero,← reset hb]
    exact block eq j 0
  | succ k ih =>
    have f := block (hb:=hb) eq j (k+1)
    rw [slide hb] at f
    rw [Nat.mul_succ, Nat.add_comm _ (r+2),show j+(k+1)+1 = j+1+k+1 by omega]
    exact f.join (ih (j+1))

theorem safe (eq : b = 2^(r+1)) (j k : Nat) :
    Lychrel hb ((base b k).num b j) :=
  lift_segment (route eq j k) (family eq _)

theorem stageSafe (eq : b = 2^(r+1)) (j k : Nat) :
    Lychrel hb ((stage b k 1).num b j) := by
  have ok := safe (hb:=hb) eq j k
  have first := (step (hb:=hb) (baseOk hb k) (beginStep hb k) j).1
  rw [← first]
  obtain ⟨pos,avoid⟩ := ok
  exact ⟨by rw [iterate,iterate,add]; omega, fun i => by rw [← iterate_sum]; exact avoid _⟩

theorem exactShifts (hb : 1 < b) (eq : b = 2^(r+1)) (j k : Nat) :
    let x := (base b k).num b j
    Lychrel hb x ∧ width b x = 8+2*j+k ∧
    (∀ i, i ≤ k+1 → orbit b x ((r+2)*i) = b^i*x) ∧
    orbit b x ((r+2)*(k+2)) = b^(k+2)*x + (b^2-1)*b^(j+k+3) := by
  intro x
  have serial (i : Nat) (small : i ≤ k+1) :
      iterate hb x ((r+2)*i) = b^i*x := by
    induction k generalizing i j with
    | zero =>
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · simp [iterate]
      · simpa using (block (hb:=hb) eq j 0).1
    | succ k ih =>
      cases i with
      | zero => simp [iterate]
      | succ i =>
        have first := (block (hb:=hb) eq j (k+1)).1
        rw [slide hb] at first
        rw [Nat.mul_succ,Nat.add_comm _ (r+2),iterate_sum]
        unfold x
        rw [first,ih (j+1) i (by omega),← slide hb,Nat.pow_succ,Nat.mul_assoc]
  refine ⟨safe eq j k,?_,?_,?_⟩
  · have len := (actual hb (baseOk hb k) j).2.2.2
    unfold x
    rw [len]
    simp [base,size]
    omega
  · intro i le
    rw [orbit_eq hb]
    exact serial i le
  · have join := (route (hb:=hb) eq j k).1
    have u := halves (hb:=hb) eq (j+k+1)
    have aeq := (serial (k+1) (by omega)).symm.trans join
    rw [orbit_eq hb,Nat.mul_succ,iterate_sum,show iterate hb x ((r+2)*(k+1)) = _ from join,
      (u.1.join u.2.1).1,gap hb,← aeq,← Nat.mul_assoc b (b^(k+1)) x,← Nat.pow_succ']

#print axioms exactShifts
#print axioms stageSafe
end RadixShift
