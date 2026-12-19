import RunCertificate

/-!
A uniform family for all bases b = 2^(r+1), including a five-digit
entrance. The two variable runs have length n. The notation A n here
corresponds to A_(n+1) in the elementary description.
-/
namespace PowerBases
open Coded Ordinary

variable {b h t r : Nat}

def read (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x*b^xs.length + read b xs

def allowed (b : Nat) (xs : List Nat) := ∀ d ∈ xs, d < b

def asWord (hb : 1 < b) (xs : List Nat) : Word b :=
  xs.map fun x => ⟨x%b, Nat.mod_lt x (by omega)⟩

theorem decode_word (hb : 1 < b) {ds : List Nat} (valid : allowed b ds) :
    (asWord hb ds).map Fin.val = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := valid d (by simp)
    have tail := ih (fun _ m => valid _ (List.mem_cons_of_mem _ m))
    simp only [asWord,List.map_cons,Nat.mod_eq_of_lt hd] at tail ⊢
    rw [tail]

theorem leading_word (hb : 1 < b) {xs : List Nat} (valid : allowed b xs)
    (head : 0 < xs.head?.getD 0) : 0 < lead (asWord hb xs) := by
  cases xs with
  | nil => simp at head
  | cons a xs =>
    have h := valid a (by simp)
    simpa [lead,asWord,Nat.mod_eq_of_lt h] using head

theorem read_word (hb : 1 < b) {xs : List Nat} (ok : allowed b xs) :
    value (asWord hb xs) = read b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : x < b := ok _ (by simp)
    have eq := ih (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))
    let a : Fin b := ⟨x%b, Nat.mod_lt _ (by omega)⟩
    change value ([a] ++ asWord hb xs) = _
    rw [value_append,eq,show value [a] = x by simp [value,fromLow,a,Nat.mod_eq_of_lt h],
        read,show (asWord hb xs).length = xs.length by simp [asWord]]

theorem read_reverse (hb : 1 < b) {xs : List Nat} (ok : allowed b xs) :
    value (asWord hb xs).reverse = read b xs.reverse := by
  have h : allowed b xs.reverse := by simpa [allowed] using ok
  simpa [asWord] using read_word hb h

/-- The first run is maximal and the second zero when high is true.
The complementary case has the runs interchanged. -/
structure Frame where
  x : List Nat
  z : List Nat
  y : List Nat
  high : Bool

def Frame.ok (f : Frame) (b : Nat) :=
  allowed b f.x ∧ allowed b f.z ∧ allowed b f.y ∧
  0 < (f.x.head?).getD 0 ∧ f.x.length = f.y.length ∧ read b f.x ≠ read b f.y.reverse

def Frame.run (f : Frame) (q : Nat) := if f.high then q else 0

def Frame.turn (f : Frame) : Frame := ⟨f.y.reverse,f.z.reverse,f.x.reverse,!f.high⟩

def Frame.calc (f : Frame) (b q : Nat) :=
  (((read b f.x*(q+1)+f.run q)*b^f.z.length+read b f.z)*(q+1)+f.turn.run q)
    *b^f.y.length+read b f.y

def Frame.num (f : Frame) (b n : Nat) := f.calc b (b^n-1)

def digit (hb : 1 < b) (v : Bool) : Fin b := ⟨if v then b-1 else 0,by split <;> omega⟩

theorem repeated (hb : 1 < b) (v : Bool) (n : Nat) :
    value (List.replicate n (digit hb v)) = if v then b^n-1 else 0 := by
  have eq := RunCertificate.rep_value hb n (digit hb v)
  apply Nat.mul_left_cancel (show 0 < b-1 by omega)
  cases v <;> simpa [digit] using eq

def Frame.word (f : Frame) (hb : 1 < b) (n : Nat) :=
  RunCertificate.word (asWord hb f.x) (asWord hb f.z) (asWord hb f.y)
    (digit hb f.high) (digit hb (!f.high)) n

theorem evaluate (hb : 1 < b) {f : Frame} (x : allowed b f.x)
    (z : allowed b f.z) (y : allowed b f.y) (n : Nat) :
    value (f.word hb n) = f.num b n := by
  have eq : b^n-1+1 = b^n := Nat.sub_add_cancel (Nat.pow_pos (by omega))
  simp only [Frame.word,RunCertificate.word,value_append,read_word hb x,read_word hb y,
             read_word hb z,repeated,List.length_replicate,Frame.num,Frame.calc,
             Frame.run,Frame.turn,eq, show (asWord hb f.y).length = f.y.length by simp [asWord],
             show (asWord hb f.z).length = f.z.length by simp [asWord]]
  rfl

theorem actual (hb : 1 < b) {f : Frame} (ok : f.ok b) (n : Nat) :
    0 < f.num b n ∧ f.num b n ≠ rev b (f.num b n) ∧
    rev b (f.num b n) = f.turn.num b n ∧
    width b (f.num b n) = f.x.length + f.z.length + f.y.length + 2*n := by
  obtain ⟨x,z,y,leadx,len,diff⟩ := ok
  have leadW := leading_word hb x leadx
  have first : 0 < lead (f.word hb n) :=
    lead_append _ _ (lead_append _ _ (lead_append _ _ (lead_append _ _ leadW)))
  have wide : (f.word hb n).length = f.x.length + f.z.length + f.y.length + 2*n := by
    simp only [Frame.word,RunCertificate.word,List.length_append,List.length_replicate,
               asWord,List.length_map]
    omega
  have revW : (f.word hb n).reverse = f.turn.word hb n := by
    simp [Frame.word,RunCertificate.reverse_word,Frame.turn,asWord]
  obtain ⟨lower,digs⟩ := correct hb _ first
  have back : value (f.turn.word hb n) = f.turn.num b n := by
    apply evaluate
    · simpa [Frame.turn,allowed] using y
    · simpa [Frame.turn,allowed] using z
    · simpa [Frame.turn,allowed] using x
  rw [← evaluate hb x z y n,reversal hb,digs,revW,back,width_eq hb,digs,List.length_reverse,wide]
  refine ⟨?_,?_,rfl,rfl⟩
  · have : 0 < f.x.length := by
      cases he : f.x
      · simp [he] at leadx
      · simp
    omega
  · intro eq
    rw [← back, ← revW] at eq
    have same : f.word hb n = (f.word hb n).reverse := by
      have pal := (palindrome hb (value (f.word hb n))).mp (by rw [reversal hb,digs,eq])
      simpa only [digs,List.reverse_reverse] using pal.symm
    rw [revW] at same
    simp only [Frame.word,Frame.turn,RunCertificate.word,List.append_assoc] at same
    have h : asWord hb f.x = asWord hb f.y.reverse :=
      List.append_inj_left same (by simp [asWord,len])
    apply diff
    rw [← read_word hb x,h, read_word hb (xs:=f.y.reverse) (by simpa [allowed] using y)]

def a (b : Nat) : Frame := ⟨[1,0],[b-1,b-2,b-1],[0,0],true⟩
def d (b : Nat) : Frame := ⟨[1,0],[b-1,b-1,b-2,b-1],[0,0],true⟩
def p (b t : Nat) : Frame := ⟨[t,t],[b-t,b-1-2*t,b-1-t],[t-1,t],false⟩
def half (b h : Nat) : Frame := ⟨[h,h],[h-1,b-1,h-1],[h-1,h],false⟩
def q (b t : Nat) : Frame := ⟨[t,t],[b-t,b-1-t,b-1-t,b-1-t],[t-1,t],false⟩

theorem a_ok (hb : 1 < b) : (a b).ok b := by
  simp [a,Frame.ok,allowed,read]
  omega

theorem d_ok (hb : 1 < b) : (d b).ok b := by
  simp [d,Frame.ok,allowed,read]
  omega

theorem p_ok (ht : 0 < t) (lt : 2*t < b) : (p b t).ok b := by
  simp [p,Frame.ok,allowed,read]
  omega

theorem h_ok (ht : 0 < h) (eq : b = 2*h) : (half b h).ok b := by
  simp [half,Frame.ok,allowed,read]
  omega

theorem q_ok (ht : 0 < t) (lt : t < b) : (q b t).ok b := by
  simp [q,Frame.ok,allowed,read]
  omega

def edge (b : Nat) (f g : Frame) : Prop :=
  ∀ u, f.calc b u + f.turn.calc b u = g.calc b u

local macro "poly_close" : tactic =>
  `(tactic| (apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul]
             grind))

theorem a_p (hb : 2 < b) : edge b (a b) (p b 1) := by
  intro u
  simp [a,p,Frame.calc,Frame.turn,Frame.run,read]
  poly_close

theorem p_p (ht : 0 < t) (hb : 4*t < b) : edge b (p b t) (p b (2*t)) := by
  intro u
  simp [p,Frame.calc,Frame.turn,Frame.run,read]
  poly_close

theorem p_h (ht : 0 < t) (hb : b = 4*t) : edge b (p b t) (half b (2*t)) := by
  subst b
  intro u
  simp [p,half,Frame.calc,Frame.turn,Frame.run,read]
  poly_close

theorem a_h : edge 2 (a 2) (half 2 1) := by
  intro u
  simp [a,half,Frame.calc,Frame.turn,Frame.run,read]
  grind

theorem h_d (ht : 0 < h) (hb : b = 2*h) : edge b (half b h) (d b) := by
  subst b
  intro u
  simp [half,d,Frame.calc,Frame.turn,Frame.run,read]
  poly_close

theorem d_q (hb : 1 < b) : edge b (d b) (q b 1) := by
  intro u
  simp [d,q,Frame.calc,Frame.turn,Frame.run,read]
  poly_close

theorem q_q (ht : 0 < t) (hb : 2*t < b) : edge b (q b t) (q b (2*t)) := by
  intro u
  simp [q,Frame.calc,Frame.turn,Frame.run,read]
  poly_close

theorem q_a (ht : 0 < h) (hb : b = 2*h) (u : Nat) :
    (q b h).calc b u + (q b h).turn.calc b u = (a b).calc b ((u+1)*b-1) := by
  have pos := Nat.mul_pos (show 0 < u+1 by omega) (show 0 < b by omega)
  subst b
  simp [q,a,Frame.calc,Frame.turn,Frame.run,read]
  poly_close

/-- A prefix avoiding palindromes, including the input and excluding the
output. Segments may be concatenated. -/
def segment (hb : 1 < b) (x steps y : Nat) : Prop :=
  iterate hb x steps = y ∧ ∀ i, i < steps →
    let v := iterate hb x i
    v ≠ rev b v

variable {hb : 1 < b} {x y z i j : Nat}

theorem segment.join (left : segment hb x i y) (right : segment hb y j z) :
    segment hb x (i+j) z := by
  constructor
  · rw [iterate_sum,left.1,right.1]
  · intro v hv
    by_cases small : v < i
    · exact left.2 v small
    · have same : iterate hb x v = iterate hb y (v-i) := by
        rw [← left.1,← iterate_sum,Nat.add_sub_of_le (by omega)]
      rw [same]
      exact right.2 (v-i) (by omega)

theorem one {f : Frame} (ok : f.ok b) (n : Nat)
    (sum : f.num b n + f.turn.num b n = x) : segment hb (f.num b n) 1 x := by
  have h := actual hb ok n
  constructor
  · change add hb (f.num b n) = x
    rw [add,← reversal hb,h.2.2.1,sum]
  · intro t lt
    rw [show t = 0 by omega]
    exact h.2.1

theorem step {f g : Frame} (ok : f.ok b) (link : edge b f g) (n : Nat) :
    segment hb (f.num b n) 1 (g.num b n) := one ok _ (link _)

def pre (b t : Nat) := if 2*t < b then p b t else half b t

theorem climb (ht : 0 < t) (eq : b = 2*(t*2^r)) (n : Nat) :
    segment hb ((pre b t).num b n) r ((half b (t*2^r)).num b n) := by
  induction r generalizing t with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at eq ⊢
    simp [pre,eq,segment,iterate]
  | succ r ih =>
    have scale : t*2^(r+1) = 2*t*2^r := by rw [Nat.pow_succ]; ac_rfl
    rw [scale] at eq ⊢
    have high := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos r)
    have lt : 2*t < b := by omega
    have next : edge b (pre b t) (pre b (2*t)) := by
      rw [pre,ite_eq_left lt,pre]
      split
      · exact p_p ht (by omega)
      · exact p_h ht (by omega)
    have ok : (pre b t).ok b := by rw [pre,ite_eq_left lt]; exact p_ok ht lt
    rw [Nat.add_comm r 1]
    exact (step ok next n).join (ih (by omega) eq)

theorem sweep (ht : 0 < t) (eq : b = 2*(t*2^r)) (n : Nat) :
    segment hb ((q b t).num b n) r ((q b (t*2^r)).num b n) := by
  induction r generalizing t with
  | zero => simp [segment,iterate]
  | succ r ih =>
    have scale : t*2^(r+1) = 2*t*2^r := by rw [Nat.pow_succ]; ac_rfl
    rw [scale] at eq ⊢
    have high := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos r)
    have lt : 2*t < b := by omega
    rw [Nat.add_comm r 1]
    exact (step (q_ok ht (by omega)) (q_q ht lt) n).join (ih (by omega) eq)

theorem halves (eq : b = 2^(r+1)) (n : Nat) :
    segment hb ((a b).num b n) (r+1) ((half b (2^r)).num b n) ∧
    segment hb ((half b (2^r)).num b n) 1 ((d b).num b n) ∧
    segment hb ((d b).num b n) (r+1) ((q b (2^r)).num b n) ∧
    segment hb ((q b (2^r)).num b n) 1 ((a b).num b (n+1)) := by
  rw [Nat.pow_succ] at eq
  have pos := Nat.two_pow_pos r
  have hh : b = 2*2^r := by omega
  have entry : edge b (a b) (pre b 1) := by
    rw [pre]
    split
    · exact a_p (by omega)
    · rw [show b = 2 by omega]
      exact a_h
  have up := climb (hb:=hb) (r:=r) (t:=1) (by decide) (by omega) n
  have down := sweep (hb:=hb) (r:=r) (t:=1) (by decide) (by omega) n
  rw [Nat.one_mul] at up down
  rw [Nat.add_comm r 1]
  refine ⟨(step (a_ok hb) entry n).join up, step (h_ok pos hh) (h_d pos hh) n,
          (step (d_ok hb) (d_q hb) n).join down, one (q_ok pos (by omega)) _ ?_⟩
  have last := q_a pos hh (b^n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ b^n from Nat.pow_pos (by omega)),← Nat.pow_succ] at last
  exact last

theorem period (eq : b = 2^(r+1)) (n : Nat) :
    segment hb ((a b).num b n) (2*r+4) ((a b).num b (n+1)) := by
  obtain ⟨up,hD,down,qA⟩ := halves (hb:=hb) eq n
  rw [show 2*r+4 = r+1+1+(r+1)+1 by omega]
  exact ((up.join hD).join down).join qA

theorem lift_segment (path : segment hb x i y) (later : Lychrel hb y) :
    Lychrel hb x := by
  apply (equivalence hb x).mpr
  have check : ∀ t, orbit b x t ≠ rev b (orbit b x t) := by
    intro t
    rw [orbit_eq hb]
    by_cases early : t < i
    · exact path.2 t early
    have eq : iterate hb x t = iterate hb y (t-i) := by
      rw [← path.1,← iterate_sum,Nat.add_sub_of_le (by omega)]
    rw [eq,← orbit_eq hb]
    exact ((equivalence hb _).mp later).2 (t-i)
  refine ⟨?_,check⟩
  have safe := check 0
  by_cases hx : x = 0
  · simp [hx,orbit,rev,revAcc] at safe
  · omega

theorem family (eq : b = 2^(r+1)) (n : Nat) :
    Lychrel hb ((a b).num b n) := by
  apply (equivalence hb _).mpr
  refine ⟨(actual hb (a_ok hb) n).1,?_⟩
  intro t
  rw [orbit_eq hb]
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    have path := period (hb:=hb) eq n
    by_cases early : t < 2*r+4
    · exact path.2 t early
    have step : iterate hb ((a b).num b n) t =
        iterate hb ((a b).num b (n+1)) (t-(2*r+4)) := by
      rw [← path.1,← iterate_sum,Nat.add_sub_of_le (by omega)]
    rw [step]
    exact ih _ (by omega) _

theorem earlier {ds : List Nat} (digits : allowed b ds) (leadD : 0 < ds.head?.getD 0)
    (different : ds ≠ ds.reverse) (sum : read b ds + read b ds.reverse = y)
    (later : Lychrel hb y) : Lychrel hb (read b ds) := by
  have first := leading_word hb digits leadD
  obtain ⟨lo,e⟩ := correct hb _ first
  rw [read_word hb digits] at lo e
  have len : 0 < ds.length := by cases ds <;> simp_all
  have revN : rev b (read b ds) = read b ds.reverse := by rw [reversal hb,e,read_reverse hb digits]
  apply RunCertificate.prior hb _ later
  refine ⟨?_,?_,by rw [revN,sum]⟩
  · simpa [asWord] using Nat.lt_of_lt_of_le
      (show 0 < (asWord hb ds).length by simpa [asWord] using len) lo
  · intro pal
    have eq := (palindrome hb _).mp pal
    rw [e,List.reverse_reverse] at eq
    have bad := congrArg (List.map Fin.val) eq
    rw [List.map_reverse,decode_word hb digits] at bad
    exact different bad.symm

def five (b u v w z : Nat) := [u,v,b-1,w,z]
def six (b : Nat) := [1,0,0,b-2,b-1,b-1]

theorem five_sum {u v w z : Nat}
    (outside : u+z+1 = t) (inside : v+w+t+1 = 2*b) :
    read b (five b u v w z) + read b (five b u v w z).reverse =
      (t-1)*(b^4+1)+(2*b-t-1)*(b^3+b)+2*(b-1)*b^2 := by
  rw [show t-1 = u+z by omega,show 2*b-t-1 = v+w by omega]
  simp [five,read]
  grind

theorem six_family (eq : b = 2^(r+1)) :
    Lychrel hb (read b (six b)) := by
  apply earlier _ _ _ _ (family (hb:=hb) eq 0)
  · simp [six,allowed]; omega
  · simp [six]
  · simp [six]; omega
  · simp [six,a,Frame.num,Frame.calc,Frame.run,Frame.turn,read]
    poly_close

/-- Every reflected split of the prescribed two sums works.
The index j is the remaining number of doublings until t = b. -/
theorem five_family (eq : b = 2^(r+1)) (j t u v w z : Nat)
    (size : b = t*2^j) (even : ∃ x, t = 2*x)
    (hu : 0 < u) (hv : v < b) (hw : w < b)
    (outside : u+z+1 = t) (inside : v+w+t+1 = 2*b) :
    Lychrel hb (read b (five b u v w z)) := by
  induction j generalizing t u v w z
  all_goals
    have le : t ≤ b := by
      rw [size]
      apply Nat.le_mul_of_pos_right
      exact Nat.two_pow_pos _
    have digits : allowed b (five b u v w z) := by simp [five,allowed]; omega
    have leadD : 0 < (five b u v w z).head?.getD 0 := by simpa [five] using hu
    have diff : five b u v w z ≠ (five b u v w z).reverse := by
      obtain ⟨_,e⟩ := even
      simp [five]
      omega
    suffices h : ∃ y, Lychrel hb y ∧
        read b (five b u v w z) + read b (five b u v w z).reverse = y by
      obtain ⟨y,later,sum⟩ := h
      exact earlier digits leadD diff sum later
  case zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at size
    refine ⟨_,six_family eq,?_⟩
    rw [five_sum outside inside,← size]
    simp [six,read]
    poly_close
  case succ j ih =>
    have power : b = 2*t*2^j := by rw [size,Nat.pow_succ]; ac_rfl
    have bound := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos j)
    have lt : t < b := by omega
    refine ⟨_,ih (2*t) t (b-t) (b-1-t) (t-1) power ⟨t,rfl⟩
      (by omega) (by omega) (by omega) (by omega) (by omega),?_⟩
    rw [five_sum outside inside]
    simp [five,read]
    poly_close

/-- A simple seed common to every power-of-two base. -/
def seed (b : Nat) := b^4+b^3-2

theorem seed_value (hb : 1 < b) :
    seed b = read b (five b 1 0 (b-1) (b-2)) := by
  have h1 : 1 ≤ b^4 := Nat.pow_pos (by omega)
  have h2 : 1 ≤ b^3 := Nat.pow_pos (by omega)
  simp [seed,five,read]
  poly_close

theorem five_seed (eq : b = 2^(r+1)) : Lychrel hb (seed b) := by
  rw [seed_value hb]
  exact five_family eq 0 b 1 0 (b-1) (b-2) (by simp)
    ⟨2^r,by rw [eq,Nat.pow_succ];omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega)

theorem entrance (hb : 1 < b) : orbit b (seed b) 2 = (a b).num b 0 := by
  have run (xs : List Nat) (valid : allowed b xs) (head : 0 < xs.head?.getD 0) :
      rev b (read b xs) = read b xs.reverse := by
    have first := leading_word hb valid head
    rw [reversal hb,← read_word hb valid,(correct hb _ first).2,read_reverse hb valid]
  have join : seed b + rev b (seed b) = read b (six b) := by
    rw [seed_value hb,run _ (by simp [allowed,five];omega) (by simp [five])]
    simp [five,six,read]
    poly_close
  change seed b + rev b (seed b) + rev b (seed b + rev b (seed b)) = _
  rw [join,run _ (by simp [allowed,six];omega) (by simp [six])]
  simp [six,a,Frame.num,Frame.calc,Frame.run,Frame.turn,read]
  poly_close

theorem power_avoidance (r t : Nat) :
    let b := 2^(r+1)
    let u := orbit b (b^4+b^3-2) t
    u ≠ rev b u := by
  have b : 1 < 2^(r+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
  exact ((equivalence b _).mp (five_seed (hb:=b) (r:=r) rfl)).2 t

theorem family_width (hb : 1 < b) (n : Nat) :
    width b ((a b).num b n) = 7+2*n := (actual hb (a_ok hb) n).2.2.2

/-- Repeated visits and the exact width along the sampled orbit. -/
theorem visits (eq : b = 2^(r+1)) (n : Nat) :
    orbit b (seed b) (2+(2*r+4)*n) = (a b).num b n := by
  have bound : 1 < b := by rw [eq,Nat.pow_succ]; have := Nat.two_pow_pos r; omega
  induction n with
  | zero => simpa using entrance bound
  | succ n ih =>
    rw [orbit_eq bound] at ih
    rw [orbit_eq bound,Nat.mul_succ,← Nat.add_assoc,iterate_sum,ih]
    exact (period (hb:=bound) eq n).1

theorem sampled_width (r n : Nat) :
    let b := 2^(r+1)
    width b (orbit b (b^4+b^3-2) (2+(2*r+4)*n)) = 7+2*n := by
  have bound : 1 < 2^(r+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
  exact (congrArg (width _) (visits (r:=r) rfl n)).trans (family_width bound n)

theorem width_mono (hb : 1 < b) (h : x ≤ y) : width b x ≤ width b y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases zero : x = 0
    · rw [zero,width]; simp
    have pos : 0 < y := by omega
    conv => lhs; rw [width,dite_eq_left ⟨hb,by omega⟩]
    conv => rhs; rw [width,dite_eq_left ⟨hb,pos⟩]
    exact Nat.succ_le_succ (ih _ (Nat.div_lt_self pos hb) (Nat.div_le_div_right h))

theorem time_mono (hb : 1 < b) (h : i ≤ j) :
    width b (orbit b x i) ≤ width b (orbit b x j) := by
  apply width_mono hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.add_succ,orbit]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- These intervals cover an entire cycle. The widths of H and the
last Q force each intermediate width by monotonicity. -/
theorem plateaux (eq : b = 2^(r+1)) (n u : Nat) (hu : u < r+2) :
    let s := 2+(2*r+4)*n
    width b (orbit b (seed b) (s+u)) = 7+2*n ∧
    width b (orbit b (seed b) (s+(r+2)+u)) = 8+2*n := by
  have pos := Nat.two_pow_pos r
  have he : b = 2*2^r := by rw [eq,Nat.pow_succ]; omega
  have bound : 1 < b := by omega
  let s := 2+(2*r+4)*n
  obtain ⟨up,hD,down,_⟩ := halves (hb:=bound) eq n
  have wa : orbit b (seed b) s = (a b).num b n := visits eq n
  have extend {u v x y : Nat} (atX : orbit b (seed b) u = x) (seg : segment bound x v y) :
      orbit b (seed b) (u+v) = y := by
    rw [orbit_eq bound,iterate_sum,← orbit_eq bound (seed b) u,atX,seg.1]
  have wh := extend wa up
  have wd := extend wa (up.join hD)
  have wq := extend wd down
  have interval {lo hi x y k l : Nat} (hx : orbit b (seed b) lo = x)
      (hy : orbit b (seed b) hi = y) (hx' : width b x = l) (hy' : width b y = l)
      (low : lo ≤ k) (high : k ≤ hi) : width b (orbit b (seed b) k) = l := by
    have left := time_mono (x:=seed b) bound low
    have right := time_mono (x:=seed b) bound high
    rw [hx,hx'] at left
    rw [hy,hy'] at right
    exact Nat.le_antisymm right left
  exact ⟨interval wa wh (family_width bound n) (actual bound (h_ok pos he) n).2.2.2
           (by omega) (by omega),
         interval wd wq (actual bound (d_ok bound) n).2.2.2
           (actual bound (q_ok pos (by omega)) n).2.2.2 (by omega) (by omega)⟩

/-- Width at every time from the entrance onward, so the lower growth
rate 1/(1+log_2 b) is attained by an actual nonpalindromic orbit. -/
theorem exact_width (r t : Nat) :
    let b := 2^(r+1)
    width b (orbit b (b^4+b^3-2) (2+t)) = 7+t/(r+2) := by
  let u := t % (r+2)
  let k := t / (r+2)
  let n := k / 2
  have lt : u < r+2 := Nat.mod_lt _ (by omega)
  have ts : u+(r+2)*k = t := Nat.mod_add_div _ _
  have par : k%2+2*n = k := Nat.mod_add_div _ _
  have m := Nat.mod_lt k (show 0 < 2 by decide)
  have widths := plateaux (r:=r) rfl n u lt
  change width _ (orbit _ (seed _) _) = 7+k
  rcases (show k = 2*n ∨ k = 2*n+1 by omega) with h|h
  · rw [h, show 2+t = 2+(2*r+4)*n+u by rw [h] at ts; grind]
    exact widths.1
  · rw [h, show 2+t = 2+(2*r+4)*n+(r+2)+u by rw [h] at ts; grind,
        show 7+(2*n+1) = 8+2*n by omega]
    exact widths.2

#print axioms PowerBases.period
#print axioms PowerBases.family
#print axioms PowerBases.five_family
#print axioms PowerBases.five_seed
#print axioms PowerBases.entrance
#print axioms PowerBases.power_avoidance
#print axioms PowerBases.visits
#print axioms PowerBases.sampled_width
#print axioms PowerBases.exact_width

end PowerBases
