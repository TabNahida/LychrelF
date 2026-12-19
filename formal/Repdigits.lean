import PositiveSteps

/-!
Maximal repdigits in power-of-two bases. Inserting k copies of b-1 in
the middle of the d and q frames of PowerBases gives a finite path
to the existing infinite family. All transitions are proved by arithmetic.
-/
namespace Repdigits
open Coded Ordinary PowerBases PowerAncestors

variable {b k n t r i j : Nat} {hb : 1 < b}

def F (b k : Nat) := List.replicate k (b-1)

theorem Fok (hb : 1 < b) (k : Nat) : allowed b (F b k) := by
  simp [F,allowed,List.mem_replicate]
  omega

@[simp] theorem Flen (b k : Nat) : (F b k).length = k := by simp [F]
@[simp] theorem Frev (b k : Nat) : (F b k).reverse = F b k := by simp [F]
theorem Fnext (b k : Nat) : F b (k+1) = (b-1) :: F b k := List.replicate_succ

theorem app (b : Nat) (xs ys : List Nat) :
    read b (xs ++ ys) = read b xs * b^ys.length + read b ys := by
  induction xs with
  | nil => simp [PowerBases.read]
  | cons x xs ih =>
    simp only [List.cons_append,PowerBases.read,ih,List.length_append,Nat.pow_add]
    grind

theorem rep (hb : 1 < b) (k : Nat) : read b (F b k) = b^k-1 := by
  rw [← read_word hb (Fok hb k)]
  have eq : asWord hb (F b k) = List.replicate k (digit hb true) := by
    simp [asWord,F,digit,Nat.mod_eq_of_lt (show b-1 < b by omega)]
  rw [eq,repeated]
  rfl

def wide (b k : Nat) : Frame := ⟨[1,0],F b k ++ [b-1,b-2,b-1],[0,0],true⟩
def turn (b k t : Nat) : Frame :=
  ⟨[t,t],[b-t,b-1-t] ++ F b k ++ [b-1-t,b-1-t],[t-1,t],false⟩

theorem wide_ok (hb : 1 < b) (k : Nat) : (wide b k).ok b := by
  simp [wide,F,Frame.ok,allowed,List.mem_replicate,PowerBases.read]
  grind

theorem turn_ok (ht : 0 < t) (lt : t < b) (k : Nat) : (turn b k t).ok b := by
  simp [turn,F,Frame.ok,allowed,List.mem_replicate,PowerBases.read]
  grind

local macro "close_poly" : tactic =>
  `(tactic| (apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             grind))

local macro "calc_frame" b:term:arg h:ident k:ident : tactic =>
  `(tactic| (have _pos : 0 < $b ^ $k := Nat.pow_pos (by omega)
             have _pos2 : 0 < $b ^ $k * $b := Nat.mul_pos _pos (by omega)
             simp [wide,turn,Frame.calc,Frame.turn,Frame.run,PowerBases.read,app,rep $h,Nat.pow_add]
             close_poly))

theorem wide_turn (hb : 1 < b) (k : Nat) : edge b (wide b (k+1)) (turn b k 1) := by
  intro u
  calc_frame b hb k

theorem turn_turn (ht : 0 < t) (lt : 2*t < b) (k : Nat) :
    edge b (turn b k t) (turn b k (2*t)) := by
  have hb : 1 < b := by omega
  intro u
  calc_frame b hb k

theorem turn_wide (ht : 0 < t) (eq : b = 2*t) (k n : Nat) :
    (turn b k t).num b n + (turn b k t).turn.num b n = (wide b k).num b (n+1) := by
  have hb : 1 < b := by omega
  have hn : 0 < b^n := Nat.pow_pos (by omega)
  have hn' : 0 < b^n*b := Nat.mul_pos hn (by omega)
  subst b
  unfold Frame.num
  calc_frame (2*t) hb k

theorem empty (hb : 1 < b) (x : Nat) : segment hb x 0 x := by simp [segment,iterate]

/-- Each doubling consumes one step, with the last state kept for the next segment. -/
theorem sweep_path (f : Nat → Nat)
    (double : ∀ t, 0 < t → 2*t < b → segment hb (f t) 1 (f (2*t)))
    (ht : 0 < t) (eq : b = 2*(t*2^r)) : segment hb (f t) r (f (t*2^r)) := by
  induction r generalizing t with
  | zero => simpa using empty hb (f t)
  | succ r ih =>
    have scale : t*2^(r+1) = 2*t*2^r := by rw [Nat.pow_succ]; ac_rfl
    rw [scale] at eq ⊢
    have := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos r)
    rw [Nat.add_comm r 1]
    exact (double _ ht (by omega)).join (ih (by omega) eq)

theorem reduce (eq : b = 2^(r+1)) (k n : Nat) :
    segment hb ((wide b (k+1)).num b n) (r+2) ((wide b k).num b (n+1)) := by
  have eq' : b = 2*(1*2^r) := by rw [eq,Nat.pow_succ]; omega
  have mid := sweep_path (hb:=hb) (fun t => (turn b k t).num b n)
    (fun _ ht lt => step (turn_ok ht (by omega) k) (turn_turn ht lt k) n)
    (by decide : 0 < 1) eq'
  have last := one (hb:=hb) (turn_ok (by omega : 0 < 1*2^r) (by omega) k) n
    (turn_wide (by omega) eq' k n)
  rw [show r+2 = 1+(r+1) by omega]
  exact (step (wide_ok hb _) (wide_turn hb k) n).join (mid.join last)

/-- Remove one extra central digit per half-period until the two
outside runs have length n+k and the middle is the a frame. -/
theorem drain (eq : b = 2^(r+1)) (k n : Nat) :
    segment hb ((wide b k).num b n) ((r+2)*k) ((a b).num b (n+k)) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.mul_zero]
    exact empty hb _
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm _ (r+2),show n+(k+1) = n+1+k by omega]
    exact (reduce eq k n).join (ih (n+1))

theorem single {ds : List Nat} {x : Nat} (ok : canonical b ds)
    (different : ds ≠ ds.reverse) (sum : read b ds + read b ds.reverse = x) :
    segment hb (read b ds) 1 x := by
  constructor
  · change add hb (read b ds) = _
    rw [add,← reversal hb,reverse hb ok,sum]
  · intro i hi
    rw [show i = 0 by omega]
    change read b ds ≠ rev b (read b ds)
    intro e
    have p := (palindrome hb _).mp e
    have val := encoded hb ok
    rw [val] at p
    rw [p] at val
    have bad := congrArg (List.map Fin.val) val
    rw [List.map_reverse,decode_word hb ok.1] at bad
    exact different bad.symm

def first (b k : Nat) := [1] ++ F b k ++ [b-2]
def second (b k : Nat) := [1,0] ++ F b k ++ [b-2,b-1]
def rise (b k t : Nat) := [t,0,b-t] ++ F b k ++ [b-1-t,b-1,t-1]
def carry (b k : Nat) := [1,0,0,0] ++ F b k ++ [b-2,b-1,b-1,b-1]

theorem maximum (hb : 1 < b) (k : Nat) :
    0 < b^(k+1)-1 ∧ b^(k+1)-1 = rev b (b^(k+1)-1) ∧
    orbit b (b^(k+1)-1) 1 = read b (first b k) := by
  have canon : canonical b (F b (k+1)) :=
    ⟨Fok hb _,by rw [Fnext]; simp; omega⟩
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < b)) (leading canon)
  rw [← rep hb (k+1)]
  refine ⟨pos,by rw [reverse hb canon,Frev],?_⟩
  change read b (F b (k+1)) + rev b (read b (F b (k+1))) = _
  rw [reverse hb canon,Frev,Fnext]
  have hk : 0 < b^k := Nat.pow_pos (by omega)
  simp [first,app,PowerBases.read,rep hb,Nat.pow_add]
  close_poly

theorem first_second (h : b ≠ 3) (k : Nat) :
    segment hb (read b (first b (k+1))) 1 (read b (second b k)) := by
  apply single
  · simp [first,canonical,F,allowed,List.mem_replicate]; grind
  · intro e
    have := congrArg List.head? e
    simp [first] at this
    omega
  · have hk : 0 < b^k := Nat.pow_pos (by omega)
    simp [first,Fnext,second,app,PowerBases.read,rep hb,Nat.pow_add]
    close_poly

theorem to_rise (high : 3 < b) (k : Nat) :
    segment hb (read b (second b (k+1))) 1 (read b (rise b k 1)) := by
  apply single
  · simp [second,canonical,F,allowed,List.mem_replicate]; grind
  · intro e
    have := congrArg List.head? e
    simp [second] at this
    omega
  · have hk : 0 < b^k := Nat.pow_pos (by omega)
    simp [rise,second,Fnext,app,PowerBases.read,rep hb,Nat.pow_add]
    close_poly

theorem rise_step (ht : 0 < t) (lt : 2*t < b) (k : Nat) :
    segment hb (read b (rise b k t)) 1 (read b (rise b k (2*t))) := by
  apply single
  · simp [rise,canonical,F,allowed,List.mem_replicate]; grind
  · intro e
    have := congrArg List.head? e
    simp [rise] at this
    omega
  · have hk : 0 < b^k := Nat.pow_pos (by omega)
    simp [rise,app,PowerBases.read,rep hb,Nat.pow_add]
    close_poly

theorem rise_carry (ht : 0 < t) (eq : b = 2*t) (k : Nat) :
    segment hb (read b (rise b (k+1) t)) 1 (read b (carry b k)) := by
  apply single
  · simp [rise,canonical,F,allowed,List.mem_replicate]; grind
  · intro e
    have := congrArg List.head? e
    simp [rise] at this
    omega
  · have hk : 0 < b^k := Nat.pow_pos (by omega)
    subst b
    simp [rise,Fnext,carry,app,PowerBases.read,rep hb,Nat.pow_add]
    close_poly

theorem carry_wide (k : Nat) :
    segment hb (read b (carry b k)) 1 ((wide b k).num b 1) := by
  apply single
  · simp [carry,canonical,F,allowed,List.mem_replicate]; grind
  · intro e
    have := congrArg (List.take 2) e
    simp [carry] at this
    omega
  · have hk : 0 < b^k := Nat.pow_pos (by omega)
    simp [carry,wide,Frame.num,Frame.calc,Frame.turn,Frame.run,
      app,PowerBases.read,rep hb,Nat.pow_add]
    close_poly

theorem initial (high : 3 < b) (eq : b = 2^(r+1)) (k : Nat) :
    segment hb (read b (first b (k+3))) (r+4) ((wide b k).num b 1) := by
  have eq' : b = 2*(1*2^r) := by rw [eq,Nat.pow_succ]; omega
  have climb := sweep_path (hb:=hb) (fun t => read b (rise b (k+1) t))
    (fun _ ht lt => rise_step ht lt _) (by decide : 0 < 1) eq'
  rw [show r+4 = 1+(1+(r+(1+1))) by omega]
  exact (first_second (by omega) (k+2)).join ((to_rise high (k+1)).join
    (climb.join ((rise_carry (by omega) eq' k).join (carry_wide k))))

/-- A block of k+4 maximal digits merges with the explicit five-digit orbit.
The powers are indexed by m = r+1. -/
theorem merge (high : 3 < b) (eq : b = 2^(r+1)) (k : Nat) :
    orbit b (b^(k+4)-1) (3+(r+2)*(k+1)) =
      orbit b (seed b) (2+(2*r+4)*(k+1)) := by
  have hb : 1 < b := by omega
  have hit := (maximum hb (k+3)).2.2
  have path := (initial (hb:=hb) high eq k).join (drain eq k 1)
  rw [visits eq,show 3+(r+2)*(k+1) = 1+(r+4+(r+2)*k) by rw [Nat.mul_succ]; omega,
    VanLandingham.append_at hb hit,orbit_eq hb,Nat.add_comm k 1]
  exact path.1

theorem long (high : 3 < b) (eq : b = 2^(r+1)) (k : Nat) :
    VanLandingham.Lychrel b (b^(k+4)-1) := by
  have hb : 1 < b := by omega
  have h := maximum hb (k+3)
  apply (VanLandingham.next_iff hb h.1).mpr
  change Lychrel hb (orbit b (b^(k+4)-1) 1)
  rw [h.2.2]
  exact lift_segment ((initial high eq k).join (drain eq k 1)) (family eq _)

theorem first_of_segment {x y : Nat} (path : segment hb (orbit b n 1) x y)
    (pal : y = rev b y) : VanLandingham.First b n (x+1) := by
  refine ⟨by omega,?_,?_⟩
  · rw [VanLandingham.shift,orbit_eq hb]
    change iterate hb (orbit b n 1) x = rev b (iterate hb (orbit b n 1) x)
    rw [path.1]
    exact pal
  · rintro (_|i) hi lt
    · omega
    rw [VanLandingham.shift,orbit_eq hb]
    exact path.2 i (by omega)

theorem palindrome_of_word {ds : List Nat} (hb : 1 < b)
    (ok : canonical b ds) (sym : ds.reverse = ds) :
    read b ds = rev b (read b ds) := by rw [reverse hb ok,sym]

theorem single_digit (hb : 1 < b) (neq : b ≠ 3) :
    VanLandingham.First b (b^1-1) 2 := by
  apply first_of_segment (hb:=hb) (y:=read b [b-1,b-1])
  · rw [(maximum hb 0).2.2]
    apply single
    · simp [canonical,first,F,allowed]; omega
    · simp [first,F]; omega
    · simp [first,F,PowerBases.read]
      close_poly
  · exact palindrome_of_word hb (by simp [canonical,allowed]; omega) rfl

theorem binary (k : Nat) : VanLandingham.First 2 (2^(k+1)-1) 2 := by
  have hb : 1 < 2 := by decide
  cases k with
  | zero => exact single_digit hb (by decide)
  | succ k =>
    apply first_of_segment (hb:=hb) (y:=read 2 (second 2 k))
    · rw [(maximum hb (k+1)).2.2]
      exact first_second (by decide) k
    · apply palindrome_of_word hb
      · simp [second,F,canonical,allowed,List.mem_replicate]; grind
      · simp [second]

def short (b t : Nat) := [t,0,b-2*t,b-1,t-1]

theorem enter_short (high : 3 < b) :
    segment hb (read b (second b 0)) 1 (read b (short b 1)) := by
  apply single
  · simp [second,F,canonical,allowed]; omega
  · simp [second,F]; omega
  · simp [second,F,short,PowerBases.read]
    close_poly

theorem short_step (ht : 0 < t) (lt : 2*t < b) (le : 4*t ≤ b) :
    segment hb (read b (short b t)) 1 (read b (short b (2*t))) := by
  apply single
  · simp [short,canonical,allowed]; omega
  · simp [short]; omega
  · simp [short,PowerBases.read]
    close_poly

theorem short_last (ht : 0 < t) (eq : b = 2*t) :
    segment hb (read b (short b t)) 1 (read b [b-1,b-1,0,b-1,b-1]) := by
  apply single
  · simp [short,canonical,allowed]; omega
  · simp [short]; omega
  · subst b
    simp [short,PowerBases.read]
    close_poly

theorem rise_last (ht : 0 < t) (eq : b = 2*t) :
    segment hb (read b (rise b 0 t)) 1 (read b (F b 6)) := by
  apply single
  · simp [rise,F,canonical,allowed]; omega
  · simp [rise,F]; omega
  · subst b
    simp [rise,F,PowerBases.read,List.replicate_succ]
    close_poly

theorem short_path (ht : 0 < t) (eq : b = 2*(t*2^r)) :
    segment hb (read b (short b t)) r (read b (short b (t*2^r))) := by
  induction r generalizing t with
  | zero => simpa using empty hb (read b (short b t))
  | succ r ih =>
    have scale : t*2^(r+1) = 2*t*2^r := by rw [Nat.pow_succ]; ac_rfl
    rw [scale] at eq ⊢
    have := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos r)
    rw [Nat.add_comm r 1]
    exact (short_step ht (by omega) (by omega)).join (ih (by omega) eq)

theorem two_digits (high : 3 < b) (eq : b = 2^(r+1)) :
    VanLandingham.First b (b^2-1) (r+4) := by
  have hb : 1 < b := by omega
  have eq' : b = 2*(1*2^r) := by rw [eq,Nat.pow_succ]; omega
  apply first_of_segment (hb:=hb) (y:=read b [b-1,b-1,0,b-1,b-1])
  · rw [(maximum hb 1).2.2,show r+3 = 1+(1+(r+1)) by omega]
    exact (first_second (by omega) 0).join ((enter_short high).join
      ((short_path (by decide : 0 < 1) eq').join (short_last (by omega) eq')))
  · exact palindrome_of_word hb (by simp [canonical,allowed]; omega) rfl

theorem three_digits (high : 3 < b) (eq : b = 2^(r+1)) :
    VanLandingham.First b (b^3-1) (r+4) := by
  have hb : 1 < b := by omega
  have eq' : b = 2*(1*2^r) := by rw [eq,Nat.pow_succ]; omega
  have climb := sweep_path (hb:=hb) (fun t => read b (rise b 0 t))
    (fun _ ht lt => rise_step ht lt _) (by decide : 0 < 1) eq'
  apply first_of_segment (hb:=hb) (y:=read b (F b 6))
  · rw [(maximum hb 2).2.2,show r+3 = 1+(1+(r+1)) by omega]
    exact (first_second (by omega) 1).join ((to_rise high 0).join
      (climb.join (rise_last (by omega) eq')))
  · exact palindrome_of_word hb ⟨Fok hb _,by simp [F,List.replicate_succ]; omega⟩ (Frev _ _)

theorem excludes {x t : Nat} (p : VanLandingham.First b x t) :
    ¬VanLandingham.Lychrel b x := fun h => h.2 _ p.1 p.2.1

/-- All lengths, including zero, in all bases b = 2^m, m positive. -/
theorem classification (eq : b = 2^(r+1)) (l : Nat) :
    VanLandingham.Lychrel b (b^l-1) ↔ 4 ≤ b ∧ 4 ≤ l := by
  constructor
  · intro good
    cases l with
    | zero => have := good.1; simp at this
    | succ k =>
      have high : 3 < b := by
        cases r with
        | zero => subst b; exact False.elim (excludes (binary k) good)
        | succ r => rw [eq,Nat.pow_succ,Nat.pow_succ]; have := Nat.two_pow_pos r; omega
      refine ⟨high,?_⟩
      match k with
      | 0 => exact False.elim (excludes (single_digit (by omega) (by omega)) good)
      | 1 => exact False.elim (excludes (two_digits high eq) good)
      | 2 => exact False.elim (excludes (three_digits high eq) good)
      | _+3 => omega
  · rintro ⟨high,len⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le len
    rw [hk,Nat.add_comm 4 k]
    exact long high eq k

/-- Every nonempty maximal repdigit is excluded by the strict predicate. -/
theorem not_strict (hb : 1 < b) (k : Nat) : ¬Coded.Lychrel hb (b^(k+1)-1) := by
  intro h
  exact ((VanLandingham.strict_iff hb).mp h).2 (maximum hb k).2.1

#print axioms Repdigits.drain
#print axioms Repdigits.merge
#print axioms Repdigits.long
#print axioms Repdigits.binary
#print axioms Repdigits.single_digit
#print axioms Repdigits.two_digits
#print axioms Repdigits.three_digits
#print axioms Repdigits.classification
#print axioms Repdigits.not_strict

end Repdigits
