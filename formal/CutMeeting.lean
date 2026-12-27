import CutDecode

/-! Absolute meeting times, including the interior of a round. -/
namespace PowerCuts.Strip
open Ordinary Coded PowerBases
set_option maxHeartbeats 3000000
variable {b r i j : Nat} {s u : Strip}

theorem splitTime (hb : 1 < b) (x i j : Nat) :
    orbit b x (i+j) = orbit b (orbit b x i) j := by
  simp only [orbit_eq hb,iterate_sum]

theorem small (power : 2^(r+1)=b) (hi : i ≤ r) : 2*2^i ≤ b := by
  rw [← power,← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem phase (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (hi : i ≤ r) :
    orbit b (s.seed b) (i+1) = s.during b (2^i) := by
  induction i with
  | zero =>
    rw [orbit_eq hb]
    exact (bridge hb (startOK hb _) (leadStart s _) (different hb v) (entrance hb v)).1
  | succ i ih =>
    rw [splitTime hb,ih (by omega),orbit_eq hb,Nat.pow_succ']
    have l := small power hi
    rw [Nat.pow_succ'] at l
    have p := Nat.two_pow_pos i
    exact (bridge hb (stageOK p (by omega) s) (leadStage p _ _)
      (asymmetric p _ _) (interior p l v)).1

def spelling (hb : 1 < b) (n : Nat) := (digits hb n).reverse.map Fin.val

theorem phaseDigits (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (hi : i ≤ r) :
    spelling hb (orbit b (s.seed b) (i+1)) = s.stage b (2^i) := by
  rw [phase hb power v hi]
  have hp := Nat.two_pow_pos i
  exact (canonical hb (stageOK hp (small power hi) s) (leadStage hp _ _)).2.2.1

theorem startNe (hb : 1 < b) (power : 2^(r+1)=b) (s : Strip)
    (w : u.Valid) (hj : j ≤ r) :
    s.seed b ≠ orbit b (u.seed b) (j+1) := by
  intro eq
  have e := congrArg (spelling hb) eq
  rw [phaseDigits hb power w hj] at e
  have x : spelling hb (s.seed b) = s.start b := (seedData hb s).2.2
  rw [x] at e
  have y := congrArg (fun l : List Nat => l[1]?) e
  have p := Nat.two_pow_pos j
  cases s <;> simp [start,chunk,stage] at y <;> omega

theorem phaseEq (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (w : u.Valid)
    (hi : i < r+2) (hj : j < r+2) :
    orbit b (s.seed b) i = orbit b (u.seed b) j ↔ i=j ∧ s=u := by
  constructor
  case mpr => rintro ⟨rfl,rfl⟩; rfl
  intro eq
  cases i with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,(seedInj hb v w).mp eq⟩
    | succ j => exact False.elim (startNe hb power _ w (by omega : j ≤ r) eq)
  | succ i =>
    cases j with
    | zero => exact False.elim (startNe hb power _ v (by omega : i ≤ r) eq.symm)
    | succ j =>
      have a : i ≤ r := by omega
      have c : j ≤ r := by omega
      have e := congrArg (spelling hb) eq
      rw [phaseDigits hb power v a,phaseDigits hb power w c] at e
      have lead := congrArg (fun l : List Nat => l[0]?) e
      simp [stage] at lead
      have h : i=j := by
        by_cases k : i<j
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) k; omega
        by_cases k' : j<i
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) k'; omega
        omega
      subst j
      -- If an interior phase coincides, so do the next two seeds.
      have z := congrArg (fun x => orbit b x (r+2-(i+1))) eq
      change orbit b (orbit b (s.seed b) (i+1)) _ = orbit b (orbit b (u.seed b) (i+1)) _ at z
      rw [← splitTime hb,← splitTime hb,Nat.add_sub_of_le (by omega : i+1 ≤ r+2),
        orbit_eq hb,orbit_eq hb,(round hb power v).1,(round hb power w).1] at z
      have label := congrArg key ((seedInj hb (next v) (next w)).mp z)
      rw [preserve v,preserve w] at label
      rw [stage,stage] at e
      exact ⟨rfl,midInj (Nat.two_pow_pos _) (small power a) v w label
        (List.append_cancel_left (List.append_cancel_right e))⟩

theorem view (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (i : Nat) :
    orbit b (s.seed b) i =
    orbit b ((s.run (i/(r+2))).seed b) (i%(r+2)) := by
  rw [← (progress hb power v _).2.2,← splitTime hb,Nat.mul_comm,Nat.div_add_mod]

theorem allSteps (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (w : u.Valid)
    (i j : Nat) :
    orbit b (s.seed b) i = orbit b (u.seed b) j ↔
    i%(r+2) = j%(r+2) ∧ s.run (i/(r+2)) = u.run (j/(r+2)) := by
  rw [view hb power v i,view hb power w j]
  exact phaseEq hb power (invariants v _).1 (invariants w _).1
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem exactTime (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (w : u.Valid)
    (size : s.span+i = u.span+j) (t : Nat) :
    orbit b (s.seed b) (i*(r+2)+t) = orbit b (u.seed b) (j*(r+2)+t) ↔
    s.key=u.key ∧ (s.run i).lag (u.run j)*(r+2) ≤ t := by
  obtain ⟨si,ss,sk⟩ := invariants v i
  obtain ⟨uj,us,uk⟩ := invariants w j
  rw [splitTime hb,splitTime hb _ (j*(r+2)),(progress hb power v i).2.2,
    (progress hb power w j).2.2,allSteps hb power si uj,aligned si uj (by omega),sk,uk,
    Nat.le_div_iff_mul_le (by omega)]
  simp

theorem meet (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (w : u.Valid) :
    (∃ i j, orbit b (s.seed b) i = orbit b (u.seed b) j) ↔ s.key=u.key := by
  constructor
  · rintro ⟨i,j,e⟩
    have h := ((allSteps hb power v w i j).mp e).2
    rw [← (invariants v (i/(r+2))).2.2,h,(invariants w _).2.2]
  · intro label
    have size : s.span + u.span = u.span + s.span := Nat.add_comm _ _
    exact ⟨_,_,(exactTime hb power v w size _).mpr ⟨label,Nat.le_refl _⟩⟩

#print axioms strict
#print axioms allSteps
#print axioms exactTime
#print axioms meet
end PowerCuts.Strip
