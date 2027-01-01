import CenterState

/-! Read from the middle outwards, on finite digit words
including leading zeros. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

def scan : Nat → W → Mask
  | 0, _ => accepts none
  | _+1, [] => accepts none
  | k+1, a::v =>
    match v.reverse with
    | [] => accepts (some a)
    | c::u => extend (scan k u.reverse) a.val c.val

theorem scan_ok (n : Nat) (v : W) (enough : v.length≤n) : Exact (scan n v) v := by
  induction n generalizing v with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (show v.length=0 by omega)
    exact start none
  | succ k ih =>
    cases v with
    | nil => exact start none
    | cons a v =>
      rw [scan]
      cases h : v.reverse with
      | nil =>
        have eq : v=[] := by simpa using congrArg List.reverse h
        subst v
        exact start (some a)
      | cons c u =>
        have eq : v=u.reverse++[c] := by simpa using congrArg List.reverse h
        subst v
        simp at enough
        exact wrapped (ih u.reverse (by simp;omega)) a c

def checkWord (v : W) := !live (scan v.length v) && !live (scan v.tail.length v.tail)

theorem check_iff (v : W) : checkWord v=true ↔ Blocks v := by
  rw [criterion,support (scan_ok _ v (Nat.le_refl _)),
      support (scan_ok _ v.tail (Nat.le_refl _))]
  simp [checkWord]

def words : Nat → List W
  | 0 => [[]]
  | n+1 => (List.finRange 10).flatMap fun a => (words n).map (List.cons a)

theorem all_words (v : W) (n : Nat) : v ∈ words n ↔ v.length=n := by
  induction n generalizing v with
  | zero => simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons a v => simp [words,ih]

theorem distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.Pairwise.map _ (fun u v ne e => ne (List.cons.inj e).2) ih
    · refine List.Pairwise.imp ?_ (List.nodup_finRange 10)
      intro a b ne u m v l eq
      obtain ⟨u,_,hu⟩ := List.mem_map.mp m
      obtain ⟨v,_,hv⟩ := List.mem_map.mp l
      exact ne (List.cons.inj (hu.trans (eq.trans hv.symm))).1

def blockers (n : Nat) := (words n).filter checkWord

theorem exact_list (n : Nat) :
    (blockers n).Nodup ∧ ∀ v, v ∈ blockers n ↔ v.length=n ∧ Blocks v := by
  refine ⟨List.Pairwise.filter checkWord (distinct n),?_⟩
  intro v
  rw [blockers,List.mem_filter,all_words,check_iff]

set_option maxRecDepth 10000 in
theorem minimal (v : W) (short : v.length<3) : ¬Blocks v := by
  have hi : blockers 0=[] ∧ blockers 1=[] ∧ blockers 2=[] := by decide +kernel
  intro hit
  have h := ((exact_list v.length).2 v).mpr ⟨rfl,hit⟩
  have cases : v.length=0 ∨ v.length=1 ∨ v.length=2 := by omega
  rcases cases with e|e|e <;> simp [e,hi.1,hi.2.1,hi.2.2] at h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
theorem three :
    ∃ ws : List W, ws.Nodup ∧ ws.length=512 ∧ ∀ v, v∈ws ↔ v.length=3 ∧ Blocks v :=
  ⟨blockers 3,(exact_list 3).1,by decide +kernel,(exact_list 3).2⟩

theorem sample : Blocks [0,0,2] := (check_iff _).mp (by decide +kernel)

#print axioms three
#print axioms minimal
#print axioms check_iff
end DecimalObstruction
