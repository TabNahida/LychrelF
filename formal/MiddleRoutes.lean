import MiddleFlanks

/-! For fixed output digits and outside carries there is at most
one possible inside state. Follow all choices for a prescribed sum. -/
namespace DecimalMiddle
open Coded ImagePairs DecimalAncestor DecimalObstruction
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def route (x y : Nat) : Cut → List Cut
  | .a => if x=y then [.a] else if x=y+1 then [.c] else []
  | .b => if x=y then [.b] else if x+1=y then [.d] else []
  | .c => if x=y ∧ x≠9 then [.d] else if x=y+1 then [.b]
          else if x=0 ∧ y=9 then [.c] else []
  | .d => if x=y ∧ x≠0 then [.c] else if x+1=y then [.a]
          else if x=9 ∧ y=0 then [.d] else []

theorem forwards (x y : Nat) (s : Cut) (m : Mask) :
    DecimalObstruction.bit s (extend m x y)=((route x y s).map (fun t => DecimalObstruction.bit t m)).sum := by
  cases s <;> simp only [route,DecimalObstruction.bit,extend,flag] <;> grind

def edges (q : Nat) (s : Cut) :=
  (tiles q).flatMap fun p => route p.1.val p.2.val s

def run : List Nat → Cut → List Cut
  | [],s => [s]
  | q::qs,s => (edges q s).flatMap (run qs)

def ones (ms : List W) (s : Cut) := sumAt ms (DecimalObstruction.bit s)

theorem mass (s : Cut) (ms : List W) (p : D × D) :
    ones (ms.map (fun v => around v p)) s=
      ((route p.1.val p.2.val s).map (ones ms)).sum := by
  induction ms with
  | nil =>
    generalize route _ _ s = cs
    induction cs with
    | nil => rfl
    | cons i cs ih =>
      have : ones [] i=0 := rfl
      rw [List.map_cons,List.sum_cons,this,Nat.zero_add,←ih]
  | cons w ms ih =>
    have add (cs : List Cut) :
        (cs.map (ones (w::ms))).sum=
        (cs.map (fun t => DecimalObstruction.bit t (state w))).sum+(cs.map (ones ms)).sum := by
      induction cs with
      | nil => simp
      | cons i cs e =>
        simp only [List.map_cons,List.sum_cons,e]
        have eq : ones (w::ms) i=DecimalObstruction.bit i (state w)+ones ms i := rfl
        omega
    rw [List.map_cons,add,←ih]
    unfold ones sumAt
    rw [List.map_cons,List.sum_cons,outside]
    exact congrArg (·+_) (forwards p.1.val p.2.val s (state w))

theorem pair_sum (s : Cut) (ps : List (D × D)) (ms : List W) :
    ones (ps.flatMap fun p => ms.map fun w => around w p) s=
      ((ps.flatMap fun p => route p.1.val p.2.val s).map (ones ms)).sum := by
  have h (a b : List W) : ones (a++b) s=ones a s+ones b s := by
    simp only [ones,sumAt,List.map_append,List.sum_append]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h,List.map_append,List.sum_append,mass,ih]

theorem across (qs : List Nat) (s : Cut) (ws : List W) :
    ones (flank qs ws) s=((run qs s).map (ones ws)).sum := by
  induction qs generalizing s with
  | nil => simp [run,flank]
  | cons q qs ih =>
    rw [flank,pair_sum,run]
    unfold edges
    generalize (tiles q).flatMap _ = es
    induction es with
    | nil => rfl
    | cons t ts h =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,h,ih]

theorem recognized (qs : List Nat) (s : Cut) (ms : List W) :
    ((flank qs ms).filter fun w => state w s).length=((run qs s).map (ones ms)).sum := by
  rw [←across]
  exact filter_count _ (fun m => m s)

theorem fixed (qs : List Nat) (v : W) :
    ((flank qs [v]).filter fun w => state w .a).length=
      ((run qs .a).filter (state v)).length := by
  rw [recognized]
  induction run qs .a with
  | nil => rfl
  | cons s cs h =>
    have one : ones [v] s=flag (state v s) := by simp [ones,sumAt,DecimalObstruction.bit]
    cases e : state v s <;> simp [h,one,e,flag,Nat.add_comm]

#print axioms fixed
end DecimalMiddle
