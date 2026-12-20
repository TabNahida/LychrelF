/-!
Flattening the indicator of the extremal decimal patterns. The state
machine reads the left half of the symmetric 0/1 support, after a
leading one. Gap states 0..21 follow a completed 10001. State 21
saturates. States 22..25 have read 1,10,100,1000 of a new block.
State 26 rejects. A full pair has already been grouped into one bit.
-/
namespace RecordRank

def step (s : Nat) (x : Bool) : Nat :=
  if 21 < s then
    if s=26 then 26
    else if s=25 then (if x then 0 else 26)
    else if x then 26 else s+1
  else if x then (if s=19 ∨ s=21 then 22 else 26)
       else min 21 (s+1)

def run (s : Nat) : List Bool → Nat
  | [] => s
  | x::w => run (step s x) w

def finish (odd : Bool) (s : Nat) : Bool :=
  (Nat.ble (if odd then 9 else 11) s && Nat.ble s 21) || (odd && s==23)

def pad (n : Nat) := List.replicate n false
def block := [true,false,false,false,true]

theorem append (s : Nat) (a b : List Bool) : run s (a++b) = run (run s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x u ih => rw [List.cons_append,run,run.eq_2 s,ih]

theorem dead (w : List Bool) : run 26 w = 26 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [run,show step 26 a=26 by simp [step],ih]

theorem stay (n : Nat) : run 21 (pad n) = 21 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,List.replicate_succ,run]; exact ih

def trail (s : Nat) : List Bool :=
  if s ≤ 21 then pad (21-s) ++ block ++ pad s
  else pad (26-(s-21)) ++ [true] ++ pad (s-22)

def left (s k : Nat) : List Bool :=
  block ++ pad 21 ++ pad k ++ trail s

def seen : List Bool → Nat
  | true::w => run 22 w
  | _ => 26

set_option maxRecDepth 16000
set_option maxHeartbeats 36000000

theorem tails : (List.range 26).all (fun s =>
    (trail s).length == 26 && run 21 (trail s) == s) = true := by decide +kernel

theorem reachable {s : Nat} (hs : s < 26) (k : Nat) :
    (left s k).length = 52+k ∧ seen (left s k) = s := by
  have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tails s (List.mem_range.mpr hs))
  constructor
  · simp only [left,List.length_append,pad,List.length_replicate,beq_iff_eq.mp e.1]
    rw [show block.length=5 by rfl]; omega
  · change run 22 ([false,false,false,true] ++ pad 21 ++ pad k ++ trail s) = s
    rw [append,append,show run 22 ([false,false,false,true] ++ pad 21)=21 by decide +kernel,
        stay,beq_iff_eq.mp e.2]

/-- One zero probe, 21 probes with a complete block at offsets
0..20, and four probes with a single one at offsets 0..3. -/
def probe (j : Nat) :=
  if j=0 then pad 36
  else if j ≤ 21 then pad (j-1) ++ block ++ pad (32-j)
  else pad (j-22) ++ [true] ++ pad (57-j)

def fixed (s : Nat) := (Nat.ble 11 s && Nat.ble s 21) || (s == 26)

theorem probe_check :
    (List.range 26).all (fun j => (probe j).length == 36 &&
      (List.range 27).all (fun s => fixed (run s (probe j)))) = true := by decide +kernel

theorem stable (s : Nat) (a : fixed s = true) (k : Nat) (odd : Bool) :
    finish odd (run s (pad k)) = finish false s := by
  have key := Bool.or_eq_true_iff.mp a
  rcases key with e|e
  · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp e
    have lo := Nat.ble_eq.mp l
    have hi := Nat.ble_eq.mp h
    have m : ∀ t, 11 ≤ t → t ≤ 21 → finish false t = true ∧ finish true t = true := by
      intro t u v
      simp [finish,u,v,show 9 ≤ t by omega]
    have b : 11 ≤ run s (pad k) ∧ run s (pad k) ≤ 21 := by
      clear m a l h e
      induction k generalizing s with
      | zero => exact ⟨lo,hi⟩
      | succ k ih =>
        rw [pad,List.replicate_succ,run,show step s false=min 21 (s+1) by simp [step,Nat.not_lt_of_ge hi]]
        exact ih _ (by omega) (by omega)
    rw [(m s lo hi).1]
    cases odd
    · exact (m _ b.1 b.2).1
    · exact (m _ b.1 b.2).2
  · rw [beq_iff_eq.mp e,dead]
    cases odd <;> rfl

theorem response {j s : Nat} (hj : j < 26) (hs : s ≤ 26) (k : Nat) (odd : Bool) :
    (probe j ++ pad k).length = 36+k ∧
    finish odd (run s (probe j ++ pad k)) = finish false (run s (probe j)) := by
  have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp probe_check j (List.mem_range.mpr hj))
  rw [append,List.length_append,beq_iff_eq.mp e.1]
  exact ⟨by simp [pad],stable _ (List.all_eq_true.mp e.2 s (List.mem_range.mpr (by omega))) _ _⟩

#print axioms RecordRank.reachable
#print axioms RecordRank.response
end RecordRank
