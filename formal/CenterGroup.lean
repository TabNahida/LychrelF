import CenterTransfer

/-! Counting the explicit classes while keeping the large common ends symbolic. -/
namespace CenterGroup
open CenterTransfer EndAgreement Ordinary

abbrev Label := Nat × Nat

def choices (t q r : Nat) : List Label :=
  ((List.range 10).filter (fun i => decide (i ≤ q ∧ q-i < 10))).flatMap fun i =>
  ((List.range 10).filter (fun j => decide (j ≤ r ∧ r-j < 10))).map fun j =>
    (t,decimal4 i j (r-j) (q-i))

def labels := choices 0 14 5 ++ choices 1 8 11 ++ choices 2 17 3 ++ choices 2 12 17

def valid (v : Label) :=
  decide (v.2 < 10^4 ∧
    (v.1=0 ∧ key 10 2 4 v.2 = 14564 ∨
     v.1=1 ∧ key 10 2 4 v.2 = 9218 ∨
     v.1=2 ∧ key 10 2 4 v.2 = 17347 ∨
     v.1=2 ∧ key 10 2 4 v.2 = 13882))

set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem enumeration : labels.length = 124 ∧ labels.Nodup ∧ labels.all valid := by
  decide +kernel

theorem admitted (v : Label) (hv : v ∈ labels) :
    v.2 < 10^4 ∧
    (v.1=0 ∧ key 10 2 4 v.2 = 14564 ∨
     v.1=1 ∧ key 10 2 4 v.2 = 9218 ∨
     v.1=2 ∧ key 10 2 4 v.2 = 17347 ∨
     v.1=2 ∧ key 10 2 4 v.2 = 13882) :=
  of_decide_eq_true (List.all_eq_true.mp enumeration.2.2 v hv)

def side (a b c i : Nat) := if i=0 then a else if i=1 then b else c

structure Ends (w : Nat) where
  a : Nat
  b : Nat
  c : Nat
  u : Nat
  v : Nat
  z : Nat
  h0 : legal 10 w a u
  h1 : legal 10 w b v
  h2 : legal 10 w c z
  ab : a < b
  bc : b < c

variable {w : Nat}

def Ends.number (e : Ends w) (p : Label) :=
  fill 10 w (side e.a e.b e.c p.1) (side e.u e.v e.z p.1) 4 p.2

theorem Ends.outside (e : Ends w) (i : Nat) :
    legal 10 w (side e.a e.b e.c i) (side e.u e.v e.z i) := by
  unfold side
  split
  · exact e.h0
  split
  · exact e.h1
  · exact e.h2

theorem Ends.quot (e : Ends w) (p : Label) :
    e.number p / 10^w = side e.a e.b e.c p.1 * 10^4+p.2 := by
  unfold number fill
  rw [Nat.mul_comm _ (10^w), Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (e.outside p.1).2.2.2, Nat.add_zero]

theorem Ends.digits (e : Ends w) (p : Label) (hp : p ∈ labels) :
    10^(w+3+w) ≤ e.number p ∧ e.number p < 10^(w+4+w) := by
  obtain ⟨pos,lo,hi,_⟩ := e.outside p.1
  have sm := (admitted p hp).1
  have nz : 0 < 10^w := Nat.pow_pos (by decide)
  rw [Nat.pow_add, Nat.pow_add 10 (w+4), ← Nat.le_div_iff_mul_le nz,
      ← Nat.div_lt_iff_lt_mul nz, e.quot, show w+3 = w-1+4 by omega,
      Nat.pow_add,Nat.pow_add 10 w]
  omega

theorem Ends.distinct (e : Ends w) : (labels.map e.number).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ enumeration.2.1
  intro p q hp hq ne eq
  have small := admitted p hp
  have other := admitted q hq
  have order := e.ab
  have order' := e.bc
  have h := congrArg (· / 10^w) eq
  rw [e.quot, e.quot] at h
  have a : p.1 ≤ 2 := by omega
  have b : q.1 ≤ 2 := by omega
  have val := small.1
  have val' := other.1
  clear small other hp hq eq
  apply ne
  unfold side at h
  split at h <;> split at h <;> try (apply Prod.ext <;> omega)
  all_goals split at h <;> try (apply Prod.ext <;> omega)
  all_goals split at h <;> apply Prod.ext <;> omega

def Outcome (w seed x : Nat) : Prop :=
  0 < x ∧ (∃ k, 3 ≤ k ∧ k ≤ 5 ∧ orbit 10 x k = orbit 10 seed 5) ∧
  Agree (by decide : 1 < 10) w x (orbit 10 x 53) ∧
  Agree (by decide : 1 < 10) w x (orbit 10 x 106)

theorem present {seed a c sig k u : Nat} (f : Returns w a c sig k seed)
    (time : 3 ≤ k ∧ k ≤ 5) (small : u < 10^4) (code : key 10 2 4 u = sig) :
    Outcome w seed (fill 10 w a c 4 u) := by
  obtain ⟨pos,j,r⟩ := f u small code
  exact ⟨pos,⟨k,time.1,time.2,j⟩,r⟩

theorem assemble (e : Ends w) {seed : Nat}
    (a : Returns w e.a e.u 14564 5 seed)
    (b : Returns w e.b e.v 9218 4 seed)
    (c : Returns w e.c e.z 17347 3 seed)
    (d : Returns w e.c e.z 13882 3 seed) :
    ∃ xs : List Nat, xs.length = 124 ∧ xs.Nodup ∧
       ∀ x ∈ xs, (10^(w+3+w) ≤ x ∧ x < 10^(w+4+w)) ∧ Outcome w seed x := by
  refine ⟨labels.map e.number, by rw [List.length_map, enumeration.1], e.distinct, ?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  refine ⟨e.digits p hp, ?_⟩
  obtain ⟨sm,ok⟩ := admitted p hp
  unfold Ends.number
  rcases ok with ⟨i,r⟩ | ⟨i,r⟩ | ⟨i,r⟩ | ⟨i,r⟩ <;> rw [i]
  · exact present a (by decide) sm r
  · exact present b (by decide) sm r
  · exact present c (by decide) sm r
  · exact present d (by decide) sm r

end CenterGroup
