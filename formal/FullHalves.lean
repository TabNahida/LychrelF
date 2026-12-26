import EndReturns

/-! Complete reappearance of the two original halves. Digits are in written
order. A zero-length central word is allowed. This file proves the checker
for positive, all-width certificates. -/
namespace FullHalves
open Coded EndFrames
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def Inserts (d t x : Nat) (u v : W) : Prop :=
  0 < x ∧ ∃ h l : W, h.length = d ∧ l.length = d ∧
    (digits ten x).reverse = h ++ u ++ l ∧
    (digits ten (Ordinary.orbit 10 x t)).reverse = h ++ v ++ l

structure Case where
  frame : Row
  left : W
  right : W
  a : W
  z : W
  steps : List Change

def Case.center (e : Case) := e.left ++ e.a ++ e.right
def Case.seed (k : Nat) (e : Case) := num e.frame k e.center

def Case.OK (d t : Nat) (e : Case) : Prop :=
  e.frame.good ∧ e.frame.h.length = 34 ∧ e.frame.u.length = 9 ∧
  34 + e.left.length = d ∧ e.left.length = e.right.length ∧ e.steps.length = t ∧
  check e.frame (e.left ++ e.z ++ e.right) e.frame e.center e.steps = true

instance (e : Case) (d t : Nat) : Decidable (e.OK d t) := by unfold Case.OK; infer_instance

theorem insert {e : Case} {d t : Nat} (h : e.OK d t) (k : Nat) :
    Inserts (d+9*k) t (Case.seed k e) e.a e.z := by
  obtain ⟨hp,lh,lu,dl,lr,sz,steps⟩ := h
  obtain ⟨a,b,_⟩ := lengths hp k
  refine ⟨(actual hp k e.center).1, high e.frame k ++ e.left,
    e.right ++ low e.frame k, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append,a,lh,lu]; omega
  · rw [List.length_append,b,lh,lu]; omega
  · rw [Case.seed,(actual hp k _).2]
    simp only [word,Case.center,List.append_assoc]
  · rw [Case.seed,Ordinary.orbit_eq ten,← sz,follow steps,(actual hp k _).2]
    simp only [word,List.append_assoc]

def Case.odd (d : Nat) (e : Case) : Bool :=
  decide (e.OK d 12 ∧ e.a.length = 1 ∧ e.z.length = 4)

def Key (e : Case) := (e.frame.h, e.center)

def recover (d k x : Nat) : W × W :=
  let w := (digits ten x).reverse
  (w.take 34, (w.drop (34+9*k)).take ((d-34)*2+1))

theorem read {e : Case} {d : Nat} (h : Case.odd d e = true) (k : Nat) :
    recover d k (Case.seed k e) = Key e := by
  obtain ⟨⟨hp,lh,lu,dl,lr,_⟩,one,_⟩ := of_decide_eq_true h
  have len : (high e.frame k).length = 34+9*k := by rw [(lengths hp k).1,lh,lu]
  have mid : e.center.length = (d-34)*2+1 := by
    rw [Case.center,List.length_append,List.length_append]; omega
  rw [recover,Case.seed,(actual hp _ _).2,Key]
  apply Prod.ext
  · obtain ⟨x,hx⟩ := more e.frame 0 k e.center
    rw [Nat.zero_add] at hx
    change (word e.frame k _).take 34 = e.frame.h
    rw [hx,word,high,List.append_assoc,← lh,List.take_left]
  · change ((word e.frame k _).drop _).take _ = e.center
    rw [word,List.append_assoc,← len,List.drop_left,← mid,List.take_left]

theorem distinct {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun a => h.1 (List.mem_map.mpr ⟨x,a,rfl⟩),ih h.2⟩

def OddCount (d n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = n ∧ xs.Nodup ∧
    ∀ x ∈ xs, ∃ a b : W, a.length = 1 ∧ b.length = 4 ∧ Inserts d 12 x a b

theorem batch {d n : Nat} (es : List Case) (k : Nat)
    (count : es.length = n) (keys : (es.map Key).Nodup)
    (all : es.all (Case.odd d) = true) : OddCount (d+9*k) n := by
  rw [List.all_eq_true] at all
  refine ⟨es.map (Case.seed k), by rw [List.length_map,count], ?_, ?_⟩
  · apply distinct (recover d k)
    rw [List.map_map, List.map_congr_left (f:=recover d k ∘ Case.seed k) (g:=Key) (fun e he => read (all e he) k)]
    exact keys
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ok,a,b⟩ := of_decide_eq_true (all e he)
    exact ⟨e.a,e.z,a,b,insert ok k⟩

end FullHalves
