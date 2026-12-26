import GuardWords

/-! An enumeration of all m-digit strings, including initial zeroes.
Strict comparisons increase the digit sum. -/
namespace Guard.Order
open Coded
open Middle (atPos)
variable {b : Nat} {x y : Word b} {m : Nat}

def layer (ds : List (Fin b)) (xs : List (Word b)) : List (Word b) :=
  ds.flatMap (fun d => xs.map (List.cons d))

def words (b : Nat) : Nat → List (Word b)
  | 0 => [[]]
  | m+1 => layer (List.finRange b) (words b m)

theorem layer_size (ds : List (Fin b)) (xs : List (Word b)) :
    (layer ds xs).length = ds.length * xs.length := by
  induction ds with
  | nil => simp [layer]
  | cons d ds ih =>
    unfold layer at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem size (b m : Nat) : (words b m).length = b^m := by
  induction m with
  | zero => simp [words]
  | succ m ih => rw [words,layer_size,ih,List.length_finRange,Nat.pow_succ,Nat.mul_comm]

theorem members (m : Nat) (x : Word b) : x ∈ words b m ↔ x.length = m := by
  induction m generalizing x with
  | zero => simp [words]
  | succ m ih =>
    cases x with
    | nil => simp [words,layer]
    | cons d x =>
      simp [words,layer,List.mem_finRange,ih]

theorem no_repeat_map (d : Fin b) (xs : List (Word b)) (nodup : xs.Nodup) :
    (xs.map (List.cons d)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,c⟩ := List.nodup_cons.mp nodup
    simp [List.nodup_cons,ih c,a]

theorem no_repeat_layer (ds : List (Fin b)) (xs : List (Word b))
    (hd : ds.Nodup) (hx : xs.Nodup) : (layer ds xs).Nodup := by
  induction ds with
  | nil => simp [layer]
  | cons d ds ih =>
    obtain ⟨a,c⟩ := List.nodup_cons.mp hd
    rw [layer,List.flatMap_cons,List.nodup_append]
    refine ⟨no_repeat_map d xs hx,ih c,?_⟩
    intro x p y q
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨e,he,w⟩ := List.mem_flatMap.mp q
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp w
    intro eq
    exact a ((List.cons.inj eq).1.symm ▸ he)

theorem no_repeat (b m : Nat) : (words b m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih => exact no_repeat_layer _ _ (List.nodup_finRange _) ih

def wt : Word b → Nat
  | [] => 0
  | d::x => d.val + wt x

theorem refl (x : Word b) : Below x x := fun _ _ => Nat.le_refl _

theorem strict (len : x.length = y.length) (e : Below x y) : x = y ∨ wt x < wt y := by
  induction x generalizing y with
  | nil => left; cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons c y =>
      have l : a.val ≤ c.val := e 0 (by simp)
      have s : Below x y := by
        intro i lt
        have := e (i+1) (by simp [lt])
        simpa only [atPos,List.getElem?_cons_succ] using this
      rw [wt,wt]
      rcases ih (by simpa using len) s with eq|lt
      · subst y
        by_cases d : a.val = c.val
        · left; rw [Fin.ext d]
        right; omega
      right; omega

theorem bottom (hb : 1 < b) (m : Nat) (y : Word b) : Below (zeros hb m) y := by
  intro i lt
  simp only [zeros,List.length_replicate] at lt
  simp [atPos,zeros,lt,zero]

theorem only_bottom (hb : 1 < b) (len : x.length = m) (e : Below x (zeros hb m)) :
    x = zeros hb m := by
  have h : x.length = (zeros hb m).length := by simp [zeros,len]
  have := strict h e
  have := strict h.symm (bottom hb m x)
  grind

#print axioms Guard.Order.size
#print axioms Guard.Order.no_repeat
end Guard.Order
