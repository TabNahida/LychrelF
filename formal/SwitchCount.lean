import SwitchOrbits

/-! Exact recurrence for binary words of weighted length n, with costs 1 and m.
The reversed table permits numerical evaluation by sharing previous entries. -/
namespace SwitchCount
open Coded SwitchLayer SwitchStep SwitchRead SwitchOrbits
set_option maxHeartbeats 2000000

def get : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::xs, i+1 => get xs i

def table (m : Nat) : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let xs := table m n
    (get xs 0 + get xs (m-1)) :: xs

def ways (m n : Nat) := get (table m n) 0

theorem entry (m n i : Nat) :
    get (table m n) i = if i ≤ n then ways m (n-i) else 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp [get,table,ways]
  | succ n ih =>
    cases i with
    | zero => simp [ways]
    | succ i => simp [table,get,ih]

theorem recurrence {m : Nat} (hm : 0 < m) (n : Nat) :
    ways m (n+1) = ways m n + if m ≤ n+1 then ways m (n+1-m) else 0 := by
  change get (table m n) 0 + get (table m n) (m-1) = _
  rw [entry m n (m-1),show n-(m-1) = n+1-m by omega]
  split <;> split <;> first | rfl | omega

theorem codes {m : Nat} (hm : 0 < m) (n : Nat) :
    ∃ f : Fin (ways m n) → List Bool, Function.Injective f ∧ ∀ i, weight m (f i) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => [],?_,fun i => rfl⟩
      intro i j _
      have a : i.val < 1 := i.isLt
      have c : j.val < 1 := j.isLt
      exact Fin.ext (by omega)
    | succ n =>
      obtain ⟨f,u,w⟩ := ih n (by omega)
      by_cases e : m ≤ n+1
      · obtain ⟨g,v,t⟩ := ih (n+1-m) (by omega)
        rw [recurrence hm,ite_eq_left e]
        refine ⟨fun i => if h : i.val < ways m n then false::f ⟨i.val,h⟩
          else true::g ⟨i.val-ways m n,by omega⟩,?_,?_⟩
        · intro i j eq
          dsimp only at eq
          split at eq <;> split at eq <;> simp only [List.cons.injEq,Bool.false_eq_true,
            Bool.true_eq_false,false_and,true_and] at eq
          · have z := congrArg Fin.val (u eq)
            exact Fin.ext z
          · have z := congrArg Fin.val (v eq)
            simp only at z
            exact Fin.ext (by omega)
        · intro i
          dsimp only
          split <;> simp only [weight,w,t] <;> omega
      · rw [recurrence hm,ite_eq_right e,Nat.add_zero]
        refine ⟨fun i => false::f i,?_,?_⟩
        · intro i j eq
          exact u (List.cons.inj eq).2
        · intro i
          rw [weight,w,Nat.add_comm]

variable {b : Nat}

def Many (hb : 1 < b) (D count : Nat) : Prop :=
  ∃ seed : Fin count → Nat,
    (∀ i, Lychrel hb (seed i) ∧ (digits hb (seed i)).length = D) ∧
    ∀ i j, Merge hb (seed i) (seed j) → i = j

theorem many (hb : 1 < b) {f : Nat → Row b} (ok : Good f)
    (pos : 0 < (f 0).mid.width) {D n : Nat} (room : depth (f 0)+2*n ≤ D) :
    Many hb D (ways (f 0).mid.width n) := by
  obtain ⟨code,inj,w⟩ := codes pos n
  have h (i) := lengths hb ok (code i) D (by rwa [w])
  let time (i) := Classical.choose (h i)
  refine ⟨fun i => iterate hb ((f 0).num hb (code i)) (time i),?_,?_⟩
  · intro i
    exact ⟨suffix hb ok _ _,Classical.choose_spec (h i)⟩
  · rintro i j ⟨t,s,eq⟩
    simp only [← iterate_sum] at eq
    exact inj (separate_orbits hb ok pos ((w i).trans (w j).symm) eq).2

end SwitchCount
