import ResetPrefix

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


open Middle (pair next)
open DecimalSignal (At)

def index (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 19*index x n + pair ten x n

theorem at_most (x j : Nat) : pair ten x j ≤ 18 := by
  have a : Middle.high ten x j < 10 := Middle.small ten _ _
  have b : Middle.low ten x j < 10 := Middle.small ten _ _
  unfold pair
  omega

theorem bounded (x j : Nat) : index x j < 19^j := by
  induction j with
  | zero => simp [index]
  | succ j ih =>
    have := at_most x j
    rw [index,Nat.pow_succ]
    omega

theorem decode (s : index x j=index y j) : Same j x y := by
  induction j with
  | zero => intro i h; omega
  | succ j ih =>
    have h := at_most x j
    have f := at_most y j
    rw [index,index] at s
    intro i r
    by_cases u : i=j
    · subst i; omega
    exact ih (by omega) i (by omega)

/-- Determinism here includes the growth bits. -/
theorem exact_future (p : 0<x) (q : 0<y) (a : j≤W x) (b : j≤W y)
    (l : ∀ t, At (O x t) j) (h : ∀ t, At (O y t) j) (s : Same j x y) (t : Nat) :
    Same j (O x t) (O y t) ∧ F x t=F y t ∧ K x j t=K y j t := by
  have m (i) := determines (DecimalStrip.pos p i) (DecimalStrip.pos q i)
    (Nat.le_trans a (DecimalStrip.room p i)) (Nat.le_trans b (DecimalStrip.room q i))
    (l i) (h i)
  have r : Same j (O x t) (O y t) := by
    induction t with
    | zero => exact s
    | succ t ih => exact (m t ih).2.2
  exact ⟨r,(m t r).1,(m t r).2.1⟩

-- Same elementary finite injection bound as in BinaryCapacity, with
-- no dependencies on the binary image problem.
theorem pigeon {m n : Nat} (f : Fin m → Fin n) (inj : Function.Injective f) : m ≤ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    have h := (f 0).isLt
    let v (i : Fin m) := (f i.succ).val
    have miss (i : Fin m) : v i ≠ (f 0).val := by
      intro e
      have bad := inj (show f i.succ = f 0 from Fin.ext e)
      exact (Fin.succ_ne_zero i) bad
    let g (i : Fin m) : Fin (n-1) :=
      ⟨if v i < (f 0).val then v i else v i-1,by
        have hi : v i < n := (f i.succ).isLt
        have neq := miss i
        split <;> omega⟩
    have mono : Function.Injective g := by
      intro i j eq
      have same := congrArg Fin.val eq
      have a := miss i
      have b := miss j
      have ok : v i = v j := by
        simp only [g] at same
        split at same <;> split at same <;> omega
      exact Fin.succ_inj.mp (inj (Fin.ext ok))
    have := ih g mono
    omega

theorem twice (f : Nat → Nat) (b : ∀ i, f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f i=f j := by
  apply Classical.byContradiction
  intro e
  let g : Fin (n+1) → Fin n := fun a => ⟨f a.val,b a.val⟩
  have inj : Function.Injective g := by
    intro a c h
    have u : f a.val=f c.val := congrArg Fin.val h
    have r := a.isLt
    have s := c.isLt
    apply Fin.ext
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      exact fun t => e ⟨_,_,t,by omega,u.symm⟩
    apply Nat.le_of_not_lt
    exact fun t => e ⟨_,_,t,by omega,u⟩
  have := pigeon g inj
  omega

theorem periodic (p : 0<x) (a : j≤W x) (l : ∀ t, At (O x t) j) :
    ∃ i k, i<k ∧ k≤19^j ∧
      ∀ t, Same j (O x (i+t)) (O x (k+t)) ∧
        F x (i+t)=F x (k+t) ∧ K x j (i+t)=K x j (k+t) := by
  obtain ⟨i,k,r,h,e⟩ :=
    twice (fun t => index (O x t) j) (fun t => bounded (O x t) j)
  have u (m t) : At (O (O x m) t) j := by
    simpa only [O,←Middle.shift] using l (m+t)
  refine ⟨i,k,r,h,fun t => ?_⟩
  have z := exact_future (DecimalStrip.pos p i) (DecimalStrip.pos p k)
    (Nat.le_trans a (DecimalStrip.room p i)) (Nat.le_trans a (DecimalStrip.room p k))
    (u i) (u k) (decode e) t
  simpa only [F,K,O,←Middle.shift] using z

end DecimalReset
