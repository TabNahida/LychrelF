import GaugeColumns

namespace DecimalRead.Template
variable {c u v t n l r w : Nat}

/-- A clipped past and future bound on one port of a prefix. -/
structure Score where
  past : Nat
  future : Nat

def covers (c : Nat) (x y : Score) (w : Nat) : Prop :=
  min c (x.past+w) ≤ y.past ∧ min c (y.future+w) ≤ x.future

variable {x y z : Score}

theorem join (a : covers c x y u) (b : covers c y z v) : covers c x z (u+v) := by
  unfold covers at *
  constructor <;> omega

/-- From the chosen input leaf up to the exit of a prefix, then across one
addition and down from the next entry to the actual output leaf. -/
theorem route (a : covers c x y 0) (b : covers c y z 1) {p : Score} (d : covers c z p 0) :
    covers c x p 1 := join (join a b) d

theorem terminal (c : Nat) : covers c ⟨c,c⟩ ⟨c,c⟩ 1 := by
  simp [covers]

variable {f : Nat → Score}

theorem elapsed (e : ∀ j, j<n → covers c (f j) (f (j+1)) 1) (h : t≤n) :
    min c t ≤ (f t).past := by
  induction t with
  | zero => omega
  | succ t ih =>
    have a := ih (by omega)
    have b := (e t h).1
    omega

theorem remains (e : ∀ j, j<n → covers c (f j) (f (j+1)) 1) (h : t+r≤n) :
    min c r ≤ (f t).future := by
  induction r generalizing t with
  | zero => omega
  | succ r ih =>
    have a := ih (t:=t+1) (by omega)
    have b := (e t (by omega)).2
    omega

theorem eligible (e : ∀ j, j<n → covers c (f j) (f (j+1)) 1)
    (a : l≤c) (b : r≤c) (p : l≤t) (q : t+r≤n) :
    l ≤ (f t).past ∧ r ≤ (f t).future := by
  have h := elapsed (t:=t) e (by omega)
  have k := remains e q
  omega

end DecimalRead.Template
