import ResetEvent

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


def Sync (x j k t : Nat) := ∀ u, t≤u → K x k u=K x j u

theorem Sync.later (a : Sync x j k t) (r : t≤i) : Sync x j k i :=
  fun u h => a u (by omega)

theorem Sync.copy (a : Sync x j k t) (r : t≤i) (s : Trigger x j i) :
    Trigger x k i := by
  have e (l : Nat) (h : i≤l) := a l (by omega)
  unfold Trigger Read at *
  rw [e i (by omega),e (i+1) (by omega),e (i+2) (by omega),e (i+3) (by omega),
      e (i+4) (by omega),e (i+5) (by omega),e (i+6) (by omega),e (i+7) (by omega)]
  exact s

theorem next_cut (r : k<W (O x u)) (s : DecimalSignal.At (O x u) j)
    (a : K x k u = K x j u) (e : Q x k u=9) :
    K x (k+1) u = K x j u ∧ Q x k (u+1)=9 := by
  obtain ⟨b,h,l⟩ := s
  unfold K at *
  have m := DecimalStrip.at_cell r
  unfold Q at e
  rw [a,l,e] at m
  obtain ⟨p,q⟩ := DecimalSignal.advance (DecimalStrip.factor_cases _) h (DecimalStrip.valid _ _) m
  exact ⟨p.trans l.symm,by simpa only [Q,Middle.pair,O,Ordinary.orbit,Middle.next,Nat.add_comm] using q⟩

theorem forward (p : 0<x) (l : ∀ u, DecimalSignal.At (O x u) j)
    (r : k+2≤W x+i/6) (a : Sync x j k i) (s : Trigger x j i) :
    Sync x j (k+1) (i+7) ∧ ∀ u, i+7≤u → Q x k u=9 := by
  have h (u : Nat) (g : i≤u) (e : Q x k u=9) :=
    next_cut (show k<W (O x u) by have := enough p r g; omega) (l u) (a u g) e
  have fixed (u : Nat) (g : i+7≤u) : Q x k u=9 := by
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases f : u+1=i+7
      · rw [f]
        exact force p r (a.copy (by omega) s)
      exact (h u (by omega) (ih (by omega))).2
  exact ⟨fun u g => (h u (by omega) (fixed u g)).1,fixed⟩

/-- One recurring eight-row observation propagates to *every* fixed
larger cut, without a periodicity assumption or a bound on the width. -/
theorem spreading (p : 0<x) (l : ∀ u, DecimalSignal.At (O x u) j)
    (often : ∀ t, ∃ i, t≤i ∧ Trigger x j i) (m : Nat) :
    ∃ t, Sync x j (j+m) t ∧ ∀ u, t≤u → Q x (j+m) u=9 := by
  have reach (n : Nat) : ∃ t, Sync x j (j+n) t := by
    induction n with
    | zero => exact ⟨0,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨v,a⟩ := ih
      obtain ⟨i,b,s⟩ := often (v+6*(j+n+2))
      exact ⟨i+7,(forward p l (by omega) (a.later (show v≤i by omega)) s).1⟩
  obtain ⟨v,a⟩ := reach m
  obtain ⟨i,b,s⟩ := often (v+6*(j+m+2))
  have g : v≤i := by omega
  exact ⟨i+7,a.later (by omega),(forward p l (by omega) (a.later g) s).2⟩

end DecimalReset
