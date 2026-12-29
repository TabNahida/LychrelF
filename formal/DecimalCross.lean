import SignalExamples

namespace DecimalSignal
open DecimalStrip (O W ten cut)
set_option maxHeartbeats 1400000
set_option maxRecDepth 131072
variable {i j x y n r b : Nat} {u v : Nat → Nat} {m : Int}

set_option maxHeartbeats 5000000

theorem mismatch (i : Nat) (p : i<106) :
    left i ≠ right i ↔ i=51 ∨ i=104 := by
  have q : (List.range 106).all (fun i =>
      decide (left i ≠ right i ↔ i=51 ∨ i=104))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp q i (List.mem_range.mpr p))

theorem rejects : ¬ ∃ q, Stripe 2 left right q := by
  rintro ⟨q,t⟩
  exact (mismatch 51 (by decide)).mpr (.inl rfl) ((identical (by decide) t).1 51 (by decide))

theorem scaled :
    Flow 0 (rounds 2) (fun i => K 1*forcing left right i) (22*B) (22*B) :=
  audit_ok (by decide +kernel)

theorem charge_unit : Bez (score (rounds 2) (forcing left right)) (K 1) := by
  have h : score (rounds 2) (forcing left right) = -(22*C*C*B*N 1) := by decide +kernel
  have x := unit_two (show 0<1 by decide)
  have e := unit_eleven (show 0<1 by decide)
  have s : Bez 22 (K 1) := x.times e
  have c : Bez C (K 1) := x.pow 21
  have r : Bez (N 1) (K 1) := (disjoint (by decide)).of_dvd (Int.dvd_mul_left _ _)
  obtain ⟨u,v,y⟩ := ((((s.times c).times c).times (right_unit 1)).times r)
  rw [h]
  exact ⟨-u,v,by simp only [Int.pow_one] at y;grind⟩

theorem separates : passes 2 m left right ↔ Bez m (K 1) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨r,h⟩ := b.transfer
    have e : H (rounds 2)-D (rounds 2)=K 1*(C^2*N 1) := by decide +kernel
    exact charge_unit.force (s:=-r) (t:=-(C^2*N 1*a)) (by grind)
  intro e
  obtain ⟨s,t⟩ := scaled.byUnit (x:=forcing left right) e 1
  exact ⟨_,by simpa only [Int.one_mul] using t⟩

theorem observed :
    Observes 2 first 79 left left ∧ Observes 2 second 79 right right ∧
    (∀ i, i<106 → (left i ≠ right i ↔ i=51 ∨ i=104)) ∧
    (∀ m, passes 2 m left right ↔ Bez m (K 1)) ∧
    (∀ j : Nat, passes 2 ((H block-D block)^j) left right) ∧
    ¬ ∃ q, Stripe 2 left right q := by
  refine ⟨first_reading,second_reading,mismatch,fun _ => separates,?_,rejects⟩
  intro j
  apply separates.mpr
  have y := shorter (i:=1) (e:=0) (by decide) (by decide) j
  simpa only [rounds,List.append_nil] using y

theorem safe_inputs (p : i≤106) :
    O first i≠Ordinary.rev 10 (O first i) ∧ O second i≠Ordinary.rev 10 (O second i) := by
  obtain ⟨s,t,a,b⟩ := sizes
  exact ⟨(protected_window s (by rw [a]; decide) (by decide)
    (bytes _ _) (bytes _ _) first_reading).2 _ p,
    (protected_window t (by rw [b]; decide) (by decide)
    (bytes _ _) (bytes _ _) second_reading).2 _ p⟩

end DecimalSignal
