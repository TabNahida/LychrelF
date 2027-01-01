import ShareGlobal

/-! Targets with no second width meeting the same power law.
Their full inverse images have size 6*2^k. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

theorem only_length (p : w∈family 2 qs v) (e : mirrorSum w=mirrorSum u)
    (h : 0<lead u) : u.length=w.length := by
  obtain ⟨a,b,t,_,_,q,rfl⟩ := family_member.mp p
  have l : (wrap a t b).length=t.length+2 := by simp [wrap]
  rw [ImagePairs.sum,q,layer] at e
  rw [l]
  have low := mirror_bound u
  have hi := mirror_bound t
  by_cases f : u.length≤t.length+1
  · have := Nat.pow_le_pow_right (n:=10) (by decide) f
    rw [Nat.pow_succ] at this
    omega
  have p : mirrorSum u < 10^(t.length+2) := by
    have z : 0<10^t.length := Nat.pow_pos (by decide)
    rw [Nat.pow_add]
    omega
  have b : value u<10^(t.length+2) := by unfold mirrorSum at p;omega
  have d := Middle.length_limit (by decide : 1<10) b
  have x : (rep (value u)).length≤t.length+2 := by
    rw [rep,List.length_reverse];exact d
  rw [canonical h] at x
  omega

theorem leading_of (p : w∈family q qs v) : 0<lead w :=
  of_decide_eq_true (List.mem_filter.mp p).2

theorem values (d : ws.Nodup) (p : ∀ w∈ws, 0<lead w) : (ws.map value).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.nodup_cons] at d
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d.2 (fun x h => p _ (List.mem_cons_of_mem _ h))⟩
    rintro e
    obtain ⟨x,h,g⟩ := List.mem_map.mp e
    have eq : x=w := by
      rw [←canonical (p x (List.mem_cons_of_mem _ h)),←canonical (p w (by simp)),g]
    exact d.1 (eq ▸ h)

theorem whole (p : w∈family 2 qs [a]) (y : Nat) :
    y∈(family 2 qs [a]).map value ↔ first (mirrorSum w) y := by
  have e : Profile (some a) (2::qs) w := profile.mp (List.mem_filter.mp p).1
  have c := full e (show Given (mirrorSum w) w.length w from ⟨leading_of p,rfl,rfl⟩)
  constructor
  · intro h
    obtain ⟨u,g,rfl⟩ := List.mem_map.mp h
    have f := (c _).mp g
    exact ⟨positiveValue f.1,by rw [←repSum,canonical f.1,f.2.2]⟩
  · rintro ⟨h,g⟩
    have pos : 0<lead (rep y) := (EndpointGrowth.standard_form (by decide : 1<10) y).2 h
    have m := (repSum y).trans g
    exact List.mem_map.mpr ⟨rep y,(c _).mpr ⟨pos,only_length p m.symm pos,m⟩,valRep y⟩

theorem whole_nonroots (p : w∈family 2 qs [a]) (y : Nat) :
    y∈(nonroots 2 qs [a]).map value ↔ second (mirrorSum w) y := by
  constructor
  · intro h
    obtain ⟨u,g,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,t⟩ := ((exact_nonroots _ _ _).2 _).mp g
    obtain ⟨x,hx,f⟩ := t
    exact ⟨(whole p _).mp (List.mem_map.mpr ⟨u,e,rfl⟩),x,hx,f⟩
  · rintro ⟨h,x,hx,f⟩
    obtain ⟨u,g,rfl⟩ := List.mem_map.mp ((whole p _).mpr h)
    exact List.mem_map.mpr ⟨u,((exact_nonroots _ _ _).2 _).mpr ⟨g,x,hx,f⟩,rfl⟩

theorem global_lower (k : Nat) : ∃ (N : Nat) (ys zs : List Nat), 0<N ∧
    ys.Nodup ∧ zs.Nodup ∧ (∀ y, y∈ys ↔ first N y) ∧ (∀ y, y∈zs ↔ second N y) ∧
    ys.length=6*2^k ∧ fib (k+3)≤zs.length := by
  have h := two_twos k
  have pos : 0<6*2^k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have nonempty : family 2 (2::onesAt k) [digit k]≠[] := by
    intro e
    have z := h.1
    rw [e,List.length_nil] at z
    omega
  obtain ⟨w,p⟩ := List.exists_mem_of_ne_nil _ nonempty
  have f := positiveValue (leading_of p)
  refine ⟨mirrorSum w,_,_,by unfold mirrorSum;omega,?_,?_,whole p,whole_nonroots p,?_,?_⟩
  · exact values (family_distinct _ _ _) (fun _ => leading_of)
  · exact values (exact_nonroots _ _ _).1
      (fun w j => leading_of (((exact_nonroots _ _ _).2 w).mp j).1)
  · rw [List.length_map,h.1]
  · rw [List.length_map];exact h.2

#print axioms global_lower
end DecimalShare
