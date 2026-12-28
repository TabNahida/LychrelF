import EndAgreement
import ImagePairs

/-! Literal end matches and matches of sums in any base. -/
namespace ExteriorOrbit
open Coded ImagePairs RunCertificate
variable {b : Nat}

/-- Read disjoint pairs from the outside. The two middle widths can differ. -/
inductive Matches : Nat → Word b → Word b → Prop where
  | nil (x y) : Matches 0 x y
  | pair {d x y} (a c u v : Fin b) (eq : a.val+c.val = u.val+v.val)
      (rest : Matches d x y) : Matches (d+1) (wrap a x c) (wrap u y v)

theorem replaceEnds {d : Nat} {x y : Word b} (h : Matches d x y) :
    ∃ a c m n : Word b, a.length = d ∧ c.length = d ∧
      y = a ++ n ++ c ∧ (a ++ m ++ c).length = x.length ∧
      mirrorSum (a ++ m ++ c) = mirrorSum x := by
  induction h with
  | nil x y => exact ⟨[],[],x,y,rfl,rfl,by simp,by simp,by simp⟩
  | @pair d x y p q u v eq rest ih =>
    obtain ⟨a,c,m,n,la,lc,rfl,len,ms⟩ := ih
    refine ⟨u::a,c ++ [v],m,n,by simp [la],by simp [lc],?_,?_,?_⟩
    · simp [wrap,List.append_assoc]
    · simp only [wrap,List.length_append,List.length_cons] at len ⊢
      omega
    · have r : (u::a) ++ m ++ (c ++ [v]) = wrap u (a ++ m ++ c) v := by
        simp [wrap,List.append_assoc]
      rw [r, sum, sum, len, ms, eq]

theorem literal (hb : 1 < b) {p d : Nat} {x y : Word b}
    (positive : 0 < p) (depth : 0 < d)
    (hx : 0 < lead x) (hy : 0 < lead y)
    (e : Ordinary.orbit b (value x) p = value y) (h : Matches d x y) :
    ∃ z : Word b, z.length = x.length ∧ 0 < lead z ∧
      (∀ j, 0 < j → Ordinary.orbit b (value z) j = Ordinary.orbit b (value x) j) ∧
      EndAgreement.Agree hb d (value z) (Ordinary.orbit b (value z) p) := by
  obtain ⟨a,c,m,n,la,lc,rfl,len,ms⟩ := replaceEnds h
  have start : 0 < lead a := by
    cases a with
    | nil => simp at la; omega
    | cons => exact hy
  let z := a ++ m ++ c
  have hz : 0 < lead z := lead_append _ _ (lead_append _ _ start)
  have next : add hb (value z) = add hb (value x) := by
    rw [add,add,(correct hb _ hz).2,(correct hb _ hx).2]
    exact ms
  have later (j : Nat) (hj : 0 < j) :
      Ordinary.orbit b (value z) j = Ordinary.orbit b (value x) j := by
    cases j with
    | zero => omega
    | succ k => rw [Ordinary.orbit_eq hb,Ordinary.orbit_eq hb,iterate,iterate,next]
  refine ⟨z,len,hz,later,?_⟩
  rw [later p positive,e]
  refine ⟨a,c,m,n,by omega,by omega,?_,?_⟩
  · rw [(correct hb _ hz).2,List.reverse_reverse]
  · rw [(correct hb _ hy).2,List.reverse_reverse]

/-- The widths include both endpoints. -/
def safe (b d x : Nat) : List Nat → Bool
  | [] => true
  | n::ns =>
    if 0 < n ∧ n ≤ 2^d ∧ b^(n-1) ≤ x ∧ x < b^n then
      let y := fixedReverse b d n x
      x != y && safe b d (x+y) ns
    else false

theorem verify (hb : 1 < b) {d x : Nat} {ns : List Nat} (e : safe b d x ns = true)
    (j : Nat) (lt : j < ns.length) :
    Ordinary.orbit b x j ≠ Ordinary.rev b (Ordinary.orbit b x j) := by
  rw [Ordinary.orbit_eq hb]
  induction ns generalizing x j with
  | nil => simp at lt
  | cons n ns ih =>
    rw [safe] at e
    split at e
    · rename_i h
      obtain ⟨z,l,v⟩ := EndpointGrowth.fixed_width hb n x h.2.2.2
      have first := leading hb z (by omega) (by rw [l,v]; exact h.2.2.1)
      have eq := (correct hb _ first).2
      have rev := fixed_correct hb h.2.1 z l
      rw [v] at eq rev
      simp only [Bool.and_eq_true,bne_iff_ne] at e
      cases j with
      | zero =>
        rw [iterate,Ordinary.reversal hb,eq,← rev]
        exact e.1
      | succ k =>
        rw [iterate,add,eq,← rev]
        exact ih e.2 k (by simpa using lt)
    · contradiction

#print axioms literal
#print axioms verify
end ExteriorOrbit
