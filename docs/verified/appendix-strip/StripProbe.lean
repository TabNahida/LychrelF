import StripRow

/-! Necessity checker for a cut. Unknown high carries at the right
boundary range over both bits. If any interval is empty, the strip
is impossible. Otherwise we must force the proposed exit in every row. -/
namespace FourPhase.Strip
open Middle

def Ready : Plan → Nat → Prop
  | [], _ => True
  | _::w, a => hold a < 10 ∧ Ready w (a/64)

def bitRange : Box := ⟨0,1⟩
def exactly (u v h : Box) (b : Nat) :=
  (sure u (bot b) && sure v (top b)) && sure h (hold b)

def probe : Plan → Nat → Nat → Bool → List Box → List Box → Bool
  | [], _, b, need, _, _ => need && (b == 0)
  | t::w, a, b, need, xs, ys =>
    let r := backwardRow ys bitRange
    let l := backwardRow xs r.high
    let i := forwardRow t l.row (point (bot a)) (point (hold a))
    let j := forwardRow t r.row i.low i.held
    if has l.high (top a) ∧ enough i.row = true ∧ enough j.row = true then
      probe w (a/64) (b/64) (need && exactly i.low r.high i.held b) i.row j.row
    else true

theorem end_row {a b : Nat} {xs : List Nat} (x : xs ≠ []) (s : Chain [] a xs b) :
    b = 0 := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨v,u,k⟩ := s
    by_cases e : xs=[]
    · rw [e,Chain] at k
      subst b; simpa [advance] using u
    · exact ih e k

theorem keep_length {xs : List Nat} {bs : List Box} (e : Fits bs xs) :
    bs.length = xs.length := by
  induction xs generalizing bs with
  | nil => cases bs; rfl; contradiction
  | cons x xs ih =>
    cases bs
    · contradiction
    · rw [List.length_cons,List.length_cons,ih e.2]

theorem same_row {x b : Nat} {l h y : Box}
    (c : has l (bot x)) (d : has h (top x)) (e : has y (hold x))
    (z : exactly l h y b = true) (q : x/64=b/64) :
    x = b := by
  obtain ⟨⟨f,g⟩,i⟩ := (show (sure l (bot b) = true ∧ sure h (top b) = true) ∧
       sure y (hold b) = true by simpa only [exactly,Bool.and_eq_true] using z)
  have s := for_sure c f
  have t := for_sure d g
  have u := for_sure e i
  unfold bot top hold at *
  omega

theorem sound {w : Plan} {a b m z : Nat} {xs ys : List Nat} {x y : List Box} {need : Bool}
    (r : Ready w a) (c : Chain w a xs m) (d : Chain w m ys z)
    (pos : xs ≠ []) (l : Small xs) (h : Small ys) (f : Fits x xs) (g : Fits y ys)
    (ok : probe w a b need x y = true) :
    need = true ∧ m = b := by
  induction w generalizing a b m z xs ys x y need with
  | nil =>
    rw [probe,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨ok.1,(end_row pos c).trans ok.2.symm⟩
  | cons t w ih =>
    have u : has bitRange (top z) := ⟨Nat.zero_le _, by change z/2%2 ≤ 1; omega⟩
    have M := high_bound d h g u
    have L := high_bound c l f M
    obtain ⟨cl,hl,lm,X,XL,XF,Xc⟩ := row_bound c l f M (single _) (single _) r.1
    obtain ⟨_,_,_,Y,YL,YF,Yc⟩ := row_bound d h g u cl hl lm
    have p : X ≠ [] := by
      have k := keep_length XF
      have v := keep_length f
      have e (w : List (Box × Box)) (c d : Box) :
          (forwardRow t w c d).row.length = w.length := by
        induction w generalizing c d with
        | nil => rfl
        | cons a w ih =>
          obtain ⟨i,j⟩ := a
          rw [forwardRow]; dsimp only; rw [List.length_cons,List.length_cons,ih]
      have y (x : List Box) (a : Box) : (backwardRow x a).row.length=x.length := by
        induction x with
        | nil => rfl
        | cons b l ih => rw [backwardRow]; dsimp only; rw [List.length_cons,List.length_cons,ih]
      rw [e,y,v] at k
      exact fun h => pos (List.length_eq_zero_iff.mp (by rw [k,h]; rfl))
    rw [probe,ite_eq_left (And.intro L ⟨feasible XF,feasible YF⟩)] at ok
    obtain ⟨t0,z0⟩ := ih r.2 Xc Yc p XL YL XF YF ok
    rw [Bool.and_eq_true] at t0
    exact ⟨t0.1,same_row cl M hl t0.2 z0⟩

#print axioms FourPhase.Strip.same_row
#print axioms FourPhase.Strip.sound
end FourPhase.Strip
