import Intersection

/-!
The two Lychrel conventions disagree on an identity submatrix at the
same middle cut. A diagonal entry is the first output for a disjoint
pair of sets. Each off-diagonal word fails to be a palindrome.
-/
namespace Intersection
open Coded
variable {b left right h : Nat} {p : Plan b} {last : Row b}

def Difference (hb : 1 < b) (n : Nat) :=
  VanLandingham.Lychrel b n ∧ ¬Lychrel hb n

def Diagonal (hb : 1 < b) (l r h : Nat) : Prop :=
  ∀ m : Nat, ∃ hi lo : (Fin m → Bool) → Word b,
    (∀ x, 0 < lead (hi x) ∧ (hi x).length = l+h*m ∧ (lo x).length = r+h*m) ∧
    ∀ x y, Difference hb (value (hi x ++ lo y)) ↔ x = y

private theorem heads (hb : 1 < b) (ok : Leads p last)
    (safe : ∀ w, Lychrel hb (last.num w)) (data : Independent p.input left right h) :
    (p.first.tile (false,false)).l ≠ (p.first.tile (true,false)).l := by
  intro eq
  have low : (p.input.tile (true,false)).r = (p.input.tile (false,false)).r :=
    (data.2.2 _).2.1
  have f := (ok.1.2.1 (false,false)).2.2.2.1
  have t := (ok.1.2.1 (true,false)).2.2.2.1
  have l := (data.2.2 (false,false)).2.2.1
  have r := (data.2.2 (true,false)).2.2.1
  rw [l,eq] at f
  rw [r,low] at t
  have same : (p.input.tile (false,false)).l = (p.input.tile (true,false)).l := by
    apply List.reverse_inj.mp
    exact Ordinary.same_digits hb (by simp [l,r]) (show
      value (p.input.tile (false,false)).l = value (p.input.tile (true,false)).l by omega)
  have a : p.input.tile (false,true) = p.input.tile (true,true) := by
    have e : (p.input.tile (false,true)).l = (p.input.tile (true,true)).l :=
      (data.2.2 (false,true)).1.trans (same.trans (data.2.2 (true,true)).1.symm)
    have g : (p.input.tile (true,true)).r = (p.input.tile (false,true)).r :=
      (data.2.2 _).2.1
    exact (show ∀ u v : Pair b, u.l = v.l → u.r = v.r → u = v by
        rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ e g.symm
  have one := (Leads.reduction hb ok [(true,true)] (safe _)).1.mpr (by simp)
  have two := (not_congr (Leads.reduction hb ok [(false,true)] (safe _)).1).mpr (by simp)
  apply two
  simpa only [Row.num,Row.word,Row.inside,a] using one

private def half (r : Row b) (xs : List Bool) := r.ends.l ++ r.high xs
private def code (xs : List Bool) : Bits := xs.map (fun x => (x,false))

private theorem reflect {r : Row b} (det : Detector r) (xs : List Bool) :
    r.word (code xs) = half r xs ++ (r.core ++ (half r xs).reverse) := by
  have pairs (t : Bool) : (r.tile (t,false)).r = (r.tile (t,false)).l.reverse := by
    rw [(det.2.2 _).mpr (by simp),List.reverse_reverse]
  have middle : r.inside (code xs) = r.high xs ++ (r.core ++ (r.high xs).reverse) := by
    induction xs with
    | nil => simp [code,Row.inside,Row.high]
    | cons t xs ih =>
      rw [show code (t::xs) = (t,false)::code xs from rfl,
          Row.inside,Row.high,Pair.wrap,pairs,ih]
      simp [List.append_assoc]
  simp only [Row.word,half,Pair.wrap,middle,det.1,List.reverse_append,
             List.reverse_reverse,List.append_assoc]

private theorem high_inj {r : Row b} (ne : (r.tile (false,false)).l ≠ (r.tile (true,false)).l)
    (sizes : ∀ t, (r.tile (t,false)).l.length = h)
    {x y : List Bool} (len : x.length = y.length) (eq : r.high x = r.high y) : x = y := by
  induction x generalizing y with
  | nil => simpa using len.symm
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons j y =>
      rw [Row.high,Row.high] at eq
      have bit := List.append_inj_left eq ((sizes i).trans (sizes j).symm)
      have same : i = j := by
        cases i <;> cases j <;> first | rfl | exact (ne bit).elim | exact (ne bit.symm).elim
      subst j
      exact congrArg _ (ih (by simpa using len) (List.append_cancel_left eq))

private theorem lead_first (ok : Leads p last) : 0 < lead p.first.ends.l := by
  have a := ok.2.2.2
  cases e : p.tail with
  | nil =>
    rw [e,Chain] at a
    exact a.2.2.2.2.2.1
  | cons t ts =>
    rw [e,Chain] at a
    exact a.1.2.2.2.2.2.1

private theorem first_safe (hb : 1 < b) (ok : Leads p last)
    (safe : ∀ w, Lychrel hb (last.num w)) (w : Bits) :
    VanLandingham.Lychrel b (p.first.num w) := by
  have a : 0 < lead (p.first.word w) := lead_append _ _ (lead_first ok)
  have pos : 0 < p.first.num w := by
    apply Nat.lt_of_lt_of_le _ (correct hb _ a).1
    cases e : p.first.word w with
    | nil => simp [e,lead] at a
    | cons => simp
  rw [VanLandingham.next_iff hb pos,Ordinary.reversal hb]
  have q := Leads.after_two hb ok w (safe w)
  rw [iterate,step hb ok.1,iterate,iterate] at q
  exact q

theorem Leads.diagonal (hb : 1 < b) (ok : Leads p last)
    (safe : ∀ w, Lychrel hb (last.num w))
    (data : Independent p.input left right h) (k : Nat) (le : k ≤ p.first.core.length)
    (same : p.first.core.length = p.input.core.length) :
    Diagonal hb (left+k) (right-k) h := by
  intro m
  have sizes (t : Bool) : (p.first.tile (t,false)).l.length = h :=
    ((ok.1.2.1 _).2.2.1.symm).trans (data.2.2 _).2.2.1
  let high := fun x : Fin m → Bool => half p.first (List.ofFn x)
  let hi := fun x => high x ++ p.first.core.take k
  let lo := fun x => p.first.core.drop k ++ (high x).reverse
  have len (x) : (high x).length = left + h*m := by
    have size (xs : List Bool) : (p.first.high xs).length = h * xs.length := by
      induction xs with
      | nil => simp [Row.high]
      | cons i xs ih => rw [Row.high,List.length_append,sizes,ih,List.length_cons,
                           Nat.mul_succ,Nat.add_comm]
    simp only [high,half,List.length_append,← ok.1.2.2.2.2.1,data.1,size,List.length_ofFn]
  have leadH (x) : 0 < lead (hi x) := lead_append _ _ (lead_append _ _ (lead_first ok))
  have join (x y) : hi x ++ lo y = high x ++ (p.first.core ++ (high y).reverse) := by
    simp only [hi,lo,List.append_assoc]
    rw [← List.append_assoc (p.first.core.take k),List.take_append_drop]
  refine ⟨hi,lo,?_,?_⟩
  · intro x
    refine ⟨leadH x,?_⟩
    have e := data.2.1
    have e' := data.1
    have e'' := ok.1.2.2.1
    simp only [hi,lo,List.length_append,len,List.length_take,List.length_drop,List.length_reverse]
    constructor <;> omega
  · intro x y
    have hpos := lead_append _ (lo y) (leadH x)
    have test : Difference hb (value (hi x ++ lo y)) ↔
        VanLandingham.Lychrel b (value (hi x ++ lo y)) ∧
        hi x ++ lo y = (hi x ++ lo y).reverse := by
      rw [Difference,VanLandingham.strict_iff hb,ne_eq,Ordinary.palindrome hb,
          (correct hb _ hpos).2,List.reverse_reverse,eq_comm (a := (hi x ++ lo y).reverse)]
      simp; exact Or.inl
    rw [test,join]
    constructor
    · rintro ⟨_,eq⟩
      rw [List.reverse_append,List.reverse_append,List.reverse_reverse] at eq
      have z : high x = high y := List.append_inj_left (by simpa [List.append_assoc] using eq :
          high x ++ (p.first.core ++ (high y).reverse) =
          high y ++ (p.first.core.reverse ++ (high x).reverse)) (by rw [len,len])
      have q : List.ofFn x = List.ofFn y := high_inj (heads hb ok safe data) sizes
        (by simp) (List.append_cancel_left z)
      funext i
      have v := congrArg (fun z => z[i.val]?) q
      simpa [List.getElem?_eq_getElem, i.isLt] using v
    · rintro rfl
      rw [show high x ++ (p.first.core ++ (high x).reverse) =
          p.first.word (code (List.ofFn x)) from (reflect ok.2.2.1 _).symm]
      refine ⟨first_safe hb ok safe _,?_⟩
      rw [reflect ok.2.2.1,List.reverse_append,List.reverse_append,List.reverse_reverse]
      rw [List.append_assoc,← ok.2.2.1.2.1]

theorem diagonal (hb : 1 < b) {j : Nat} (pow : b = 2^(j+1)) (ok : Sound hb p)
    (data : Independent p.input left right h) (k : Nat) (le : k ≤ p.first.core.length)
    (same : p.first.core.length = p.input.core.length) :
    Diagonal hb (left+k) (right-k) h := by
  apply Leads.diagonal hb ok _ data k le same
  intro w
  rw [at_target]
  exact PowerBases.family pow _

theorem Diagonal.cover {hb : 1 < b} (cut : Diagonal hb left right h) (m : Nat) {n : Nat}
    (L R : Word b → Fin n → Prop)
    (ok : ∀ u v : Word b, 0 < lead u → u.length = left+h*m →
          v.length = right+h*m → ((∃ i, L u i ∧ R v i) ↔ Difference hb (value (u ++ v)))) :
    2^m ≤ n := by
  obtain ⟨hi,lo,sz,law⟩ := cut m
  have exactAt (x y) : (∃ i, L (hi x) i ∧ R (lo y) i) ↔ x = y :=
    (ok _ _ (sz x).1 (sz x).2.1 (sz y).2.2).trans (law x y)
  have self (x) := (exactAt x x).mpr rfl
  let choose (x) := Classical.choose (self x)
  have holds (x) : L (hi x) (choose x) ∧ R (lo x) (choose x) := Classical.choose_spec (self x)
  have inj : Function.Injective choose := by
    intro x y e
    exact (exactAt x y).mp ⟨choose x,(holds x).1,by rw [e]; exact (holds y).2⟩
  obtain ⟨xs,nd,len⟩ := many m
  have bound : (xs.map choose).Nodup := List.Pairwise.map choose (fun _ _ h eq => h (inj eq)) nd
  have le := bound.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map,List.length_finRange,len] using le

theorem Diagonal.nonregular {hb : 1 < b} (cut : Diagonal hb left right h) :
    ¬Regular b (Difference hb) := by
  rintro ⟨n,a,ok⟩
  apply Nat.not_le.mpr (Nat.lt_two_pow_self (n:=n))
  apply cut.cover n (fun u i => i = u.foldl a.update a.start)
    (fun v i => a.accept (v.foldl a.update i))
  intro u v pos _ _
  simpa only [List.foldl_append,exists_eq_left] using ok _ (u ++ v) (lead_append _ _ pos) rfl

#print axioms Intersection.diagonal
#print axioms Intersection.Diagonal.cover
#print axioms Intersection.Diagonal.nonregular
end Intersection
