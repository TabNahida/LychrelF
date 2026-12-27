import MixedRead

/-! Distinct equal-cost codes give disjoint trajectories, without
assuming that the two trajectories take the same number of steps. -/
namespace Mixed
open Coded SwitchLayer SwitchStep SwitchOrbits
set_option maxHeartbeats 2100000
variable {b d N D t s : Nat} {ι : Type} {r : Phase b ι} {hb : 1<b}
variable {f : Nat → Phase b ι} {u v : Code ι}

theorem remove (hb : 1<b) (x y : Row b) (high : x.mid.high=y.mid.high)
    (k : Nat) (eq : x.mid.body hb (List.replicate k false) =
        y.mid.body hb (List.replicate k false)) : x.mid.word=y.mid.word := by
  induction k with
  | zero => exact eq
  | succ k ih =>
    simp only [List.replicate_succ,Center.body,Center.pad,high] at eq
    exact ih (cancel eq)

theorem readNum (m : Marked hb r d) (ok : r.outer.ok) (k : Nat)
    (eq : (r.row hb u).num hb (expand k [])=(r.row hb v).num hb (expand k [])) : u=v := by
  let x := r.row hb u
  let y := r.row hb v
  let w := expand k []
  have ox : x.ok := ok
  have oy : y.ok := ok
  change x.num hb w=y.num hb w at eq
  have h := congrArg (fun z => (digits hb z).length) eq
  rw [(numeral hb ox w).2.1,(numeral hb oy w).2.1] at h
  simp only [Row.encode,RunShell.PairBlock.wrap,toSlice,show y.edge=x.edge by rfl] at h
  have len : (x.mid.body hb w).length = (y.mid.body hb w).length := by omega
  have mid : value (x.mid.body hb w) = value (y.mid.body hb w) :=
    RunShell.cancel hb (p:=x.edge) (x:=toSlice (x.mid.body hb w))
      (y:=toSlice (y.mid.body hb w)) len eq
  have a := Ordinary.same_digits hb (u:=(x.mid.body hb w).reverse)
    (v:=(y.mid.body hb w).reverse) (by simp only [List.length_reverse,len]) mid
  have g := List.reverse_inj.mp a
  simp only [w,expand,List.append_nil] at g
  exact m.read (remove hb x y rfl k g)

def line (hb : 1<b) (f : Nat → Phase b ι) (u : Code ι) (t : Nat) :=
  (f t).row hb u

theorem align (hb : 1<b) (f : Nat → Phase b ι) (u v : Code ι) (t : Nat) :
    pads (line hb f u) t = pads (line hb f v) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pads,pads,ih];rfl

theorem together (hb : 1<b) (ok : Valid f) (w : (f 0).cost u=(f 0).cost v) :
    same hb (seed hb f u) (seed hb f v) := by
  intro t
  have e : (f t).cost u=(f t).cost v := by
    induction t with
    | zero => exact w
    | succ t ih => rw [← (ok t).2.agrees,← (ok t).2.agrees v,ih]
  have a := (f t).length hb u
  have c := (f t).length hb v
  unfold Center.width at a c
  have l : ((f t).row hb u).mid.word.length=((f t).row hb v).mid.word.length := by
    rw [show ((f t).row hb v).mid.long=((f t).row hb u).mid.long by rfl] at c
    omega
  have h (x) : Good (line hb f x) := ok.rows hb x
  change (digits hb (iterate hb ((line hb f u 0).num hb []) t)).length=
    (digits hb (iterate hb ((line hb f v 0).num hb []) t)).length
  rw [length_at hb (h u),length_at hb (h v),align hb f u v]
  unfold depth
  change 2*(f t).outer.edge.w+((f t).row hb u).mid.word.length+_ = _
  rw [l]
  rfl

def Recurs (hb : 1<b) (f : Nat → Phase b ι) :=
  ∀ t, ∃ k d, Marked hb (f (t+k)) d

theorem disjoint (hb : 1<b) (ok : Valid f) (marks : Recurs hb f)
    (w : (f 0).cost u=(f 0).cost v)
    (eq : iterate hb (seed hb f u) t=iterate hb (seed hb f v) s) : t=s ∧ u=v := by
  have e := synchronize hb (strict hb ok u).1 (strict hb ok v).1 (together hb ok w) eq
  subst s
  obtain ⟨k,d,h⟩ := marks t
  have a : iterate hb (seed hb f u) (t+k)=iterate hb (seed hb f v) (t+k) := by
    rw [iterate_sum,iterate_sum hb (seed hb f v),eq]
  have g (z) : Good (line hb f z) := ok.rows hb z
  change iterate hb ((line hb f u 0).num hb []) (t+k)=
    iterate hb ((line hb f v 0).num hb []) (t+k) at a
  rw [trace hb (g u),trace hb (g v),align hb f u v] at a
  exact ⟨rfl,readNum h (ok (t+k)).1 _ a⟩

theorem many (hb : 1<b) (ok : Valid f) (marks : Recurs hb f)
    (words : Fin N → Code ι) (inj : Function.Injective words)
    (cost : ∀ i, (f 0).cost (words i)=d)
    (room : 2*(f 0).outer.edge.w+d ≤ D+(if (f 0).outer.mid.long then 0 else 1)) :
    SwitchCount.Many hb D N := by
  have fit (i) : depth ((f 0).row hb (words i))+2*SwitchRead.weight
      ((f 0).row hb (words i)).mid.width [] ≤ D := by
    have h := ((f 0).length hb (words i)).trans (cost i)
    unfold Center.width at h
    unfold depth
    rw [SwitchRead.weight]
    simp only [Phase.row] at h ⊢
    cases l : (f 0).outer.mid.long <;> simp [l] at h room <;> omega
  have h (i) := lengths hb (ok.rows hb (words i)) [] D (fit i)
  let time (i) := Classical.choose (h i)
  refine ⟨fun i => iterate hb (seed hb f (words i)) (time i),?_,?_⟩
  · intro i
    exact ⟨suffix hb (ok.rows hb (words i)) [] _,Classical.choose_spec (h i)⟩
  · rintro i j ⟨n,k,eq⟩
    simp only [← iterate_sum] at eq
    exact inj (disjoint hb ok marks ((cost i).trans (cost j).symm) eq).2

#print axioms many
end Mixed
