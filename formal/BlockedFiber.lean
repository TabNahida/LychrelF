import AncestorCut
import RootCount

/-! A finite prefix test for an entire generation of positive-time
ancestors. A large outer sum forces the input width of an overflowing
addition. A blocked prefix then rules out every second generation. -/
namespace BlockedFiber
open Coded Middle AncestorCut ImagePairs PowerBases
variable {b : Nat} (hb : 1 < b)
set_option maxHeartbeats 8000000
set_option maxRecDepth 12288

theorem forced {u : Nat} (len : 0 < width hb u)
    (big : b+2 ≤ pair hb u 0) :
    upper hb u 0 = 1 ∧ 1 < low hb (next b u) 0 := by
  have k := PowerRoots.col hb (j:=0) len
  unfold PowerRoots.Col at k
  have z : lower hb u 0 = 0 := rfl
  omega

theorem parents {u : Nat} {p : List Nat}
    (len : p.length < width hb u) (big : b+2 ≤ pair hb u 0)
    (seen : reads hb u 0 p) (bad : blocked b p = true)
    {x : Nat} (hit : next b x = next b u) :
    width hb x = width hb u ∧ ∀ n, next b n ≠ x := by
  obtain ⟨hi,lo⟩ := forced hb (by omega) big
  have up := grows hb u (positive hb (by omega))
  have wu := up.1
  rw [hi] at wu
  have bound := length_step hb x
  rw [hit] at bound
  have pos : 0 < width hb x := by omega
  have top : upper hb x 0 = 1 := by
    have bit : upper hb x 0 ≤ 1 := bit_bound hb _ _
    by_cases two : upper hb x 0 = 1
    · exact two
    have h0 : upper hb x 0 = 0 := by omega
    have k := PowerRoots.col hb (j:=0) pos
    unfold PowerRoots.Col at k
    rw [hit,h0,Nat.add_zero,up.2 hi] at k
    have z : lower hb x 0 = 0 := rfl
    omega
  have wx := (grows hb x (positive hb pos)).1
  rw [hit,top,wu] at wx
  refine ⟨by omega,excludes hb bad (by omega) ?_⟩
  intro i h
  have z := (PowerRoots.same hb hit (top.trans hi.symm) i (by omega) (by omega)).1
  simpa only [Nat.zero_add,z] using seen i h

def census (D N y : Nat) :=
  Ordinary.width b y = D+1 ∧ Lychrel hb y ∧
    ∃ g : Fin N → Nat, Function.Injective g ∧
      (∀ i, Ordinary.width b (g i) = D ∧ Lychrel hb (g i) ∧
        ∀ n, next b n ≠ g i) ∧
      (∀ x t, Ordinary.orbit b x t = y ↔ (t=0 ∧ x=y) ∨ (t=1 ∧ ∃ i, g i = x))

theorem complete {u : Nat} {p : List Nat} {qs : List Nat} {m : Word b}
    (len : p.length < width hb u) (big : b+2 ≤ pair hb u 0)
    (seen : reads hb u 0 p) (bad : blocked b p = true)
    (short : m.length ≤ 1) (wide : width hb u = span m qs)
    (many : 0 < count b qs 1) (odd : oddSum qs = true)
    (eqv : next b u = image m qs) (safe : Lychrel hb u) :
    census hb (span m qs) (count b qs 1) (next b u) := by
  have good := RootCount.forward hb safe
  have all := fiber hb short qs many odd (eqv ▸ good)
  rw [← eqv] at all
  obtain ⟨g,inj,strict,onto⟩ := all
  refine ⟨?_,good,g,inj,?_,?_⟩
  · rw [Ordinary.width_eq hb]
    change width hb (next b u) = _
    rw [(grows hb u safe.1).1,(forced hb (by omega) big).1,wide]
  · intro i
    obtain ⟨w,hit⟩ := (onto (g i)).mpr ⟨i,rfl⟩
    exact ⟨w,strict i,(parents hb len big seen bad (x:=g i) hit).2⟩
  · intro x t
    constructor
    · intro hit
      match t with
      | 0 => exact Or.inl ⟨rfl,hit⟩
      | 1 =>
        have wx := (parents hb len big seen bad (x:=x) hit).1
        exact Or.inr ⟨rfl,(onto x).mp ⟨(Ordinary.width_eq hb _).trans (wx.trans wide),hit⟩⟩
      | t+2 =>
        have f := parents hb len big seen bad (x:=Ordinary.orbit b x (t+1)) hit
        exact (f.2 (Ordinary.orbit b x t) rfl).elim
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,ex⟩)
      · rfl
      · exact ((onto x).mpr ex).2

def outerSums (f : Frame) := List.zipWith (· + ·) f.x f.y.reverse

theorem see {f : Frame} (ok : f.ok b) (k : Nat) :
    reads hb (f.num b k) 0 (outerSums f) := by
  intro i hi
  simp only [outerSums,List.length_zipWith] at hi
  have a : i < f.x.length := by omega
  have d : i < f.y.reverse.length := by omega
  simp only [Nat.zero_add,pair,high,low,RootCount.form ok,List.reverse_reverse,
    atPos,← List.getElem?_map,Frame.word,RunCertificate.word,List.map_reverse,
    List.map_append,decode_word hb ok.1,decode_word hb ok.2.2.1,
    List.reverse_append,List.append_assoc]
  rw [List.getElem?_append_left a,List.getElem?_append_left d,
      outerSums,List.getElem?_zipWith,List.getElem?_eq_getElem a,List.getElem?_eq_getElem d]
  simp [Nat.add_comm]

theorem route {first x : RunCertificate.Row} {h : Nat} {xs : List RunCertificate.Row}
    (legal : first.legal b)
    (path : RunCertificate.chain b h first x xs = true) (k : Nat)
    (family : Lychrel hb (first.num b (k+h))) : Lychrel hb (x.num b k) := by
  obtain ⟨join,avoid⟩ := RunCertificate.traverse hb legal path k
  apply (Ordinary.equivalence hb _).mpr
  refine ⟨(RunCertificate.meaning hb (RunCertificate.legal path) k).1,?_⟩
  intro t
  by_cases lt : t ≤ xs.length
  · rw [Ordinary.orbit_eq hb]
    exact avoid t lt
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show xs.length+1 ≤ t by omega)
    clear lt
    have eq : Ordinary.orbit b (x.num b k) (xs.length+1+j) =
        Ordinary.orbit b (first.num b (k+h)) j := by
      induction j with
      | zero => rw [Nat.add_zero,Ordinary.orbit_eq hb,join]; rfl
      | succ j ih => exact congrArg (next b) ih
    rw [eq]
    exact ((Ordinary.equivalence hb _).mp family).2 j

theorem castRow {f : Frame} {p : RunCertificate.Row} (ok : f.ok b) (k : Nat)
    (l : PowerBases.read b f.x = p.x) (m : PowerBases.read b f.z = p.z)
    (r : PowerBases.read b f.y = p.y) (h : (digit hb f.high).val = p.r)
    (a : (digit hb (!f.high)).val = p.s)
    (zc : f.z.length = p.l) (yc : f.y.length = p.w) :
    f.num b k = p.num b k := by
  have t := RunCertificate.evaluate hb p (asWord hb f.x) (asWord hb f.z) (asWord hb f.y)
    (digit hb f.high) (digit hb (!f.high)) ((read_word hb ok.1).trans l)
    ((read_word hb ok.2.1).trans m) ((read_word hb ok.2.2.1).trans r) h a
    (by simpa [asWord] using zc) (by simpa [asWord] using yc) k
  change _ = (b-1)*value (f.word hb k) at t
  rw [RunCertificate.Row.num,t,PowerBases.evaluate hb ok.1 ok.2.1 ok.2.2.1,
      Nat.mul_comm,Nat.mul_div_cancel _ (by omega)]

theorem productCount (xs ys : List Nat) :
    count b (xs ++ ys) 0 = count b xs 0 * count b ys 0 := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => simp only [List.cons_append,count,ih,Nat.mul_assoc]

theorem whole {f : Frame} {m : Word b} {qs : List Nat} {q : Nat} {ps : List Nat}
    (ok : f.ok b) (high : f.high = true)
    (core : RootCount.Joined (asWord hb f.z) m qs) (short : m.length ≤ 1)
    (sum : outerSums f = q::ps) (large : b+2 ≤ q) (odd : q%2 = 1)
    (bad : blocked b (outerSums f) = true)
    (many : 0 < count b (q::(ps ++ qs)) 1)
    (k : Nat) (safe : Lychrel hb (f.num b k)) :
    census hb (f.x.length + f.z.length + f.y.length + 2*k)
      (count b (q::(ps ++ qs)) 1 * b^k) (next b (f.num b k)) := by
  let sums := outerSums f ++ (List.replicate k (b-1) ++ qs)
  have j : RootCount.Joined (f.word hb k) m sums := by
    have r := RootCount.shell hb (l:=f.x) (s:=f.y.reverse) ok.1
      (by simpa [allowed] using ok.2.2.1) (by simp [ok.2.2.2.2.1]) (RootCount.neutral hb core k)
    have rev : (asWord hb f.y.reverse).reverse = asWord hb f.y := by simp [asWord]
    rw [rev] at r
    simpa only [Frame.word,RunCertificate.word,high,Bool.not_true,List.append_assoc,
      sums,outerSums] using r
  have a : width hb (f.num b k) = f.x.length + f.z.length + f.y.length + 2*k :=
    (Ordinary.width_eq hb _).symm.trans (actual hb ok k).2.2.2
  have wide : width hb (f.num b k) = span m sums := by
    rw [width,RootCount.form ok,List.length_reverse,j.1]
  have valueEq : next b (f.num b k) = image m sums := by
    unfold next
    rw [Ordinary.reversal hb,RootCount.form ok,← j.2,mirrorSum,
      PowerBases.evaluate hb ok.1 ok.2.1 ok.2.2.1]
  have size : count b sums 1 = count b (q::(ps ++ qs)) 1 * b^k := by
    simp only [sums,sum,List.cons_append,count,productCount (b:=b) ps,
      RootCount.multi hb]
    ac_rfl
  have len : (outerSums f).length < width hb (f.num b k) := by
    rw [a]
    have l : (outerSums f).length = f.x.length := by
      simp [outerSums,ok.2.2.2.2.1]
    rw [sum,List.length_cons] at l
    rw [sum,List.length_cons]
    have := ok.2.2.2.2.1
    omega
  have seen := see hb ok k
  have big := seen 0 (by rw [sum]; simp)
  simp only [sum,List.getElem?_cons_zero,Option.some.injEq,Nat.zero_add] at big
  have res := complete hb len (by omega) seen bad short wide
    (by rw [size]; exact Nat.mul_pos many (Nat.pow_pos (by omega)))
    (by simp [sums,sum,oddSum,odd]) valueEq safe
  rw [size,← wide,a] at res
  exact res

end BlockedFiber
