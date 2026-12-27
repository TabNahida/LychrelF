import RecoverFraction

/-! At a fixed delay and width the high carry record determines
both the base and the input. -/
namespace RecoverBase
open Shift Middle ColumnTape
set_option maxHeartbeats 2500000
variable {b d x y r t i : Nat} {hb : 1<b} {hd : 1<d}

theorem sameInput (s : Schedule hb x r) (g : Schedule hb y r)
    (len : width hb x=width hb y)
    (same : record hb x r=record hb y r) : x=y := by
  have columns (i : Nat) (ok : i<width hb x) :
      finalSum hb x r i=finalSum hb y r i := by
    have tx := term (b:=b) (P:=(record hb x r).P (2^r)) (Q:=(record hb x r).Q (2^r))
      (m:=2^r) (Y:=finalSum hb x r) (outer s).1 (fun _ l => recurrence s l) ok
    have ty := term (b:=b) (P:=(record hb y r).P (2^r)) (Q:=(record hb y r).Q (2^r))
      (m:=2^r) (Y:=finalSum hb y r) (outer g).1 (fun _ l => recurrence g l)
      (by rw [←len];exact ok : i<width hb y)
    rw [same,←ty] at tx
    have nonzero : (((2^r:Nat):Int)^i) ≠ 0 := by
      rw [←Int.natCast_pow]
      have h := Nat.pow_pos (Nat.two_pow_pos r) (n:=i)
      omega
    exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left nonzero tx)
  have highs (j : Nat) (ok : j<width hb x) : high hb x j=high hb y j := by
    have a := left s ok
    have c := left g (show j<width hb y by omega)
    have p : prev (finalSum hb x r) j=prev (finalSum hb y r) j := by
      cases j with
      | zero => rfl
      | succ j => exact columns j (by omega)
    rw [same,p] at a
    omega
  have lows (j : Nat) (ok : j<width hb x) : low hb x j=low hb y j := by
    let i := width hb x-1-j
    have hi : i<width hb x := by unfold i;omega
    have a := highs i hi
    unfold high at a
    rw [reflected _ hi,reflected _ (show i<(Coded.digits hb y).length from
      (show i<width hb y by omega))] at a
    change low hb x (width hb x-1-i)=low hb y (width hb y-1-i) at a
    rw [←len,show width hb x-1-i=j by unfold i;omega] at a
    exact a
  have h := equal (b:=b) (d:=width hb x) (u:=low hb x) (v:=low hb y) lows
  rw [represent hb x,len,represent hb y] at h
  exact h

theorem outside (hb : 1<b) (w : Coded.Word b) (h : w.length<i) : carry w i=0 := by
  cases i with
  | zero => rfl
  | succ i =>
    have small := bit_bound hb w i
    have a : atPos w i=0 := by simp [atPos,List.getElem?_eq_none (by omega : w.length≤i)]
    have c : atPos w.reverse i=0 := by
      simp [atPos,List.getElem?_eq_none (by simpa using (show w.length≤i by omega) :
        w.reverse.length≤i)]
    rw [carry,a,c,Nat.zero_add,Nat.div_eq_of_lt (by omega)]

theorem lowOfHigh (s : Schedule hb x r) (ok : i≤width hb x) :
    (record hb x r).f i = (record hb x r).a (width hb x-i) ∧
    (record hb x r).v i = (record hb x r).u (width hb x-i) := by
  have h (t : Nat) (lt : t≤r) :
      down hb x i t=up hb x (width hb x-i) t := by
    unfold down up lower upper
    rw [s.widths _ lt,show width hb x-(width hb x-i)=i by omega]
  refine ⟨?_,h _ (by omega)⟩
  change code (down hb x i) r=code (up hb x (width hb x-i)) r
  suffices ∀ t, t≤r → code (down hb x i) t=code (up hb x (width hb x-i)) t from this _ (by omega)
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih => rw [code,code,h t (by omega),ih (by omega)]

theorem past (s : Schedule hb x r) (ok : width hb x<i) :
    (record hb x r).a i=0 ∧ (record hb x r).f i=0 ∧
    (record hb x r).u i=0 ∧ (record hb x r).v i=0 := by
  have h (t : Nat) (lt : t≤r) : up hb x i t=0 := by
    rw [up,upper,s.widths _ lt,Nat.sub_eq_zero_of_le (by omega)]
    rfl
  have l (t : Nat) (lt : t≤r) : down hb x i t=0 := by
    apply outside hb
    change width hb (atTime b x t)<i
    rw [s.widths _ lt];omega
  exact ⟨codeZero fun t lt => h t (by omega),codeZero fun t lt => l t (by omega),
    h _ (by omega),l _ (by omega)⟩

theorem extensional (s : Schedule hb x r) (g : Schedule hd y r)
    (len : width hb x=width hd y)
    (same : ∀ i, i≤width hb x → (record hb x r).a i=(record hd y r).a i ∧
      (record hb x r).u i=(record hd y r).u i) : record hb x r=record hd y r := by
  have all (i : Nat) :
      (record hb x r).a i=(record hd y r).a i ∧
      (record hb x r).f i=(record hd y r).f i ∧
      (record hb x r).u i=(record hd y r).u i ∧
      (record hb x r).v i=(record hd y r).v i := by
    by_cases h : i≤width hb x
    · obtain ⟨a,u⟩ := same _ h
      obtain ⟨f,v⟩ := lowOfHigh s h
      obtain ⟨l,w⟩ := lowOfHigh g (show i≤width hd y by omega)
      rw [←len] at l w
      obtain ⟨q,z⟩ := same (width hb x-i) (by omega)
      exact ⟨a,f.trans (q.trans l.symm),u,v.trans (z.trans w.symm)⟩
    have a := past s (show width hb x<i by omega)
    have c := past g (show width hd y<i by omega)
    omega
  have aux (a b : Record) (h : a.a=b.a) (f : a.f=b.f) (u : a.u=b.u) (v : a.v=b.v) :
      a=b := by
    cases a
    cases b
    simp only at *
    subst_vars
    rfl
  exact aux _ _ (funext fun i => (all i).1) (funext fun i => (all i).2.1)
    (funext fun i => (all i).2.2.1) (funext fun i => (all i).2.2.2)

theorem injective (s : Schedule hb x r) (g : Schedule hd y r)
    (delay : 0<r) (len : width hb x=width hd y)
    (same : ∀ i, i≤width hb x → (record hb x r).a i=(record hd y r).a i ∧
      (record hb x r).u i=(record hd y r).u i) : b=d ∧ x=y := by
  have z := extensional s g len same
  have eq : b=d := by
    by_cases h : 1<width hb x
    · have a := recover s h delay
      have c := recover g (by omega) delay
      dsimp only at a c
      rw [z,len,c] at a
      omega
    have unit {v w : Nat} {hv : 1<v} (a : Schedule hv w r) (size : width hv w≤1) :
        v=2^(r+1) := by
      have t := nonempty hv a.pos
      have e := firstLast hv a.pos
      rw [show width hv w=1 by omega,lowMore hv a.pos 0,a.first] at e
      obtain ⟨f,_,_,_⟩ := firstPair a
      have k : code (up hv w (width hv w)) r=0 := congrArg Cut.a (rightEnd a)
      rw [show width hv w=1 by omega] at k
      rw [e,k,Nat.add_zero] at f
      rw [Nat.pow_succ]
      exact f
    exact (unit s (by omega)).trans (unit g (by omega)).symm
  subst d
  exact ⟨rfl,sameInput s g len z⟩

#print axioms injective
end RecoverBase
