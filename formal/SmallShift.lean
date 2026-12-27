import RecoverBound

/-! In any radix a nonpalindromic input of a shift of delay at
least two needs at least five places. -/
namespace SmallShift
open Middle PowerRoots Shift RecoverBase
set_option maxHeartbeats 4400000
variable {b r x i m a c e f k H y : Nat} {hb : 1<b}

abbrev pre (hb : 1<b) (x r i : Nat) := code (up hb x i) r
abbrev bit (hb : 1<b) (x r i : Nat) := up hb x i r
abbrev outerK (hb : 1<b) (x : Nat) := 1+low hb x 0

theorem reflectBit (s : Schedule hb x r) (ok : i≤width hb x) :
    down hb x i r=bit hb x r (width hb x-i) ∧
    code (down hb x i) r=pre hb x r (width hb x-i) :=
  ⟨(lowOfHigh s ok).2,(lowOfHigh s ok).1⟩

theorem second (s : Schedule hb x r) (len : 1<width hb x) :
    let z := finalSum hb x r 1
    let j := width hb x-2
    z+bit hb x r 2=b*bit hb x r 1+high hb x 2 ∧
    z+2=b*bit hb x r j+outerK hb x ∧
    z+b*(pre hb x r 1+pre hb x r j)=
      2^r*(bit hb x r 1+low hb x 1)+pre hb x r 2 := by
  have t := (history s len (Nat.le_refl r)).total
  have h := secondCol s len
  obtain ⟨u,a⟩ := reflectBit s (show 2≤width hb x by omega)
  rw [(firstPair s).2.2.1,a,←(nextBits s).1,Nat.add_zero] at t
  rw [u,←(nextBits s).1] at h
  have l := h.2.2.2.2.2.2.2.1
  have z := h.2.2.2.2.2.2.2.2
  dsimp only [finalSum,outerK,bit,pre]
  refine ⟨?_,?_,t⟩
  · rcases l with ⟨g,v⟩|⟨g,v⟩ <;> rw [g] <;> simp <;> omega
  · unfold bit at z
    rcases z with ⟨g,v⟩|⟨g,v⟩ <;> rw [g] <;> simp <;> omega

theorem lastPair (s : Schedule hb x r) :
    bit hb x r (width hb x-1)=1 ∧ pre hb x r (width hb x-1)=0 := by
  obtain ⟨a,k⟩ := reflectBit s (show 1≤width hb x from nonempty hb s.pos)
  exact ⟨a.symm.trans (nextBits s).2,k.symm.trans (firstPair s).2.2.1⟩

theorem across (hb : 1<b) (ok : i<width hb x) :
    high hb x i=low hb x (width hb x-1-i) := reflected _ ok

theorem pkBound (hb : 1<b) (x : Nat) : 0<outerK hb x ∧ outerK hb x≤b := by
  have a : low hb x 0<b := small hb _ _
  unfold outerK;omega

theorem eliminate (lo : 2≤m) (size : b=m*k) (eq : b+2=2*m+k) : k=2 := by
  rcases Nat.le_total k 2 with h|h
  · have z := Nat.mul_le_mul_right (2-k) lo
    rw [Nat.mul_sub_left_distrib m] at z
    omega
  · have z := Nat.mul_le_mul_right (k-2) lo
    rw [Nat.mul_sub_left_distrib m] at z
    omega

theorem three (_lo : 2≤m) (lim : 0<k) (size : b=m*k+a)
    (small : e≤1) (h : y+2=b*e+k) (t : y+b*(a+a)=m*(e+e)) :
    b=2*m := by
  have g := Nat.mul_le_mul_left m lim
  have z := Nat.mul_le_mul_left m small
  rw [Nat.mul_one] at g z
  rw [Nat.mul_add,Nat.mul_add] at t
  have az : a=0 := by
    apply Classical.byContradiction; intro hn
    have a1 := Nat.mul_le_mul_left b (show 1≤a by omega)
    rw [Nat.mul_one] at a1
    omega
  rw [az,Nat.mul_zero] at t
  by_cases eq : e=0
  · rw [eq,Nat.mul_zero] at h t
    rw [show k=2 by omega] at size;omega
  rw [show e=1 by omega,Nat.mul_one] at h t
  by_cases q : k≤2
  · have c := Nat.mul_le_mul_left m q
    omega
  have c := Nat.mul_le_mul_left m (show 2≤k by omega)
  omega

theorem four (lo : 2≤m) (lim : 0<k) (uk : k≤b) (size : b=m*k+a)
    (stay : a=0 → c=0) (cl : c<m) (small : e≤1) (smallf : f≤1) (digit : H<b)
    (h : y+f=b*e+H) (w : y+2=b*f+k) (t : y+b*(a+c)=m*(e+H)+c) :
    b=2*m := by
  have g := Nat.mul_le_mul_left m lim
  rw [Nat.mul_one] at g
  have both : f=e := by
    rcases (show f=0 ∨ f=1 by omega) with hf|hf <;>
      rcases (show e=0 ∨ e=1 by omega) with he|he <;>
      rw [hf,he] at h <;> rw [hf] at w <;>
      simp only [Nat.mul_zero,Nat.mul_one] at h w <;> omega
  subst f
  have neq (p : 0<a+c) : b≤b*(a+c) := by simpa using Nat.mul_le_mul_left b p
  by_cases z : e=0
  · rw [z,Nat.mul_zero] at h w
    have p := congrArg (m*·) (show e+H+2=k by omega)
    rw [Nat.mul_add] at p
    have az : a+c=0 := by
      apply Classical.byContradiction; intro no
      have := neq (by omega)
      omega
    rw [az,Nat.mul_zero] at t
    have q := eliminate lo (k:=k) (b:=b) (by omega) (by omega)
    rw [q] at size;omega
  rw [show e=1 by omega,Nat.mul_one] at h w
  rw [show e+H=k by omega] at t
  have az : a+c=0 := by
    apply Classical.byContradiction; intro no
    have := neq (by omega)
    have ap : 0<a := by by_cases t : a=0; have := stay t;omega;omega
    omega
  rw [az,Nat.mul_zero] at t
  rw [show k=2 by omega] at size;omega

theorem atMostFour (s : Schedule hb x r) (delay : 0<r) (len : width hb x≤4) :
    b=2^(r+1) := by
  have lo : 2≤2^r := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤r from delay)
  have size : b=2^r*outerK hb x + pre hb x r 1 := (firstPair s).1
  obtain ⟨lim,uk⟩ := pkBound hb x
  have q := nonempty hb s.pos
  have t := lastPair s
  have e : bit hb x r 1≤1 := bit_bound hb _ _
  rw [Nat.pow_succ']
  by_cases small : width hb x≤2
  · have m : low hb x 0=1 ∧ pre hb x r 1=0 := by
      rcases (show width hb x=1 ∨ width hb x=2 by omega) with h|h
      · have l := firstLast hb s.pos
        rw [h,lowMore hb s.pos 0,s.first] at l
        have a : pre hb x r (width hb x)=0 := congrArg Cut.a (rightEnd s)
        rw [h] at a
        exact ⟨l,a⟩
      · have a := across hb (show 1<width hb x by omega)
        rw [h] at a t
        exact ⟨a.symm.trans ((nextBits s).1.symm.trans t.1),t.2⟩
    unfold outerK at size
    rw [m.1,m.2,Nat.add_zero] at size
    omega
  obtain ⟨h,w,f⟩ := second s (by omega)
  rcases (show width hb x=3 ∨ width hb x=4 by omega) with g|g
  · have a := across hb (show 1<width hb x by omega)
    rw [g] at a t w f
    change high hb x 1=low hb x 1 at a
    change _ ∧ pre hb x r 2=0 at t
    rw [←a,←(nextBits s).1,t.2,Nat.add_zero] at f
    exact three lo lim size e w f
  · have a := across hb (show 2<width hb x by omega)
    rw [g] at a w f
    change high hb x 2=low hb x 1 at a
    rw [←a] at f
    have hist := history s (j:=1) (by omega) (Nat.le_refl r)
    have stay (az : pre hb x r 1=0) : pre hb x r 2=0 := by
      have z := (hist.stuck az).1 (firstPair s).2.2.1
      rw [(reflectBit s (i:=2) (by omega)).2,g] at z
      exact z
    exact four lo lim uk size stay hist.bounds.2.2.1 e (bit_bound hb _ _)
      (Middle.small hb _ _) h w f

theorem minimum (hb : 1<b) (pos : 0<x) (delay : 0<r)
    (hit : Ordinary.orbit b x (r+1)=b*x) (asym : Ordinary.rev b x≠x) :
    5≤Ordinary.width b x := by
  rw [Ordinary.width_eq hb]
  change 5≤width hb x
  by_cases len : width hb x≤4
  · exact (asym ((PalShift.criterion hb pos hit).mpr
      (atMostFour (schedule hb pos hit) delay len))).elim
  omega

#print axioms minimum
end SmallShift
