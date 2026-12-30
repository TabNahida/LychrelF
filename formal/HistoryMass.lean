import HistoryFree
import ParentCounts

/-! The whole first preimage of a frame member consists of roots.
The free opposing words contribute their own independent product. -/
namespace HistoryMass
open History HistoryFree CenterParents ParentCounts CenterTransfer ParentBands Ordinary
set_option maxHeartbeats 3200000

def mass (n x : Nat) := prod n (x/10^n) (x%10^n)

variable {n x y w m a b u v r : Nat}

theorem divide (l : x < 10^(2*(w+m))) :
    mass (w+m) x = prod w (x/10^(w+2*m)) (x%10^w) * mass m (center w (2*m) x) := by
  have high : x/10^(w+m) < 10^(w+m) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_add, ← Nat.two_mul]
    exact l
  rw [mass,prod_split w m _ _ high,
    Nat.div_div_eq_div_mul,← Nat.pow_add,show w+m+m=w+2*m by omega,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show w≤w+m by omega))]
  have a : center w (2*m) x/10^m=x/10^(w+m)%10^m := by
    rw [center,Nat.two_mul,Nat.pow_add 10 m m,Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul,← Nat.pow_add]
  have c : center w (2*m) x%10^m=x%10^(w+m)/10^w := by
    rw [center,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show m≤2*m by omega)),
      ← Nat.mod_mul_right_div_self,← Nat.pow_add]
  rw [mass,a,c]

theorem inserted (ha : a<10^w) (hb : b<10^w) (hu : u<10^(2*m)) :
    mass (w+m) (fill 10 w a b (2*m) u) = prod w a b * mass m u := by
  have l := packed_lt ha hb hu
  rw [show w+2*m+w=2*(w+m) by omega] at l
  rw [divide l,centered hb hu,fill,Nat.pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_comm _ (10^w),Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hb,
    Nat.add_zero,Nat.mul_comm a,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hu,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]

theorem product (hu : u<10^r) (hv : v<10^r) :
    mass (22+(r+45)) (seed r u v) =
      1160295330506612844169254666240000000000 * prod r u v := by
  have ok : legal 10 22 f0.a f0.b := by unfold legal; decide +kernel
  have z : f0.z < 10^90 := by decide +kernel
  let inside := fill 10 r u v 90 f0.z
  have small : inside < 10^(2*(r+45)) := by
    rw [show 2*(r+45)=r+90+r by omega]
    exact packed_lt hu hv z
  change mass (22+(r+45)) (fill 10 22 f0.a f0.b (r+90+r) inside) = _
  rw [show r+90+r=2*(r+45) by omega,inserted ok.2.2.1 ok.2.2.2 small]
  change _ * mass (r+45) (fill 10 r u v (2*45) f0.z) = _
  rw [inserted (m:=45) hu hv z,Nat.mul_comm (prod r u v), ← Nat.mul_assoc]
  congr 1

theorem fullWeight (r : Nat) : prod r 0 (10^r-1)=10^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have b := Nat.pow_pos (n:=r) (by decide : 0<10)
    rw [prod,Nat.zero_div,Nat.zero_add,Nat.zero_mod,Nat.pow_succ,
      show (10^r*10-1)%10=9 by omega,show (10^r*10-1)/10=10^r-1 by omega,ih,
      show mult false 9=10 by decide,Nat.mul_comm]

theorem digits (h : Ends n x w a b) :
    x/10^(n-1)=a/10^(w-1) ∧ x%10=b%10 := by
  have len := h.len
  have pos := h.legal.1
  rw [← h.hi,← h.lo,Nat.div_div_eq_div_mul,← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show 1≤w from pos)),
    show n-w+(w-1)=n-1 by omega]
  exact ⟨rfl,rfl⟩

theorem halve (e : edges (2*n) x=1) :
    mass (n+1) x = 2 * counted true (n+1) x := by
  rw [mass,← inner,counted,counted,e]
  rw [show mult false 1=2 by decide,show mult true 1=1 by decide,Nat.one_mul]

theorem anchors (hu : u<10^r) (hv : v<10^r) :
    let x := seed r u v
    proper (2*(66+r+1)) x ∧ edges (2*(66+r)) x = 1 ∧
    forced (2*(66+r+1)) (orbit 10 x 1) ∧ orbit 10 x 1%10 = 1 := by
  have h0 : f0.atWord (f0.w+r) (seed r u v) :=
    Frame.initial (by unfold legal; decide +kernel) (by decide +kernel) hu hv
  have h1 : f1.atWord (f0.w+r+1) (orbit 10 (seed r u v) 1) :=
    Frame.step (g:=0) h0 (by unfold Frame.transition legal; decide +kernel)
  have e0 := h0.1
  have e1 := h1.1
  rw [show f0.w+r+f0.m+(f0.w+r)=2*(66+r+1) by
    change 22+r+90+(22+r)=2*(66+r+1); omega] at e0
  rw [show f0.w+r+1+f1.m+(f0.w+r+1)=2*(66+r+1) by
    change 22+r+1+88+(22+r+1)=2*(66+r+1); omega] at e1
  refine ⟨e0.proper,?_,same ?_ e1.proper.2,(digits e1).2⟩
  · rw [edges,show 2*(66+r)+1=2*(66+r+1)-1 by omega,(digits e0).1,(digits e0).2]
    rfl
  · rw [← Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),(digits e1).1]
    exact Nat.le_refl 2

def factor := 580147665253306422084627333120000000000

def Maximal (n y : Nat) :=
  proper n y ∧ root y ∧
  (∀ t, t≤11 → orbit 10 y t ≠ rev 10 (orbit 10 y t)) ∧
  ∀ t, t≤11 → ∀ z d, orbit 10 z d=orbit 10 y t → d≤t

theorem consequence (hu : u<10^r) (hv : v<10^r)
    (e : orbit 10 y 1=orbit 10 (seed r u v) 1) : Maximal (134+2*r) y := by
  obtain ⟨_,_,width,low⟩ := anchors hu hv
  obtain ⟨_,avoid,depth⟩ := free r u v hu hv
  have hw := width y e
  rw [show 2*(66+r+1)=134+2*r by omega] at hw
  have hp : 0 < y := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hw.1
  have neq : y ≠ rev 10 y := by
    rw [← e] at low
    intro h
    rw [orbit,orbit,← h] at low
    omega
  have lim (t : Nat) (l : t≤11) (z d : Nat) (eq : orbit 10 z d=orbit 10 y t) : d≤t := by
    cases t with
    | zero =>
      have p := (later (t:=1) eq rfl rfl).trans e
      have := depth 1 (by decide) z (d+1) p
      omega
    | succ t =>
      exact depth _ l z d (eq.trans (later (t:=t) e (by omega) (by omega)))
  refine ⟨hw,⟨hp,neq,?_⟩,?_,lim⟩
  · rintro ⟨z,_,p⟩
    have := lim 0 (by decide) z 1 p
    omega
  · rintro (_|t) l
    · exact neq
    · rw [later (t:=t) e (show 1+t=t+1 by omega) (show 1+t=t+1 by omega)]
      exact avoid _ l

theorem census (hu : u<10^r) (hv : v<10^r) :
    let x := seed r u v
    ∃ xs : List Nat, xs.Nodup ∧ xs.length = factor * prod r u v ∧
      (∀ y, y ∈ xs ↔ 0 < y ∧ orbit 10 y 1=orbit 10 x 1) ∧
      ∀ y, y ∈ xs → Maximal (134+2*r) y ∧ orbit 10 y 11=orbit 10 x 11 := by
  obtain ⟨size,e,width,_⟩ := anchors hu hv
  obtain ⟨xs,nd,len,mem⟩ := ParentCounts.census size width
  have m := halve e
  have p := product hu hv
  rw [show 22+(r+45)=66+r+1 by omega,m] at p
  refine ⟨xs,nd,?_,mem,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [len,p,← Nat.mul_assoc]
    rfl
  · intro y hy
    have eq := ((mem y).mp hy).2
    exact ⟨consequence hu hv eq,later (t:=10) eq rfl rfl⟩

theorem amount (r : Nat) :
    let x := seed r 0 (10^r-1)
    ∃ xs : List Nat, xs.Nodup ∧ xs.length = factor * 10^r ∧
      (∀ y, y ∈ xs ↔ 0 < y ∧ orbit 10 y 1=orbit 10 x 1) ∧
      ∀ y, y ∈ xs → Maximal (134+2*r) y ∧ orbit 10 y 11=orbit 10 x 11 := by
  have pos := Nat.pow_pos (n:=r) (by decide : 0<10)
  have c := census pos (v:=10^r-1) (by omega)
  rw [fullWeight] at c
  exact c

#print axioms census
#print axioms amount

end HistoryMass
