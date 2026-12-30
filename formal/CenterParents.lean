import CenterTransfer

/-! Recovering the middle of an unrestricted decimal predecessor.
The parent need not agree with the reference word at either end.
Equality modulo a power of ten fixes each pair sum modulo ten.
The size of the discrepancy at the other end selects the unique lift. -/
namespace CenterParents
open CenterTransfer RunCertificate Coded Ordinary
set_option maxHeartbeats 1400000

variable {d n x y w m : Nat}

def center (w m y : Nat) := y/10^w%10^m

theorem center_zero (a c : Nat) (lo : c < 10^w) :
    center w m (fill 10 w a c m 0) = 0 := by
  rw [center,fill,Nat.mul_comm _ (10^w),Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt lo,Nat.add_zero,Nat.mul_mod_left]

theorem shrink (y w m : Nat) :
    center w m (center 1 (w+m+w) y) = center (w+1) m y := by
  unfold center
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (by omega)),
      Nat.pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.pow_succ' (n:=w)]

theorem bounds (length : n ≤ 2^d) (sm : x < 10^n) :
    key 10 d n x < 2*10^n := by
  obtain ⟨v,h,e⟩ := EndpointGrowth.fixed_width (by decide : 1 < 10) n x sm
  have t := EndpointGrowth.word_bound (by decide : 1 < 10) v.reverse
  rw [List.length_reverse,h] at t
  rw [key, ← e, fixed_correct (by decide : 1 < 10) length v h]
  omega

theorem wrapKey {d n i j x : Nat} (len : n+2 ≤ 2^d) (hi : i < 10)
    (hj : j < 10) (small : x < 10^n) :
    key 10 d (n+2) ((i*10^n+x)*10+j) = (i+j)*(10^(n+1)+1)+10*key 10 d n x ∧
    key 10 d n x < 2*10^n := by
  obtain ⟨w,l,v⟩ := EndpointGrowth.fixed_width (by decide : 1 < 10) n x small
  let p : Pair 10 := ⟨[⟨i,hi⟩],[⟨j,hj⟩]⟩
  have full : (p.wrap w).length = n+2 := by simp [Pair.wrap,p,l]
  have a := fixed_correct (by decide : 1 < 10) len _ full
  have b := fixed_correct (by decide : 1 < 10) (by omega : n ≤ 2^d) _ l
  have c := EndpointGrowth.word_bound (by decide : 1 < 10) w.reverse
  rw [List.length_reverse,l] at c
  have val := val_wrap p w rfl
  have sum := sum_wrap p w rfl
  have ke : key 10 d (n+2) (value (p.wrap w)) = mirrorSum (p.wrap w) := by
    rw [key,a,mirrorSum]
  have kv : key 10 d n x = mirrorSum w := by
    rw [← v,key,b,mirrorSum]
  rw [sum,val,← kv] at ke
  simp [p,value,fromLow] at ke
  rw [l,show fromLow w.reverse = x from v] at ke
  constructor
  · rw [ke,Nat.pow_succ]
    grind
  · rw [kv,mirrorSum,v]
    omega

def edges (n x : Nat) := x/10^(n+1)+x%10

theorem peel (len : n+2 ≤ 2^d) (sm : x < 10^(n+2)) :
    key 10 d (n+2) x =
      edges n x*(10^(n+1)+1)+10*key 10 d n (center 1 n x) ∧ edges n x ≤ 18 := by
  have top : x/10^(n+1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm,← Nat.pow_succ]
    exact sm
  have bot := Nat.mod_lt x (by decide : 0 < 10)
  have decomp : (x/10^(n+1)*10^n + x/10%10^n)*10+x%10 = x := by
    rw [Nat.pow_succ,Nat.mul_comm (10^n),← Nat.div_div_eq_div_mul,
        Nat.mul_comm _ (10^n),Nat.div_add_mod,Nat.mul_comm,Nat.div_add_mod]
  have h := wrapKey len top bot (Nat.mod_lt (x/10) (Nat.pow_pos (by decide)))
  rw [decomp] at h
  exact ⟨h.1, by unfold edges; omega⟩

theorem force {r s p q B : Nat} (rBound : r < 10*B) (sBound : s < 10*B)
    (eq : p*(10*B+1)+10*r = q*(10*B+1)+10*s) : r=s := by
  have h := congrArg (· % 10) eq
  simp [Nat.add_mod,Nat.mul_mod] at h
  have le (a b : Nat) (small : a+10 ≤ b) :
      a*(10*B+1)+100*B < b*(10*B+1) := by
    have h := Nat.mul_le_mul_right (10*B+1) small
    rw [Nat.add_mul] at h
    omega
  by_cases l : p+10 ≤ q
  · have := le p q l
    omega
  by_cases u : q+10 ≤ p
  · have := le q p u
    omega
  have : p=q := by omega
  subst q
  omega

theorem cut {f g : Nat} (len : w+m+w ≤ 2^d) (xs : x < 10^(w+m+w))
    (ys : y < 10^(w+m+w)) (sf : f ≤ 8*10^m) (sg : g ≤ 8*10^m)
    (eq : key 10 d (w+m+w) x+f*10^w = key 10 d (w+m+w) y+g*10^w) :
    key 10 d m (center w m x)+f = key 10 d m (center w m y)+g := by
  induction w generalizing x y with
  | zero =>
    simp only [Nat.zero_add,Nat.add_zero,Nat.pow_zero,Nat.mul_one] at xs ys eq
    simpa only [center,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt xs,Nat.mod_eq_of_lt ys] using eq
  | succ w ih =>
    rw [show w+1+m+(w+1) = (w+m+w)+2 by omega] at len xs ys eq
    have l : w+m+w ≤ 2^d := by omega
    have sub (z : Nat) : center 1 (w+m+w) z < 10^(w+m+w) :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    have fit {a : Nat} (small : a ≤ 8*10^m) (z : Nat) :
        key 10 d (w+m+w) (center 1 (w+m+w) z)+a*10^w < 10*10^(w+m+w) := by
      have t := Nat.mul_le_mul_right (10^w) small
      rw [Nat.mul_assoc,← Nat.pow_add] at t
      have r := Nat.pow_le_pow_right (by decide : 0 < 10) (show m+w ≤ w+m+w by omega)
      have := bounds l (sub z)
      omega
    rw [(peel len xs).1,(peel len ys).1,Nat.pow_succ' (n:=w+m+w),Nat.pow_succ 10 w,
        ← Nat.mul_assoc f,← Nat.mul_assoc g,Nat.mul_comm (f*10^w) 10,Nat.mul_comm (g*10^w) 10,
        Nat.add_assoc _ _ (10*(f*10^w)),Nat.add_assoc _ _ (10*(g*10^w)), ← Nat.left_distrib,← Nat.left_distrib] at eq
    have h := ih l (sub x) (sub y) (force (fit sf x) (fit sg y) eq)
    rwa [shrink,shrink] at h

theorem unpad {e : Nat} (len : n ≤ 2^d) (short : n ≤ 2^e) (sm : x < 10^n) :
    key 10 d n x = key 10 e n x := by
  obtain ⟨v,h,a⟩ := EndpointGrowth.fixed_width (by decide : 1 < 10) n x sm
  rw [← a,key,key,fixed_correct (by decide : 1 < 10) len v h,
      fixed_correct (by decide : 1 < 10) short v h]

theorem emptyKey (d : Nat) : key 10 d 0 0 = 0 := by
  rw [unpad (Nat.zero_le _) (by decide : 0 ≤ 2^4) (by decide)]
  decide +kernel

theorem zeroKey (len : n ≤ 2^d) : key 10 d n 0 = 0 := by
  let z : Fin 10 := ⟨0,by decide⟩
  have e := fixed_correct (by decide : 1 < 10) len (List.replicate n z) (List.length_replicate ..)
  rw [List.reverse_replicate,zeros _ z rfl] at e
  rw [key,e]

theorem singleKey (d : Nat) (lo : x < 10) : key 10 d 1 x = 2*x := by
  let v : Word 10 := [⟨x,lo⟩]
  have h := fixed_correct (by decide : 1 < 10)
    (show 1 ≤ 2^d from Nat.two_pow_pos _) v rfl
  simp [v,value,fromLow] at h
  rw [key,h]
  omega

/-- Test membership in the image of a padded reverse-and-add step.
Only two possible outer sums ever need to be considered. -/
def possible : Nat → Nat → Bool
  | 0, t => decide (t=0)
  | 1, t => decide (t%2=0 ∧ t<20)
  | n+2, t =>
    let test := fun q =>
      let p := q*(10^(n+1)+1)
      decide (q ≤ 18 ∧ p ≤ t) && possible n ((t-p)/10)
    test (t%10) || test (t%10+10)

theorem pairs {P : Nat → Prop} (zero : P 0) (one : P 1)
    (more : ∀ k, P k → P (k+2)) (k : Nat) : P k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact zero
    | 1 => exact one
    | j+2 => exact more j (ih j (by omega))

theorem possible_iff (len : n ≤ 2^d) (t : Nat) :
    possible n t = true ↔ ∃ z, z < 10^n ∧ key 10 d n z = t := by
  induction n using pairs generalizing t with
  | zero =>
    simp only [possible,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨0,by decide,(emptyKey d).trans h.symm⟩
    · rintro ⟨z,sm,eq⟩
      rw [show z=0 by omega,emptyKey] at eq
      exact eq.symm
  | one =>
    simp only [possible,decide_eq_true_eq]
    constructor
    · intro ht
      refine ⟨t/2,by omega,?_⟩
      rw [singleKey d (by omega)]
      omega
    · rintro ⟨z,sm,eq⟩
      rw [singleKey d sm] at eq
      omega
  | more n ih =>
    have l : n ≤ 2^d := by omega
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · have lift (q : Nat) (modulo : q%10=t%10)
          (h : (q ≤ 18 ∧ q*(10^(n+1)+1) ≤ t) ∧
            possible n ((t-q*(10^(n+1)+1))/10) = true) :
          ∃ z, z < 10^(n+2) ∧ key 10 d (n+2) z = t := by
        obtain ⟨z,hz,a⟩ := (ih l _).mp h.2
        let i := q/2
        have hi : i < 10 := by unfold i; omega
        have hj : q-i < 10 := by unfold i; omega
        refine ⟨(i*10^n+z)*10+(q-i),?_,?_⟩
        · have b := Nat.mul_le_mul_right (10^n) (show i ≤ 9 by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
        · rw [(wrapKey len hi hj hz).1,show i+(q-i)=q by unfold i; omega,a]
          have r : q*(10^(n+1)+1)%10 = t%10 := by
            rw [Nat.pow_succ]
            simp [Nat.mul_mod,Nat.add_mod,modulo]
          omega
      exact fun h => h.elim (lift _ (by omega)) (lift _ (by omega))
    · rintro ⟨x,sm,rfl⟩
      obtain ⟨eq,e⟩ := peel len sm
      have r := congrArg (· % 10) eq
      rw [Nat.pow_succ] at r
      simp [Nat.mul_mod,Nat.add_mod] at r
      have good : (edges n x ≤ 18 ∧ edges n x*(10^(n+1)+1) ≤ key 10 d (n+2) x) ∧
          possible n ((key 10 d (n+2) x-edges n x*(10^(n+1)+1))/10) = true := by
        refine ⟨⟨e,by omega⟩,(ih l _).mpr
          ⟨_, show center 1 n x < 10^n from Nat.mod_lt _ (Nat.pow_pos (by decide)), by omega⟩⟩
      rcases show key 10 d (n+2) x%10 = edges n x ∨
          key 10 d (n+2) x%10+10 = edges n x by omega with h|h
      · exact Or.inl (by rwa [h])
      · exact Or.inr (by rwa [h])

def proper (n x : Nat) := 10^(n-1) ≤ x ∧ x < 10^n

def forced (n y : Nat) := ∀ x, orbit 10 x 1 = y → proper n x

def parented (y : Nat) := ∃ x, 0 < x ∧ orbit 10 x 1 = y

theorem actual (len : n ≤ 2^d) (ok : proper n x) :
    orbit 10 x 1 = key 10 d n x := by
  obtain ⟨u,l,v⟩ := EndpointGrowth.fixed_width (by decide : 1 < 10) n x ok.2
  have hp := leading (by decide : 1 < 10) u
    (by rw [l]; unfold proper at ok; cases n <;> omega) (by rw [l,v]; exact ok.1)
  rw [orbit,orbit,Ordinary.reversal (by decide),← v,(correct (by decide) _ hp).2,key,
      fixed_correct (by decide) len u l]

theorem small_step (h : x < 10^n) : orbit 10 x 1 < 2*10^n := by
  have size (k z : Nat) (bound : z < 10^k) :
      (digits (by decide : 1 < 10) z).length ≤ k := by
    induction k generalizing z with
    | zero => simp [show z=0 by omega,digits]
    | succ k ih =>
      by_cases hz : z = 0
      · simp [hz,digits]
      rw [digits,dite_eq_right hz,List.length_cons]
      rw [Nat.pow_succ] at bound
      exact Nat.succ_le_succ (ih _ (by omega))
  have b := Nat.pow_le_pow_right (by decide : 0 < 10) (size n x h)
  have r := EndpointGrowth.word_bound (by decide : 1 < 10) (digits (by decide : 1 < 10) x)
  rw [orbit,orbit,Ordinary.reversal (by decide)]
  omega

theorem same (lo : 2*10^(n-1) ≤ y) (hi : y < 10^n) : forced n y := by
  intro x eq
  by_cases h : x < 10^(n-1)
  · have := small_step h
    omega
  rw [orbit,orbit] at eq
  unfold proper
  omega

theorem gain (lo : 10^(n+1) ≤ y) (hi : y < 2*10^(n+1)) (last : 2 ≤ y%10) :
    forced (n+1) y := by
  intro x eq
  constructor
  · by_cases h : x < 10^n
    · have := small_step h
      rw [Nat.pow_succ] at lo
      omega
    simpa using Nat.le_of_not_gt h
  by_cases h : x < 10^(n+1)
  · exact h
  have ok : proper (n+2) x := by
    rw [orbit,orbit] at eq
    unfold proper
    rw [show n+2-1 = n+1 by omega,Nat.pow_succ 10 (n+1)]
    omega
  have len : n+2 ≤ 2^(n+2) := Nat.le_of_lt (Nat.lt_two_pow_self)
  rw [actual len ok,(peel len ok.2).1] at eq
  have rem := congrArg (· % 10) eq
  rw [Nat.pow_succ] at rem
  simp [Nat.mul_mod,Nat.add_mod] at rem
  have t := Nat.mul_le_mul_right (10^(n+1)+1) (show 2 ≤ edges n x by omega)
  omega

theorem diag {a b : Nat} (ha : a < 10) (hb : b < 10)
    (e : (b+b)%10=(a+b)%10) : a=b := by
  by_cases t : b+b < 10
  · rw [Nat.mod_eq_of_lt t] at e
    by_cases k : a+b < 10
    · rw [Nat.mod_eq_of_lt k] at e
      omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
    omega
  rw [Nat.mod_eq_sub_mod (show 10 ≤ b+b by omega),Nat.mod_eq_of_lt (by omega)] at e
  by_cases k : a+b < 10
  · rw [Nat.mod_eq_of_lt k] at e
    omega
  rw [Nat.mod_eq_sub_mod (show 10 ≤ a+b by omega),Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem diagonal (len : n+2 ≤ 2^d) (sm : x < 10^(n+2))
    (eq : x+x = key 10 d (n+2) x) : x/10^(n+1)=x%10 := by
  rw [(peel len sm).1] at eq
  have rem := congrArg (· % 10) eq
  rw [Nat.pow_succ] at rem
  simp [Nat.mul_mod,Nat.add_mod] at rem
  have h : x/10^(n+1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm,← Nat.pow_succ]
    exact sm
  exact diag h (Nat.mod_lt x (by decide)) (by rw [Nat.mod_mod] at rem; exact rem)

theorem nonpal (ok : proper (n+2) x) (ne : x/10^(n+1) ≠ x%10) :
    x ≠ rev 10 x := by
  intro pal
  have len : n+2 ≤ 2^(n+2) := Nat.le_of_lt Nat.lt_two_pow_self
  have eq := actual len ok
  rw [orbit,orbit,← pal] at eq
  exact ne (diagonal len ok.2 eq)

theorem fill_ok {a c u : Nat} (out : legal 10 w a c) (sm : u < 10^m) :
    proper (w+m+w) (fill 10 w a c m u) := by
  obtain ⟨pos,l,h,b⟩ := out
  have t := Nat.pow_pos (n:=w) (by decide : 0 < 10)
  rw [proper,show w+m+w-1 = w-1+m+w by omega, Nat.pow_add, Nat.pow_add 10 (w+m),
      ← Nat.le_div_iff_mul_le t, ← Nat.div_lt_iff_lt_mul t, fill,
      Nat.mul_comm _ (10^w), Nat.mul_add_div t, Nat.div_eq_of_lt b,
      Nat.add_zero,Nat.pow_add,Nat.pow_add 10 w]
  have ll := Nat.mul_le_mul_right (10^m) l
  have hh := Nat.mul_le_mul_right (10^m) (show a+1 ≤ 10^w from h)
  rw [Nat.add_mul] at hh
  omega

/-- An exact existence test over all positive integers. Exterior digits of
the unknown parent are never assumed equal to those of the reference.
If a parent exists, one with the reference exterior exists too. -/
theorem parents {a c f g : Nat}
    (out : legal 10 w a c) (width : forced (w+m+w) y)
    (sf : f ≤ 8*10^m+g) (sg : g ≤ 8*10^m+f)
    (ref : y+f*10^w = orbit 10 (fill 10 w a c m 0) 1+g*10^w) :
    parented y ↔ f ≤ g ∧ possible m (g-f) = true := by
  let d := w+m+w
  have len : w+m+w ≤ 2^d := Nat.le_of_lt Nat.lt_two_pow_self
  have l : m ≤ 2^d := by omega
  have pos := Nat.pow_pos (n:=m) (by decide : 0 < 10)
  have base := fill_ok out pos
  constructor
  · rintro ⟨z,_,step⟩
    have ok := width _ step
    rw [← step, actual len ok,actual len base] at ref
    have cancel (i j : Nat) (h : i ≤ j) : (j-i)*10^w+i*10^w = j*10^w := by
      rw [← Nat.add_mul,Nat.sub_add_cancel h]
    have diff := cut (f:=f-g) (g:=g-f) len ok.2 base.2 (by omega) (by omega)
      (by rcases Nat.le_total f g with h|h
          · rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul]
            have := cancel f g h
            omega
          · rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul]
            have := cancel g f h
            omega)
    rw [center_zero a c out.2.2.2,zeroKey l] at diff
    exact ⟨by omega,(possible_iff l _).mpr
      ⟨center w m z,Nat.mod_lt _ pos,by omega⟩⟩
  · rintro ⟨le,h⟩
    obtain ⟨z,sm,e⟩ := (possible_iff l _).mp h
    have hp := (fill_ok out sm).1
    refine ⟨fill 10 w a c m z,Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hp,?_⟩
    obtain ⟨_,p⟩ := affine (by decide) out l
    rw [orbit_eq (by decide),iterate,iterate,p 0 pos,zeroKey l,Nat.zero_mul] at ref
    rw [orbit_eq (by decide),iterate,iterate,p z sm,e]
    have t : (g-f)*10^w+f*10^w = g*10^w := by rw [← Nat.add_mul,Nat.sub_add_cancel le]
    omega

end CenterParents
