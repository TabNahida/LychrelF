import CenterTransfer

/-! The three middle updates for the 43,622-pair return.
    Take one extra digit on each side so that the exterior stays fixed.
    The first and last digit of each sum restrict the outer pair sum to 2 or 6. -/
namespace TripleKeys
open CenterTransfer RunCertificate Coded
set_option maxHeartbeats 2200000

def sig (a b c d : Nat) := 10000001*a+1000010*b+100100*c+11000*d
def g0 (u : Nat) := 1000000000+10*u
def g1 (s : Nat) := 1000000001+10*s
def g2 (s : Nat) := 40000000001+key 10 4 10 (g1 s)
def g3 (s : Nat) := 400000000000+key 10 4 11 (g2 s)

theorem wrap {n i j x : Nat} (len : n+2 ≤ 2^4) (hi : i < 10)
    (hj : j < 10) (small : x < 10^n) :
    key 10 4 (n+2) ((i*10^n+x)*10+j) = (i+j)*(10^(n+1)+1)+10*key 10 4 n x ∧
    key 10 4 n x < 2*10^n := by
  obtain ⟨w,l,v⟩ := EndpointGrowth.fixed_width (by decide : 1 < 10) n x small
  let p : Pair 10 := ⟨[⟨i,hi⟩],[⟨j,hj⟩]⟩
  have full : (p.wrap w).length = n+2 := by simp [Pair.wrap,p,l]
  have a := fixed_correct (by decide : 1 < 10) len _ full
  have b := fixed_correct (by decide : 1 < 10) (by omega : n ≤ 2^4) _ l
  have c := EndpointGrowth.word_bound (by decide : 1 < 10) w.reverse
  rw [List.length_reverse,l] at c
  have val := val_wrap p w rfl
  have sum := sum_wrap p w rfl
  have ke : key 10 4 (n+2) (value (p.wrap w)) = mirrorSum (p.wrap w) := by
    rw [key,a,mirrorSum]
  have kv : key 10 4 n x = mirrorSum w := by
    rw [← v,key,b,mirrorSum]
  rw [sum,val,← kv] at ke
  simp [p,value,fromLow] at ke
  rw [l,show fromLow w.reverse = x from v] at ke
  constructor
  · rw [ke,Nat.pow_succ]
    grind
  · rw [kv,mirrorSum,v]
    omega

theorem edge {n x : Nat} (len : n+2 ≤ 2^4) (sm : x < 10^(n+2)) :
    let e := x/10^(n+1)+x%10
    ∃ r, key 10 4 (n+2) x = e*(10^(n+1)+1)+10*r ∧ r < 2*10^n := by
  have top : x/10^(n+1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm,← Nat.pow_succ]
    exact sm
  have decomp : (x/10^(n+1)*10^n + x/10%10^n)*10+x%10 = x := by
    rw [Nat.pow_succ,Nat.mul_comm (10^n),← Nat.div_div_eq_div_mul,
        Nat.mul_comm _ (10^n),Nat.div_add_mod,Nat.mul_comm,Nat.div_add_mod]
  have h := wrap len top (Nat.mod_lt x (by decide)) (Nat.mod_lt (x/10) (Nat.pow_pos (by decide)))
  rw [decomp] at h
  exact ⟨_,h⟩



theorem less {n x : Nat} (len : n ≤ 2^4) (sm : x < 10^n) : key 10 4 n x < 2*10^n := by
  obtain ⟨w,l,v⟩ := EndpointGrowth.fixed_width (by decide : 1 < 10) n x sm
  have c := EndpointGrowth.word_bound (by decide : 1 < 10) w.reverse
  rw [List.length_reverse,l] at c
  rw [key,← v,fixed_correct (by decide : 1 < 10) len w l]
  omega

theorem widths {s : Nat} (hs : s < 200000000) :
    g1 s < 10^10 ∧ g2 s < 10^11 ∧ g3 s < 10^12 := by
  have a : g1 s < 10^10 := by unfold g1; omega
  have u := less (by decide) a
  have b : g2 s < 10^11 := by unfold g2; omega
  have v := less (by decide) b
  exact ⟨a,b,by unfold g3; omega⟩

theorem small {s : Nat} (hs : s < 200000000) (goal : g3 s = 477339904267) : s < 10^8 := by
  apply Nat.lt_of_not_ge
  intro contra
  let t := s-10^8
  have sm : t < 10^8 := by unfold t; omega
  have p := wrap (by decide) (by decide : 2 < 10) (by decide : 1 < 10) sm
  let y := 300000000+key 10 4 8 t
  have bound : y < 10^9 := by unfold y; omega
  rw [show ((2*10^8+t)*10+1) = g1 s by unfold g1 t; omega] at p
  have eq : g2 s = (4*10^9+y)*10+4 := by unfold g2 y; rw [p.1]; omega
  have q := wrap (by decide) (by decide : 4 < 10) (by decide : 4 < 10) bound
  rw [g3,eq,q.1] at goal
  omega

theorem six (e r : Nat) (h : e * 100000001 + 10*r = 733990426) : e = 6 := by
  have z := congrArg (· % 10) h
  simp [Nat.add_mod,Nat.mul_mod] at z
  omega

theorem strip {s : Nat} (sm : s < 10^8) (goal : g3 s = 477339904267) :
    let y := 200000000+key 10 4 8 s
    y/100000000+y%10=6 := by
  have p := wrap (by decide) (by decide : 1 < 10) (by decide : 1 < 10) sm
  let y := 200000000+key 10 4 8 s
  have bound : y < 10^9 := by unfold y; omega
  rw [show ((1*10^8+s)*10+1) = g1 s by unfold g1; omega] at p
  have eq : g2 s = (4*10^9+y)*10+3 := by unfold g2 y; rw [p.1]; omega
  have q := wrap (by decide) (by decide : 4 < 10) (by decide : 3 < 10) bound
  rw [g3,eq,q.1] at goal
  obtain ⟨r,hr,k⟩ := edge (n:=7) (by decide) bound
  simp only [Nat.reduceAdd,Nat.reducePow] at hr goal
  change y/100000000+y%10=6
  apply six _ r
  rw [← hr]
  omega

theorem restrict {a b c d : Nat} (hb : b < 19) (hc : c < 19) (hd : d < 19)
    (ha : a < 19) (goal : g3 (sig a b c d) = 477339904267) :
    a = 2 ∨ a = 6 := by
  let s := sig a b c d
  have hs : s < 200000000 := by unfold s sig; omega
  have sm : s < 10^8 := small hs goal
  have line := strip sm goal
  obtain ⟨w,hw,m⟩ := edge (n:=6) (by decide) sm
  simp only [Nat.reduceAdd,Nat.reducePow] at hw
  have src : s%10 = a ∧ a ≤ s/10000000 ∧ s/10000000 ≤ a+1 := by
    clear line hw goal
    unfold s sig at *
    omega
  let t := s / 10000000 + s % 10
  let y := 200000000+key 10 4 8 s
  change y / 100000000 + y % 10 = 6 at line
  have eq : y = 200000000+t*10000001+10*w := by unfold y t; rw [hw,Nat.add_assoc]
  have rem : y%10 = t%10 := by rw [eq]; simp [Nat.add_mod,Nat.mul_mod]
  have top : y / 100000000 = 2 ∨ y / 100000000 = 3 := by
    have bnd := less (by decide) sm
    unfold y
    omega
  have tc : 2*a ≤ t ∧ t ≤ 2*a+1 ∧ t ≤ 18 := by unfold t; omega
  have alt : t = 4 ∨ t = 13 := by
    clear hw
    rcases top with left|right <;> omega
  omega

end TripleKeys
