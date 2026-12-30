import HistoryPath

/-! Two observations of an actual orbit carry the same growth history.
Transfer the observations between distinct parents using the equality
of their padded mirror sums. -/
namespace History
open CenterParents ParentBands CenterTransfer Ordinary
set_option maxHeartbeats 2200000

variable {n k x y d w z : Nat}

theorem back (l : 2 ≤ n) (h : proper n (orbit 10 x 1)) :
    ∃ g, g ≤ 1 ∧ proper (n-g) x := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨lo,hi⟩ := h
  rw [show m+2-1=m+1 by omega,Nat.pow_succ] at lo
  by_cases a : 10^(m+1) ≤ x
  · refine ⟨0,by decide,?_,?_⟩
    · exact a
    · rw [orbit,orbit] at hi
      exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) hi
  refine ⟨1,by decide,?_,Nat.lt_of_not_ge a⟩
  by_cases b : x<10^m
  · have := small_step b
    omega
  exact Nat.le_of_not_gt b

theorem history (l : k+30 ≤ n) (h : proper (w+n+w) (orbit 10 z k)) :
    ∃ bs, bs.length=k ∧
      Way true bs (front 15 (w+n+w) (orbit 10 z k)) ∧
      Way false bs (full n (center w n (orbit 10 z k))) := by
  induction k generalizing n with
  | zero => exact ⟨[],rfl,.done,.done⟩
  | succ k ih =>
    let x := orbit 10 z k
    change proper (w+n+w) (orbit 10 x 1) at h
    obtain ⟨g,hg,hx⟩ := back (by omega) h
    let m := n-g
    have hr : w+n+w-g=w+m+w := by unfold m; omega
    have e : m+g=n := by unfold m; omega
    have f : w+m+w+g=w+n+w := by omega
    rw [hr] at hx
    obtain ⟨bs,length,a,b⟩ := ih (n:=m) (by omega) hx
    obtain ⟨al,start⟩ := ordinary (by omega) hg hx (by rwa [f] : proper (w+m+w+g) (orbit 10 x 1)) rfl
    have fast := far (first:=true) (k:=15) (by omega) al (fun _ => start)
    rw [f] at fast
    obtain ⟨u,v,c⟩ := History.trim al
    have small := near c
    rw [e] at small
    exact ⟨g::bs,by rw [List.length_cons,length],.hop hg al.high al.low (by simp) fast a,
      .hop hg c.high c.low (by simp) small b⟩

theorem peel_key (cap : n+2 ≤ 2^d) (hx : x < 10^(n+2)) (hy : y < 10^(n+2))
    (eq : key 10 d (n+2) x = key 10 d (n+2) y) :
    edges n x=edges n y ∧
      key 10 d n (center 1 n x) = key 10 d n (center 1 n y) := by
  have e := cut (w:=1) (m:=n) (x:=x) (y:=y) (f:=0) (g:=0) (d:=d)
    (by omega) (by rwa [show 1+n+1=n+2 by omega])
    (by rwa [show 1+n+1=n+2 by omega]) (by omega) (by omega)
    (by rw [show 1+n+1=n+2 by omega,eq])
  simp only [Nat.add_zero] at e
  rw [(peel cap hx).1,(peel cap hy).1,e] at eq
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_right_cancel eq),e⟩

theorem full_key (cap : n ≤ 2^d) (hx : x < 10^n) (hy : y < 10^n)
    (eq : key 10 d n x = key 10 d n y) : full n x = full n y := by
  induction n using CenterParents.pairs generalizing x y with
  | zero => rfl
  | one =>
    rw [singleKey _ hx,singleKey _ hy] at eq
    rw [show x=y by omega]
  | more n ih =>
    obtain ⟨h,e⟩ := peel_key cap hx hy eq
    rw [full,full,h,ih (by omega) smaller smaller e]

theorem front_key (l : 2*k ≤ n) (cap : n ≤ 2^d) (hx : x < 10^n) (hy : y < 10^n)
    (eq : key 10 d n x = key 10 d n y) : front k n x = front k n y := by
  induction k generalizing n x y with
  | zero => rfl
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    obtain ⟨h,e⟩ := peel_key cap hx hy eq
    rw [front,front,Nat.add_sub_cancel,h,ih (by omega) (by omega) smaller smaller e]

theorem transfer (l : 30 ≤ n) (hx : proper (w+n+w) x) (hy : proper (w+n+w) y)
    (eq : orbit 10 x 1 = orbit 10 y 1) :
    front 15 (w+n+w) x = front 15 (w+n+w) y ∧
    full n (center w n x) = full n (center w n y) := by
  have cap : w+n+w ≤ 2^(w+n+w) := Nat.le_of_lt Nat.lt_two_pow_self
  rw [actual cap hx,actual cap hy] at eq
  have t := CenterParents.cut (f:=0) (g:=0) cap hx.2 hy.2 (by omega) (by omega) (by rw [eq])
  exact ⟨front_key (by omega) cap hx.2 hy.2 eq,
    full_key (d:=w+n+w) (by omega) smaller smaller (Nat.add_right_cancel t)⟩

theorem growing {t : Tape} (h : proper (n+4) x)
    (e : front 15 (n+4) x = .pair 9 (.pair 12 t)) :
    forced (n+4) (orbit 10 x 1) := by
  have cap : n+4 ≤ 2^(n+4) := Nat.le_of_lt Nat.lt_two_pow_self
  change Tape.pair (edges (n+2) x)
    (.pair (edges n (center 1 (n+2) x)) _) = _ at e
  obtain ⟨a,b⟩ := Tape.pair.inj e
  have c := (Tape.pair.inj b).1
  have r := (peel cap h.2).1
  rw [a,(peel (n:=n) (d:=n+4) (by omega) smaller).1,c] at r
  apply CenterParents.gain (n:=n+3)
  · rw [actual cap h,r,Nat.pow_succ 10 (n+3),Nat.pow_succ 10 (n+2),Nat.pow_succ 10 (n+1)]
    omega
  · exact small_step h.2
  · rw [actual cap h,r,Nat.pow_succ 10 (n+2)]
    simp [Nat.add_mod,Nat.mul_mod]

end History
