import HistoryEnds

/-! A frame specifies both ends and a central block. The two intervening
strings can be of any common length, including zero. -/
namespace History
open CenterParents ParentBands CenterTransfer Ordinary
set_option maxHeartbeats 2100000

variable {w m a b u r n g x y p : Nat}

theorem centered (l : b < 10^w) (s : u < 10^m) :
    center w m (fill 10 w a b m u) = u := by
  rw [center,fill,Nat.mul_comm _ (10^w),Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt l,Nat.add_zero,Nat.mul_comm a,Nat.mul_add_mod,Nat.mod_eq_of_lt s]

theorem nested (x w m r : Nat) :
    center (w+r) m x = center r m (center w (r+m+r) x) := by
  induction w generalizing x with
  | zero =>
    simp only [Nat.zero_add]
    unfold center
    rw [Nat.pow_zero,Nat.div_one,← Nat.mod_mul_right_div_self _ (10^r) (10^m),
      ← Nat.mod_mul_right_div_self _ (10^r) (10^m),← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show r+m≤r+m+r by omega))]
  | succ w ih =>
    rw [show w+1+r=w+r+1 by omega,← shrink x (w+r) m,← shrink x w (r+m+r),
      show w+r+m+(w+r)=w+(r+m+r)+w by omega,ih]

theorem packed_lt (a' : a < 10^w) (b' : b < 10^w) (u' : u < 10^m) :
    fill 10 w a b m u < 10^(w+m+w) := by
  have e := Nat.mul_le_mul_right (10^m) (show a+1≤10^w from a')
  rw [Nat.add_mul,Nat.one_mul,← Nat.pow_add] at e
  have h := Nat.mul_le_mul_right (10^w) (show a*10^m+u+1 ≤ 10^(w+m) by omega)
  rw [Nat.add_mul _ 1,Nat.one_mul,← Nat.pow_add] at h
  unfold fill
  omega

theorem inner_step (wide : 2 ≤ m ∧ m ≤ 128) (gain : g≤1) (next : m+g=n+2)
    (hx : proper (p+m+p) x) (hy : proper (p+m+p+g) (orbit 10 x 1))
    (core : center p m x = a)
    (zero : center 1 n (key 10 7 m a) = b)
    (one : center 1 n (key 10 7 m a + 1) = b) :
    center (p+1) n (orbit 10 x 1) = b := by
  obtain ⟨start,_⟩ := ordinary (by omega) gain hx hy rfl
  obtain ⟨u,v,t⟩ := History.trim start
  have e := t.eq
  rw [unpad t.cap (show m≤2^7 from wide.2) t.small,core,next,
    show n+2=1+n+1 by omega] at e
  have mod := congrArg (· % 10^m) e
  rw [Nat.add_right_comm _ (u*10^m),Nat.mul_comm u,Nat.add_mul_mod_self_left,
    Nat.add_mod_right] at mod
  have sm : center 1 n (key 10 7 m a + v) =
      center 1 n (center p (1+n+1) (orbit 10 x 1)) := by
    unfold center
    rw [← Nat.mod_mul_right_div_self _ (10^1) (10^n),
      ← Nat.mod_mul_right_div_self _ (10^1) (10^n),← Nat.pow_add]
    have dvd := Nat.pow_dvd_pow 10 (show 1+n≤m by omega)
    rw [← Nat.mod_mod_of_dvd _ dvd,mod,Nat.mod_mod_of_dvd _ dvd]
    rfl
  rw [nested (orbit 10 x 1) p n 1,← sm]
  have low := t.low
  rcases (show v=0 ∨ v=1 by omega) with ev|ev
  · rwa [ev,Nat.add_zero]
  · rwa [ev]

structure Frame where
  w : Nat
  a : Nat
  b : Nat
  m : Nat
  z : Nat

def Frame.atWord (F : Frame) (p x : Nat) :=
  Ends (p+F.m+p) x F.w F.a F.b ∧ center p F.m x = F.z

def Frame.active (F : Frame) :=
  F.w≤128 ∧ (F.b+F.b)%10^F.w ≠ (F.b+turn F.w F.a)%10^F.w

def Frame.transition (F H : Frame) (g : Nat) :=
  F.w≤128 ∧ H.w≤F.w ∧ legal 10 H.w H.a H.b ∧
  (F.a+turn F.w F.b)/10^(F.w+g-H.w) = H.a ∧
  (F.a+turn F.w F.b+1)/10^(F.w+g-H.w) = H.a ∧
  (F.b+turn F.w F.a)%10^H.w=H.b ∧
  (2≤F.m ∧ F.m≤128) ∧ g≤1 ∧ F.m+g=H.m+2 ∧
  center 1 H.m (key 10 7 F.m F.z)=H.z ∧
  center 1 H.m (key 10 7 F.m F.z+1)=H.z

variable {F H : Frame}

theorem Frame.step (h : F.atWord p x) (e : F.transition H g) :
    H.atWord (p+1) (orbit 10 x 1) := by
  obtain ⟨l,k,ok,high,more,lo,wide,gain,next,zero,one⟩ := e
  have t := advance h.1 l k ok high more lo
  exact ⟨by rwa [show (p+1)+H.m+(p+1)=p+F.m+p+g by omega],
    inner_step wide gain next h.1.proper t.proper h.2 zero one⟩

theorem Frame.unequal (h : F.atWord p x) (e : F.active) : x ≠ rev 10 x :=
  h.1.distinct e.1 e.2

def Frame.insert (F : Frame) (r u v : Nat) :=
  fill 10 F.w F.a F.b (r+F.m+r) (fill 10 r u v F.m F.z)

theorem Frame.initial {v : Nat} (h : legal 10 F.w F.a F.b) (z : F.z < 10^F.m)
    (hu : u < 10^r) (hv : v < 10^r) : F.atWord (F.w+r) (F.insert r u v) := by
  have k := packed_lt hu hv z
  unfold Frame.atWord Frame.insert
  rw [show F.w+r+F.m+(F.w+r)=F.w+(r+F.m+r)+F.w by omega]
  exact ⟨fromFill h k, by rw [nested,centered h.2.2.2 k,centered hv z]⟩

end History
