import HistoryNet

/-! Join checked one-step inclusions. A front cut forces a history of
width changes, and a central cut excludes that same history. -/
namespace History
set_option maxHeartbeats 1800000

def Pass.chunk (P : Pass) (start count : Nat) :=
  allN count fun j => allN (10^P.g+1) fun a => allN 2 fun c =>
    let u := P.link (start+j+1) a c
    decide (u=0) || P.row false (start+j+1) (u-1) a c

theorem all_ok {f : Nat → Bool} {n : Nat} (h : ∀ j, j<n → f j=true) : allN n f=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allN,Bool.and_eq_true]
    exact ⟨h n (by omega),ih fun j b => h j (by omega)⟩

variable {P : Pass} {i j k a b : Nat}

theorem combine (x : P.chunk i a=true) (y : P.chunk (i+a) b=true) : P.chunk i (a+b)=true := by
  unfold Pass.chunk at *
  apply all_ok
  intro j h
  by_cases e : j<a
  · exact get x e
  · have r := get y (show j-a<b by omega)
    rwa [show i+a+(j-a)=i+j by omega] at r

theorem valid (x : P.chunk 0 P.G.size=true) : P.check=true := by
  simpa only [Pass.chunk,Nat.zero_add,Pass.check] using x

def Net.accept (G : Net) : Tape → Nat → Bool
  | .stop z, i => G.tip i z
  | .pair q t, i => anyN (G.degree i) fun j =>
      decide (G.arc i j%32=q) && G.accept t (G.arc i j/32)

theorem Net.sound {G : Net} {t : Tape} (h : G.accept t i=true) : G.reads t i := by
  induction t generalizing i with
  | stop => exact h
  | pair q t ih =>
    rw [accept] at h
    obtain ⟨j,p,b⟩ := found h
    rw [Bool.and_eq_true,decide_eq_true_eq] at b
    rw [reads]
    exact ⟨j,p,b.1,ih b.2⟩

inductive Way (first : Bool) : List Nat → Tape → Prop
  | done {t : Tape} : Way first [] t
  | hop {g a c : Nat} {s t : Tape} {bs : List Nat} (growth : g≤1)
      (cap : a≤10^g) (low : c≤1) (start : first=true → a=1 ∧ c=0)
      (step : Shift first g a c s t) (rest : Way first bs s) : Way first (g::bs) t

def Outer (G H : Net) (g i j : Nat) : Prop :=
  ∀ s t, G.reads t i → Shift true g 1 0 s t → H.reads s j

def Inner (G H : Net) (g i j : Nat) : Prop :=
  ∀ s t a c, G.reads t i → a≤10^g → c≤1 → Shift false g a c s t → H.reads s j

theorem outside (P : Pass) {i j : Nat}
    (h : P.check=true ∧ P.row true i j 1 0=true) : Outer P.G P.H P.g i j :=
  fun _ _ r m => Pass.applyRow h.1 rfl m r h.2

theorem inside (P : Pass) {i j : Nat}
    (h : P.check=true ∧ (allN (10^P.g+1) fun a => allN 2 fun c => P.row false i j a c)=true) :
    Inner P.G P.H P.g i j := by
  intro s t a c r cap low m
  exact Pass.applyRow h.1 rfl m r (get (get h.2 (show a<10^P.g+1 by omega)) (show c<2 by omega))

def Force (G : Net) (i n : Nat) (claim : List Nat → Prop) : Prop :=
  ∀ t bs, G.reads t i → Way true bs t → bs.length=n → claim bs

def Deny (G : Net) (i : Nat) (bits : List Nat) : Prop :=
  ∀ t bs, G.reads t i → Way false (bits++bs) t → False

variable {G H L : Net} {n g : Nat} {claim : List Nat → Prop} {bits : List Nat}

theorem dead : Force G 0 n claim := by
  intro t bs h
  have := (Net.bound h).1
  omega

theorem fork (left : Outer G H 0 i j) (right : Outer G L 1 i k)
    (x : Force H j n (fun bs => claim (0::bs))) (y : Force L k n (fun bs => claim (1::bs))) :
    Force G i (n+1) claim := by
  intro t bs r path size
  cases path with
  | done => simp at size
  | @hop g a c s t bs hg _ _ first step rest =>
    obtain ⟨rfl,rfl⟩ := first rfl
    rw [List.length_cons] at size
    rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
    · exact x s bs (left _ _ r step) rest (by omega)
    · exact y s bs (right _ _ r step) rest (by omega)

theorem closed : Deny G 0 bits := by
  intro t bs h
  have := (Net.bound h).1
  omega

theorem reject (edge : Inner G H g i j) (x : Deny H j bits) : Deny G i (g::bits) := by
  intro t bs r path
  rw [List.cons_append] at path
  cases path with
  | hop _ ha hc _ step rest => exact x _ bs (edge _ _ _ _ r ha hc step) rest

end History
