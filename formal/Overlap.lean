import Std

/-!
An arithmetic obstruction to two periodic strips in a reverse-and-add
output. Words are indexed in opposite directions. A register `c i`
is the incoming carry at X, while `d i` is the carry leaving Y.
No bounds on the periods or the number of additions are used.
-/

namespace Overlap

abbrev Word := Nat → Nat
def Period (w : Word) (p : Nat) := ∀ i, w (i+p) = w i
def Digits (b : Nat) (w : Word) := ∀ i, w i < b

/-- Equality of the two sums before adding the carries. -/
def Column (b x y : Nat) (c d C D : Bool) :=
  x + b*C.toNat + D.toNat = y + b*d.toNat + c.toNat

def Near (b x y : Nat) := ∃ c d C D, Column b x y c d C D
def Neighbor (b x y : Nat) := ∃ c d C, Column b x y c d C C

/-- All independent cyclic alignments of the two exterior words. -/
def Outside (b : Nat) (x y : Word) :=
  ∀ s t : Nat, ∃ c d : Nat → Bool, ∀ i,
    Column b (x (s+i)) (y (t+i)) (c i) (d i) (c (i+1)) (d (i+1))

/-- Necessary conditions when the longer word meets its own reversal at every axis. -/
def Inside (b : Nat) (y : Word) :=
  (∀ i j, Near b (y i) (y j)) ∧ (∀ i, Neighbor b (y i) (y (i+1)))

variable {b a x y : Nat} {c d C D : Bool}

theorem close (_hb : 3 ≤ b) (hx : x < b) (hy : y < b) (h : Near b x y) :
    x = y ∨ x+1 = y ∨ y+1 = x ∨ (x = 0 ∧ y+1 = b) ∨ (y = 0 ∧ x+1 = b) := by
  obtain ⟨e,f,g,k,h⟩ := h
  cases e <;> cases f <;> cases g <;> cases k <;>
    simp [Column] at h <;> omega

theorem closeNeighbor (_hb : 3 ≤ b) (hx : x < b) (hy : y < b)
    (h : Neighbor b x y) : x = y ∨ x+1 = y ∨ y+1 = x := by
  obtain ⟨e,f,g,h⟩ := h
  cases e <;> cases f <;> cases g <;> simp [Column] at h <;> omega

theorem adjacentAlphabet (hb : 4 ≤ b) (ha : a+1 < b) (hx : x < b)
    (h : Near b x a) (g : Near b x (a+1)) : x = a ∨ x = a+1 := by
  have := close (by omega) hx (by omega) h
  have := close (by omega) hx ha g
  omega

theorem ordinary (hb : 3 ≤ b) (hx : x = a ∨ x = a+1)
    (hy : y = a ∨ y = a+1) (h : Column b x y c d C D) :
    C = d ∧ x + D.toNat = y + c.toNat := by
  cases c <;> cases d <;> cases C <;> cases D <;>
    simp [Column] at h ⊢ <;> omega

def total (w : Word) : Nat → Nat
  | 0 => 0
  | m+1 => total w m + w m

variable {u v r s : Nat} {X Y : Word}

theorem total_blocks (h : Period X u) (k : Nat) : total X (k*u) = k * total X u := by
  have step : ∀ i, total X (i+u) = total X i + total X u := by
    intro i
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [Nat.succ_add, total, total, ih, h]
      omega
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.succ_mul, step, ih, Nat.succ_mul]

theorem total_above (h : ∀ i, a ≤ X i) (s : Nat) :
    s*a ≤ total X s ∧ (∀ i < s, a < X i → s*a < total X s) := by
  induction s with
  | zero => simp [total]
  | succ s ih =>
    rw [total, Nat.succ_mul]
    have := h s
    refine ⟨by omega, fun i hi hlt => ?_⟩
    by_cases g : i = s
    · subst i; omega
    · have := ih.2 i (by omega) hlt
      omega

theorem total_below (h : ∀ i, X i ≤ a) (s : Nat) :
    total X s ≤ s*a ∧ (∀ i < s, X i < a → total X s < s*a) := by
  induction s with
  | zero => simp [total]
  | succ s ih =>
    rw [total, Nat.succ_mul]
    have := h s
    refine ⟨by omega, fun i hi hlt => ?_⟩
    by_cases g : i = s
    · subst i; omega
    · have := ih.2 i (by omega) hlt
      omega

theorem periodic_mod (h : Period X u) (i : Nat) : X (i%u) = X i := by
  have aux : ∀ k j, X (j + u*k) = X j := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]
  exact (aux (i/u) (i%u)).symm.trans (congrArg X (Nat.mod_add_div i u))

/-- Bounded endpoint carries cancel after three common periods even
if the carry sequences themselves have no given period. -/
theorem equalMean (hb : 3 ≤ b) (px : Period X u) (py : Period Y v)
    (h : Outside b X Y) (hx : ∀ i, X i = a ∨ X i = a+1)
    (hy : ∀ i, Y i = a ∨ Y i = a+1) : v * total X u = u * total Y v := by
  obtain ⟨l, h', E⟩ := h 0 0
  simp only [Nat.zero_add] at E
  have eq (i) : X i + (l (i+2)).toNat = Y i + (l i).toNat := by
    have p := ordinary hb (hx i) (hy i) (E i)
    have q := ordinary hb (hx (i+1)) (hy (i+1)) (E (i+1))
    exact (congrArg (fun e : Bool => X i + e.toNat) q.1).trans p.2
  have telescope (k) :
      total X k + (l k).toNat + (l (k+1)).toNat =
        total Y k + (l 0).toNat + (l 1).toNat := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have E' : X k + (l (k+1+1)).toNat = Y k + (l k).toNat := eq k
      rw [total, total]
      omega
  have T := telescope (3*v*u)
  rw [total_blocks px, Nat.mul_assoc 3 v u, Nat.mul_comm v u,
      ← Nat.mul_assoc, total_blocks py, Nat.mul_assoc 3 v (total X u), Nat.mul_assoc 3 u (total Y v)] at T
  have bit (i) : (l i).toNat ≤ 1 := by cases l i <;> decide
  have := bit (3*u*v)
  have := bit (3*u*v+1)
  have := bit 0
  have := bit 1
  omega

theorem noOrdinary (hb : 3 ≤ b) (hv : 0 < v) (cop : Nat.Coprime v u)
    (px : Period X u) (py : Period Y v) (h : Outside b X Y)
    (hx : ∀ i, X i = a ∨ X i = a+1) (hy : ∀ i, Y i = a ∨ Y i = a+1)
    (low : ∃ i, Y i = a) (high : ∃ i, Y i = a+1) : False := by
  have eq := equalMean hb px py h hx hy
  obtain ⟨z, ez⟩ := cop.dvd_of_dvd_mul_left (n:=total Y v) ⟨total X u, eq.symm⟩
  obtain ⟨i,hi⟩ := low
  obtain ⟨j,hj⟩ := high
  have l := (total_above (X:=Y) (a:=a) (fun t => by have := hy t; omega) v).2
    (j%v) (Nat.mod_lt j hv) (by rw [periodic_mod py, hj]; omega)
  have g := (total_below (X:=Y) (a:=a+1) (fun t => by have := hy t; omega) v).2
    (i%v) (Nat.mod_lt i hv) (by rw [periodic_mod py, hi]; omega)
  rw [ez] at l g
  have := Nat.lt_of_mul_lt_mul_left l
  have := Nat.lt_of_mul_lt_mul_left g
  omega

theorem Outside.near (h : Outside b X Y) (i j) : Near b (X i) (Y j) := by
  obtain ⟨l,r,e⟩ := h i j
  exact ⟨l 0, r 0, l 1, r 1, e 0⟩

theorem differs (h : ¬ ∀ i, Y i = Y 0) : ∃ i, Y i ≠ Y (i+1) := by
  apply Classical.byContradiction
  intro neq
  apply h
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    have := Classical.byContradiction (fun n => neq ⟨i,n⟩) (p:=Y i = Y (i+1))
    exact this.symm.trans ih

/-- If the long periodic word can meet itself at all axes and meet
the other word at all offsets, coprime periods force constancy. -/
theorem largeBase (hb : 4 ≤ b) (hv : 0 < v) (cop : Nat.Coprime v u)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (h : Outside b X Y) (f : Inside b Y) : ∀ i, Y i = Y 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,hi⟩ := differs ne
  have pick : ∃ a i j, Y i = a ∧ Y j = a+1 := by
    rcases closeNeighbor (by omega) (dy i) (dy (i+1)) (f.2 i) with h | h | h
    · exact (hi h).elim
    · exact ⟨Y i,i,i+1,rfl,h.symm⟩
    · exact ⟨Y (i+1),i+1,i,rfl,h.symm⟩
  obtain ⟨a,j,k,hj,hk⟩ := pick
  have lim : a+1 < b := hk ▸ dy k
  apply noOrdinary (by omega) hv cop px py h (a:=a) _ _ ⟨j,hj⟩ ⟨k,hk⟩
  · intro t
    exact adjacentAlphabet hb lim (dx t) (hj ▸ h.near t j) (hk ▸ h.near t k)
  · intro t
    exact adjacentAlphabet hb lim (dy t) (hj ▸ f.1 t j) (hk ▸ f.1 t k)

/-- A repeated block whose sums on one reflected axis are constant.
The arbitrary initial index also permits choosing the origin of the
short block at any phase of the infinite periodic word. -/
def Flat (Y : Word) : Prop :=
  ∃ s m a q : Nat, 0 < m ∧ a < m ∧ (∀ i, Y (s+i+m) = Y (s+i)) ∧
    ∀ i j, i < m → j < m → i+j = a ∨ i+j = a+m → Y (s+i)+Y (s+j) = q

def Shift (Y : Word) (s : Nat) : Word := fun i => Y (s+i)

theorem Flat.shift {s} (h : Flat (Shift Y s)) : Flat Y := by
  obtain ⟨a,l,t,z,p,h,g,w⟩ := h
  refine ⟨s+a,l,t,z,p,h,?_,?_⟩
  · intro i
    simpa [Shift, Nat.add_assoc] using g i
  · intro i j u v e
    simpa [Shift, Nat.add_assoc] using w i j u v e

theorem constantFlat (h : ∀ i, Y i = Y 0) : Flat Y :=
  ⟨0,1,0,Y 0 + Y 0,by decide,by decide,fun i => (h _).trans (h _).symm,
   fun i j _ _ _ => by rw [h (0+i), h (0+j)]⟩

theorem antiOne (h : ∀ i, Y i + Y (i+1) = 1) : Flat Y := by
  refine ⟨0,2,1,1,by decide,by decide,?_,?_⟩
  · intro i
    simp only [Nat.zero_add]
    have p := h i
    have q : Y (i+1) + Y (i+2) = 1 := h (i+1)
    omega
  · intro i j l r h'
    have := h 0
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact (by simpa [Nat.add_comm] using h 0)

theorem antiTwo (h : ∀ i, Y i + Y (i+2) = 1) : Flat Y := by
  have p (i) : Y (i+4) = Y i := by
    have a := h i
    have b : Y (i+2) + Y (i+4) = 1 := h (i+2)
    omega
  have pick : ∃ s, Y s = Y (s+1) := by
    have e : Y 0 + Y 2 = 1 := h 0
    by_cases t : Y 0 = Y 1
    · exact ⟨0,t⟩
    · have := h 1
      exact ⟨1, show Y 1 = Y 2 by omega⟩
  obtain ⟨s,eq⟩ := pick
  refine ⟨s,4,3,1,by decide,by decide,fun i => p _,?_⟩
  intro i j a b e
  have t := h s
  have q : Y (s+1) + Y (s+3) = 1 := h (s+1)
  have : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    (try simp only [Nat.add_zero]) <;> omega

/-- Check a segment of an output, centered on the reflection
axis of the input. Order is from low to high. -/
def segment (b : Nat) (w : List Nat) (c d : Bool) : Bool :=
  match w with
  | [] => c == d
  | [x] => decide (c.toNat ≤ x + b*d.toNat ∧ x + b*d.toNat ≤ 2*(b-1)+c.toNat)
  | x :: z :: t =>
      let r := z :: t
      [false,true].any fun C => [false,true].any fun D =>
        decide (x + b*C.toNat + D.toNat = r.getLast?.getD 0 + b*d.toNat + c.toNat ∧
                c.toNat ≤ x + b*C.toNat ∧ x + b*C.toNat ≤ 2*(b-1)+c.toNat) &&
        segment b r.dropLast C D
termination_by w.length
decreasing_by simp [List.length_dropLast]; omega

def allowed (b : Nat) (w : List Nat) : Bool :=
  [false,true].any fun c => [false,true].any fun d => segment b w c d

def block (Y : Word) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => Y i :: block Y (i+1) n

def Centered (b : Nat) (Y : Word) := ∀ i n, allowed b (block Y i n) = true

theorem binaryForbidden :
    allowed 2 [0,0,1,0] = false ∧ allowed 2 [1,1,0,1] = false ∧
    allowed 2 [0,0,0,1,1,1] = false ∧ allowed 2 [1,1,1,0,0,0] = false ∧
    allowed 2 [0,0,0,1,1,0,0] = false ∧ allowed 2 [1,1,1,0,0,1,1] = false := by
  decide +kernel

theorem propagatePair (dy : Digits 2 Y) (h : Centered 2 Y) (i)
    (h₁ : Y i = Y (i+1)) (h₂ : Y (i+1) ≠ Y (i+2)) : Y (i+2) = Y (i+3) := by
  have p := h i 4
  change allowed 2 [Y i,Y (i+1),Y (i+2),Y (i+3)] = true at p
  have := dy i
  have := dy (i+2)
  have := dy (i+3)
  by_cases e : Y (i+2) = Y (i+3)
  · exact e
  · have g : (Y i = 0 ∧ Y (i+2) = 1 ∧ Y (i+3) = 0) ∨
        (Y i = 1 ∧ Y (i+2) = 0 ∧ Y (i+3) = 1) := by omega
    rw [← h₁] at p
    rcases g with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · rw [a,b,c,binaryForbidden.1] at p
      contradiction
    · rw [a,b,c,binaryForbidden.2.1] at p
      contradiction

theorem propagateTriple (dy : Digits 2 Y) (h : Centered 2 Y) (i)
    (h₁ : Y i = Y (i+1)) (h₂ : Y (i+1) = Y (i+2)) : Y (i+2) = Y (i+3) := by
  apply Classical.byContradiction
  intro e
  have p : Y (i+3) = Y (i+4) := propagatePair dy h (i+1) h₂ e
  have u := h i 6
  change allowed 2 [Y i,Y (i+1),Y (i+2),Y (i+3),Y (i+4),Y (i+5)] = true at u
  have v := h i 7
  change allowed 2 [Y i,Y (i+1),Y (i+2),Y (i+3),Y (i+4),Y (i+5),Y (i+6)] = true at v
  have := dy i
  have := dy (i+3)
  have := dy (i+5)
  rw [← h₂,← h₁,← p] at u v
  have g : (Y i = 0 ∧ Y (i+3) = 1) ∨ (Y i = 1 ∧ Y (i+3) = 0) := by omega
  by_cases t : Y (i+4) = Y (i+5)
  · rw [← t,← p] at u
    rcases g with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b,binaryForbidden.2.2.1] at u
      contradiction
    · rw [a,b,binaryForbidden.2.2.2.1] at u
      contradiction
  · have r : Y (i+5) = Y (i+6) := propagatePair dy h (i+3) p t
    have f : Y i = Y (i+5) := by omega
    rw [← r,← f] at v
    rcases g with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b,binaryForbidden.2.2.2.2.1] at v
      contradiction
    · rw [a,b,binaryForbidden.2.2.2.2.2] at v
      contradiction

theorem binary (dy : Digits 2 Y) (h : Centered 2 Y) : Flat Y := by
  by_cases triple : ∃ i, Y i = Y (i+1) ∧ Y (i+1) = Y (i+2)
  · obtain ⟨i,h₁,h₂⟩ := triple
    have T (k) : Y (i+k) = Y i ∧ Y (i+k+1) = Y i ∧ Y (i+k+2) = Y i := by
      induction k with
      | zero => exact ⟨rfl,h₁.symm,(h₁.trans h₂).symm⟩
      | succ k ih =>
        have u := propagateTriple dy h (i+k) (ih.1.trans ih.2.1.symm)
          (ih.2.1.trans ih.2.2.symm)
        exact ⟨ih.2.1,ih.2.2,u.symm.trans ih.2.2⟩
    exact Flat.shift (s:=i) (constantFlat fun k => (T k).1)
  by_cases pair : ∃ i, Y i = Y (i+1)
  · obtain ⟨i,t⟩ := pair
    have P (k) : Y (i+2*k) = Y (i+2*k+1) := by
      induction k with
      | zero => exact t
      | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact propagatePair dy h _ ih fun e => triple ⟨_,ih,e⟩
    have E (k) : Y (i+2*k) + Y (i+2*k+2) = 1 := by
      have ne : Y (i+2*k+1) ≠ Y (i+2*k+2) := fun e => triple ⟨_,P k,e⟩
      have := P k
      have := dy (i+2*k)
      have := dy (i+2*k+2)
      omega
    apply Flat.shift (s:=i)
    apply antiTwo
    intro j
    unfold Shift
    obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j/2, by omega⟩
    · exact E k
    · have u : Y (i+2*k+2) = Y (i+2*k+3) := by
        simpa only [Nat.mul_succ, ← Nat.add_assoc] using P (k+1)
      have v : Y (i+2*k+1) + Y (i+2*k+3) = 1 := by rw [← u,← P k]; exact E k
      exact v
  apply antiOne
  intro i
  have ne : Y i ≠ Y (i+1) := fun e => pair ⟨_,e⟩
  have := dy i
  have := dy (i+1)
  omega

/-! Ternary. Align two arbitrary positions of the same word and
read their neighborhoods in opposite directions. -/
def Mirror (Y : Word) :=
  ∀ i j, ∃ c d : Nat → Bool, ∀ k ≤ j,
    Column 3 (Y (i+k)) (Y (j-k)) (c k) (d k) (c (k+1)) (d (k+1))

def inv (Y : Word) : Word := fun i => 2 - Y i

theorem invColumn (hx : x < 3) (hy : y < 3) (h : Column 3 x y c d C D) :
    Column 3 (2-x) (2-y) (!c) (!d) (!C) (!D) := by
  cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at h ⊢ <;> omega

theorem Mirror.inv' (dy : Digits 3 Y) (h : Mirror Y) : Mirror (inv Y) := by
  intro i j
  obtain ⟨l,r,H⟩ := h i j
  exact ⟨fun k => !l k, fun k => !r k, fun k hk => invColumn (dy _) (dy _) (H k hk)⟩

theorem invDigits (Y) : Digits 3 (inv Y) := by
  intro i
  unfold inv
  omega

theorem from02 (h : Column 3 0 2 c d C D) :
    c = true ∧ d = false ∧ C = true ∧ D = false := by
  cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at h ⊢ <;> omega

theorem from20 (h : Column 3 2 0 c d C D) : c = false ∧ d = true := by
  cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at h ⊢ <;> omega

theorem from11 (h : Column 3 1 1 c d C D) : C = d ∧ D = c := by
  cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at h ⊢ <;> omega

theorem from01 (h : Column 3 0 1 c d C D) : c = false ∧ D = true := by
  cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at h ⊢ <;> omega

theorem from10 (h : Column 3 1 0 c d C D) : c = true ∧ C = d := by
  cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at h ⊢ <;> omega

def Gap (Y : Word) (i k : Nat) := ∀ j, 0 < j → j < k → Y (i+j) = 1
def Cross (Y : Word) (i k : Nat) := Y i = 0 ∧ Y (i+k) = 2 ∧ Gap Y i k

theorem existsCross (dy : Digits 3 Y) (py : Period Y v) (hv : 0 < v)
    (z : ∃ i, Y i = 0) (t : ∃ i, Y i = 2) : ∃ i k, Cross Y i k := by
  have go (n) : ∀ i, Y i = 0 → Y (i+n) = 2 → ∃ i k, Cross Y i k := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi he
      apply Classical.byContradiction
      intro no
      apply no
      refine ⟨i,n,hi,he,?_⟩
      intro j hj jn
      have := dy (i+j)
      by_cases e : Y (i+j) = 0
      · exact (no (ih (n-j) (by omega) (i+j) e
          (by rw [show i+j+(n-j) = i+n by omega]; exact he))).elim
      by_cases e : Y (i+j) = 2
      · exact (no (ih j jn i hi e)).elim
      omega
  obtain ⟨i,hi⟩ := z
  obtain ⟨j,hj⟩ := t
  have up : i ≤ j + v*i := by
    have := Nat.mul_le_mul_right i hv
    omega
  apply go (j+v*i-i) i hi
  rw [Nat.add_sub_of_le up, ← periodic_mod py (j+v*i), Nat.add_mul_mod_self_left, periodic_mod py]
  exact hj

/-- A comparison starting with 0 versus 2 has forced unequal
carry bits. Each intervening pair of ones swaps them. -/
theorem compareGap {i j m k : Nat} (h : Mirror Y) (a : Y i = 0) (b : Y (j+m) = 2)
    (p : Gap Y i k) (q : Gap Y j m) (pos : 0 < k) (le : k ≤ m) :
    ∃ c d C D, Column 3 (Y (i+k)) (Y (j+m-k)) c d C D ∧
      ((k%2 = 1 ∧ c = true ∧ d = false) ∨ (k%2 = 0 ∧ c = false ∧ d = true)) := by
  obtain ⟨l,r,H⟩ := h i (j+m)
  have f := H 0 (by omega)
  simp only [Nat.add_zero,Nat.sub_zero,a,b] at f
  have B := from02 f
  have A (t : Nat) (ht : t+1 ≤ k) :
      (t%2 = 0 ∧ l (t+1) = true ∧ r (t+1) = false) ∨
      (t%2 = 1 ∧ l (t+1) = false ∧ r (t+1) = true) := by
    induction t with
    | zero => exact .inl ⟨rfl,B.2.2⟩
    | succ t ih =>
      have J := H (t+1) (by omega)
      rw [p (t+1) (by omega) (by omega),
          show j+m-(t+1) = j+(m-(t+1)) by omega,
          q _ (by omega) (by omega)] at J
      obtain ⟨x,y⟩ := from11 J
      rcases ih (by omega) with ⟨u,v,w⟩ | ⟨u,v,w⟩
      · exact .inr ⟨by omega,x.trans w,y.trans v⟩
      · exact .inl ⟨by omega,x.trans w,y.trans v⟩
  refine ⟨_,_,_,_,H k (by omega),?_⟩
  have G := A (k-1) (by omega)
  rw [Nat.sub_add_cancel pos] at G
  rcases G with ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact .inl ⟨by omega,v,w⟩
  · exact .inr ⟨by omega,v,w⟩

theorem crossEven {i k : Nat} (h : Mirror Y) (p : Cross Y i k) :
    0 < k ∧ k%2 = 0 := by
  obtain ⟨a,b,g⟩ := p
  have pos : 0 < k := by
    by_cases e : k = 0
    · subst k; simp [a] at b
    omega
  obtain ⟨_,_,_,_,E,w⟩ := compareGap h a b g g pos (by omega)
  rw [Nat.add_sub_cancel,b,a] at E
  have := from20 E
  rcases w with ⟨_,f,_⟩ | ⟨x,_,_⟩
  · simp [this.1] at f
  · exact ⟨pos,x⟩

theorem afterZero {i j m : Nat} (dy : Digits 3 Y) (h : Mirror Y)
    (p : Cross Y j m) (a : Y i = 0) : Y (i+1) = 1 := by
  have e := crossEven h p
  obtain ⟨_,b,g⟩ := p
  have u : Gap Y i 1 := fun t ht lt => by omega
  obtain ⟨c,d,C,D,E,B⟩ := compareGap h a b u g (by omega) (by omega)
  rw [show j+m-1 = j+(m-1) by omega,g _ (by omega) (by omega)] at E
  have := dy (i+1)
  by_cases z : Y (i+1) = 0
  · rw [z] at E
    have := (from01 E).1
    rcases B with ⟨_,e,_⟩ | ⟨t,_,_⟩
    · simp [this] at e
    · omega
  by_cases t : Y (i+1) = 2
  · have := crossEven (i:=i) (k:=1) h ⟨a,t,u⟩
    omega
  omega

/-- Two zeroes at even distance, separated just by ones, cannot
be followed by another one. Reflect across the one-step shifted gap. -/
theorem noSameEven {i k : Nat} (h : Mirror Y) (a : Y i = 0) (b : Y (i+k) = 0)
    (g : Gap Y i k) (e : Y (i+k+1) = 1) (pos : 0 < k) (ev : k%2 = 0) : False := by
  obtain ⟨l,r,H⟩ := h i (i+k+1)
  have A := H 0 (by omega)
  simp only [Nat.add_zero,Nat.sub_zero,a,e] at A
  have B := H 1 (by omega)
  rw [Nat.add_sub_cancel,b,g 1 (by omega) (by omega)] at B
  have L : l 2 = true := (from10 B).2.trans (from01 A).2
  have step (j : Nat) (lo : 2 ≤ j) (hi : j < k) :
      l (j+1) = r j ∧ r (j+1) = l j := by
    have E := H j (by omega)
    rw [g j (by omega) hi,show i+k+1-j = i+(k+1-j) by omega,
        g _ (by omega) (by omega)] at E
    exact from11 E
  have live (t) (ht : 2*t+2 ≤ k) : l (2*t+2) = true := by
    induction t with
    | zero => exact L
    | succ t ih =>
      have x := (step (2*t+3) (by omega) (by omega)).1
      have y := (step (2*t+2) (by omega) (by omega)).2
      rw [show 2*(t+1)+2 = 2*t+3+1 by omega,x,y]
      exact ih (by omega)
  have T := live (k/2-1) (by omega)
  rw [show 2*(k/2-1)+2 = k by omega] at T
  have E := H k (by omega)
  rw [b,show i+k+1-k = i+1 by omega,g 1 (by omega) (by omega)] at E
  simp [(from01 E).1] at T

theorem regularCross {i j m} (dy : Digits 3 Y) (h : Mirror Y)
    (p : Cross Y j m) (a : Y i = 0) : Cross Y i m := by
  obtain ⟨pos,ev⟩ := crossEven h p
  have gap : Gap Y i m := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro lo hi
      have f : Gap Y i k := fun t ht lt => ih t lt ht (by omega)
      obtain ⟨c,d,C,D,E,B⟩ := compareGap h a p.2.1 f p.2.2 lo (by omega)
      rw [show j+m-k = j+(m-k) by omega,p.2.2 _ (by omega) (by omega)] at E
      have := dy (i+k)
      by_cases z : Y (i+k) = 0
      · rw [z] at E
        rcases B with ⟨_,u,_⟩ | ⟨ek,_,_⟩
        · simp [(from01 E).1] at u
        · exact (noSameEven h a z f (afterZero dy h p z) lo ek).elim
      by_cases t : Y (i+k) = 2
      · have u := crossEven h (show Cross Y i k from ⟨a,t,f⟩)
        rw [t] at E
        have w : c = true := by
          cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at E ⊢ <;> omega
        rcases B with ⟨x,_,_⟩ | ⟨_,x,_⟩
        · omega
        · simp [w] at x
      omega
  refine ⟨a,?_,gap⟩
  have := dy (i+m)
  by_cases z : Y (i+m) = 0
  · exact (noSameEven h a z gap (afterZero dy h p z) pos ev).elim
  by_cases t : Y (i+m) = 1
  · obtain ⟨c,d,C,D,E,B⟩ := compareGap h a p.2.1 gap p.2.2 pos (by omega)
    rw [Nat.add_sub_cancel,p.1,t] at E
    rcases B with ⟨x,_,_⟩ | ⟨_,x,_⟩
    · omega
    · simp [(from10 E).1] at x
  omega

/-- If both extreme digits occur, all zeroes have the same next
two and all twos have the same next zero. One axis is then flat. -/
theorem extremes (dy : Digits 3 Y) (py : Period Y v) (hv : 0 < v)
    (h : Mirror Y) (z : ∃ i, Y i = 0) (t : ∃ i, Y i = 2) : Flat Y := by
  obtain ⟨a,m,p⟩ := existsCross dy py hv z t
  have pi : Period (inv Y) v := by
    intro i
    simp only [inv,py i]
  obtain ⟨i,hi⟩ := t
  obtain ⟨j,hj⟩ := z
  obtain ⟨b,n,q⟩ := existsCross (invDigits Y) pi hv
    ⟨i,by simp [inv,hi]⟩ ⟨j,by simp [inv,hj]⟩
  have hi' := h.inv' dy
  have mp := (crossEven h p).1
  have np := (crossEven hi' q).1
  have pattern (s : Nat) (hs : Y s = 0) :
      Y (s+(m+n)) = 0 ∧ ∀ k < m+n, Y (s+k) = if k = 0 then 0 else if k = m then 2 else 1 := by
    have g := regularCross dy h p hs
    have h' : inv Y (s+m) = 0 := by simp [inv,g.2.1]
    have f := regularCross (invDigits Y) hi' q h'
    constructor
    · have u := f.2.1
      unfold inv at u
      rw [← Nat.add_assoc]
      omega
    · intro k hk
      by_cases x : k = 0
      · simp [x,hs]
      by_cases y : k = m
      · simp [y,g.2.1, Nat.ne_of_gt mp]
      simp only [x,y, ite_false]
      by_cases lt : k < m
      · exact g.2.2 k (by omega) lt
      · have u := f.2.2 (k-m) (by omega) (by omega)
        unfold inv at u
        rw [show s+m+(k-m) = s+k by omega] at u
        omega
  have repeatBlock (k) : ∀ s, Y s = 0 → Y (s+k+(m+n)) = Y (s+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hs
      have r := pattern s hs
      by_cases lt : k < m+n
      · rw [show s+k+(m+n) = s+(m+n)+k by omega,
            (pattern _ r.1).2 k lt,r.2 k lt]
      · have d := ih (k-(m+n)) (by omega) (s+(m+n)) r.1
        rw [show s+(m+n)+(k-(m+n)) = s+k by omega] at d
        exact d
  refine ⟨j,m+n,m,2,by omega,by omega,fun k => repeatBlock k j hj,?_⟩
  intro i k li lk w
  rw [(pattern j hj).2 i li,(pattern j hj).2 k lk]
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem Outside.inv' (dx : Digits 3 X) (dy : Digits 3 Y) (h : Outside 3 X Y) :
    Outside 3 (inv X) (inv Y) := by
  intro i j
  obtain ⟨l,r,H⟩ := h i j
  exact ⟨fun k => !l k, fun k => !r k, fun k => invColumn (dx _) (dy _) (H k)⟩

theorem Flat.inv' (dy : Digits 3 Y) (h : Flat (inv Y)) : Flat Y := by
  obtain ⟨s,m,a,q,l,r,p,w⟩ := h
  refine ⟨s,m,a,4-q,l,r,?_,?_⟩
  · intro i
    have := p i
    have := dy (s+i+m)
    have := dy (s+i)
    unfold inv at *
    omega
  · intro i j u v e
    have := w i j u v e
    have := dy (s+i)
    have := dy (s+j)
    unfold inv at *
    omega

theorem from2 (hy : y < 2) (h : Column 3 2 y c d C D) :
    c.toNat = y ∧ D.toNat + y = 1 ∧ (y = 0 → C = false) := by
  cases c <;> cases d <;> cases C <;> cases D <;> simp [Column] at h ⊢ <;> omega

theorem stepTwo {i : Nat} (dy : Digits 2 Y) (h : Outside 3 X Y)
    (a : X i = 2) (next : X (i+1) < 2) (j : Nat) :
    ∃ d C D, ∃ c : Bool, c.toNat + Y j = 1 ∧
      Column 3 (X (i+2)) (Y (j+2)) c d C D := by
  obtain ⟨l,r,H⟩ := h i j
  have E := H 0
  rw [Nat.add_zero,Nat.add_zero,a] at E
  have lim := dy (j+1)
  have f := ordinary (b:=3) (a:=0) (by decide) (by omega) (by omega) (H 1)
  exact ⟨_,_,_,_,by rw [f.1]; exact (from2 (dy j) E).2.1,H 2⟩

theorem shortPeriodFlat (dy : Digits 2 Y) (e : ∀ i, Y (i+2) = Y i) : Flat Y := by
  by_cases r : Y 0 = Y 1
  · apply constantFlat
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases j : i = 0
      · rw [j]
      by_cases j : i = 1
      · rw [j,r]
      rw [show i = i-2+2 by omega,e]
      exact ih _ (by omega)
  have f : Y 0 + Y 1 = 1 := by
    have := dy 0
    have := dy 1
    omega
  apply antiOne
  intro i
  induction i with
  | zero => exact f
  | succ i ih =>
    have p : Y (i+1+1) = Y i := e i
    rw [p,Nat.add_comm]
    exact ih

theorem cyclic (py : Period Y v) (hv : 0 < v) (f : Nat → Nat → Prop)
    (tr : ∀ a b c, f a b → f b c → f a c) (h : ∀ i, f (Y i) (Y (i+2))) (i : Nat) :
    f (Y (i+2)) (Y i) := by
  have go (k : Nat) : f (Y (i+2)) (Y (i+2+2*(k+1))) := by
    induction k with
    | zero => exact h _
    | succ k ih =>
      rw [Nat.mul_succ 2 (k+1),← Nat.add_assoc]
      exact tr _ _ _ ih (h _)
  have t := go (v+v-2)
  rw [show i+2+2*(v+v-2+1) = i+v+v+v+v by omega, py, py, py, py] at t
  exact t

/-- In ternary the outside symbol 2 would force a two-step
ordinary period or a two-step complement on the other side. -/
theorem thirdColor (dx : Digits 3 X) (dy : Digits 2 Y)
    (py : Period Y v) (hv : 0 < v) (h : Outside 3 X Y)
    (rise : ∃ j, Y j = 0 ∧ Y (j+1) = 1) {i : Nat} (a : X i = 2) : Flat Y := by
  have next : X (i+1) < 2 := by
    obtain ⟨j,u,w⟩ := rise
    obtain ⟨l,r,H⟩ := h i j
    have E := H 0
    rw [Nat.add_zero,Nat.add_zero,a] at E
    have t := (from2 (dy j) E).2.2 u
    have := dx (i+1)
    by_cases d : X (i+1) = 2
    · have J := H 1
      rw [d] at J
      have := (from2 (dy (j+1)) J).1
      simp [t,w] at this
    omega
  have bit (j) := stepTwo dy h a next j
  have := dx (i+2)
  by_cases u : X (i+2) = 0
  · have le (j) : Y (j+2) ≤ Y j := by
      obtain ⟨_,_,_,c,e,H⟩ := bit j
      have := dy (j+2)
      by_cases q : Y (j+2) = 1
      · rw [u,q] at H
        rw [(from01 H).1] at e
        simp at e
        omega
      omega
    apply shortPeriodFlat dy
    intro j
    exact Nat.le_antisymm (le j)
      (cyclic py hv (· ≥ ·) (fun _ _ _ e f => Nat.le_trans f e) le j)
  by_cases u : X (i+2) = 1
  · have le (j) : Y j ≤ Y (j+2) := by
      obtain ⟨_,_,_,c,e,H⟩ := bit j
      have := dy j
      by_cases q : Y (j+2) = 0
      · rw [u,q] at H
        rw [(from10 H).1] at e
        simp at e
        omega
      omega
    apply shortPeriodFlat dy
    intro j
    exact Nat.le_antisymm (cyclic py hv (· ≤ ·) (fun _ _ _ => Nat.le_trans) le j) (le j)
  have w : X (i+2) = 2 := by omega
  apply antiTwo
  intro j
  obtain ⟨_,_,_,c,e,H⟩ := bit j
  rw [w] at H
  rw [(from2 (dy _) H).1,Nat.add_comm] at e
  exact e

theorem word01 (hv : 0 < v) (cop : Nat.Coprime v u)
    (px : Period X u) (py : Period Y v) (dx : Digits 3 X) (dy : Digits 2 Y)
    (h : Outside 3 X Y) : Flat Y := by
  apply Classical.byContradiction
  intro nf
  have z : ∃ i, Y i = 0 := by
    apply Classical.byContradiction
    intro e
    have all (i) : Y i = 1 := by
      have l : Y i ≠ 0 := fun g => e ⟨i,g⟩
      have := dy i
      omega
    exact nf (constantFlat fun i => (all i).trans (all 0).symm)
  have rise : ∃ j, Y j = 0 ∧ Y (j+1) = 1 := by
    apply Classical.byContradiction
    intro e
    obtain ⟨i,t⟩ := z
    have all (k) : Y (i+k) = 0 := by
      induction k with
      | zero => exact t
      | succ k ih =>
        have l : Y (i+k+1) ≠ 1 := fun g => e ⟨i+k,ih,g⟩
        have := dy (i+k+1)
        exact show Y (i+k+1) = 0 by omega
    exact nf (Flat.shift (s:=i) (constantFlat fun k => (all k).trans t.symm))
  have hx (i) : X i = 0 ∨ X i = 0+1 := by
    have := dx i
    have ne : X i ≠ 2 := fun e => nf (thirdColor dx dy py hv h rise e)
    omega
  obtain ⟨j,_,t⟩ := rise
  exact noOrdinary (by decide) hv cop px py h hx (fun i => by have := dy i; omega) z ⟨j+1,t⟩

/-! Reduction to the periodic conditions above from one outside alignment
and the progression of reflection axes in a two-word family. -/
def Moves (P : Nat → Prop) (a : Nat) := ∀ i, P i → P (i+a)
variable {P : Nat → Prop}

theorem Moves.mul (p : Moves P a) (k : Nat) : Moves P (a*k) := by
  intro i hi
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact p _ ih

theorem back (hv : 0 < v) (p : ∀ i, P (i+v) → P i) (h : Moves P a) (t : Nat) :
    P (t+a) → P t := by
  intro u
  have q := h.mul (v-1) _ u
  rw [Nat.add_assoc, show a+a*(v-1) = v*a by
        rw [Nat.mul_comm v a]
        have := Nat.mul_succ a (v-1)
        rw [show (v-1).succ = v by omega] at this
        omega] at q
  have aux (k) : P (t+v*k) → P t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact fun w => ih (p _ w)
  exact aux a q

theorem movesGcd (hv : 0 < v) (p : ∀ i, P (i+v) → P i) (a b : Nat)
    (ha : Moves P a) (hb : Moves P b) : Moves P (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 n => simpa using hb
  | H1 m n hm ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    intro i hi
    apply back hv p (ha.mul (n/m))
    rw [Nat.add_assoc, Nat.mod_add_div]
    exact hb i hi

/-- A periodic property holding along a progression of coprime
stride holds at every nonnegative index. -/
theorem cover (hv : 0 < v) (cop : Nat.Coprime v u)
    (per : ∀ i, P (i+v) ↔ P i) (s : Nat) (h : P s) (step : Moves P u) :
    ∀ t, P t := by
  have move : Moves P 1 := by
    have a := movesGcd hv (fun i => (per i).1) v u (fun i => (per i).2) step
    rwa [Nat.coprime_iff_gcd_eq_one.mp cop] at a
  intro t
  have w : P (s+t) := by simpa using move.mul t s h
  exact back hv (fun i => (per i).1) (a:=s) (by simpa using move.mul s) t
    (by rw [Nat.add_comm]; exact w)

def Aligned (b : Nat) (X Y : Word) :=
  ∃ c d : Nat → Bool, ∀ i, Column b (X i) (Y i) (c i) (d i) (c (i+1)) (d (i+1))

theorem outsideFromOne (hv : 0 < v) (cop : Nat.Coprime v u)
    (px : Period X u) (py : Period Y v) (h : Aligned b X Y) : Outside b X Y := by
  intro s
  let Q := fun t => Aligned b (Shift X s) (Shift Y t)
  have per (t) : Q (t+v) ↔ Q t := by
    have eq : Shift Y (t+v) = Shift Y t := by
      funext i
      unfold Shift
      rw [show t+v+i = t+i+v by omega,py]
    unfold Q
    rw [eq]
  apply cover hv cop per s
  · obtain ⟨l,r,g⟩ := h
    exact ⟨fun i => l (s+i), fun i => r (s+i), fun i => g (s+i)⟩
  · intro t g
    obtain ⟨l,r,H⟩ := g
    refine ⟨fun i => l (u+i), fun i => r (u+i), fun i => ?_⟩
    have w := H (u+i)
    unfold Shift at w ⊢
    rw [show s+(u+i) = s+i+u by omega,px,← Nat.add_assoc t] at w
    exact w

/-- An output strip read in the direction of carry propagation.
The input reflection is i ↦ a-i. The two equations bound the raw
sum and equate it in reflected positions. -/
def Axis (b v : Nat) (Z : Word) (a : Nat) :=
  ∃ c : Nat → Bool,
    (∀ i, (c i).toNat ≤ Z i + b*(c (i+1)).toNat ∧
      Z i + b*(c (i+1)).toNat ≤ 2*(b-1) + (c i).toNat) ∧
    ∀ i j, (i+j)%v = a%v →
      Column b (Z i) (Z j) (c i) (c (j+1)) (c (i+1)) (c j)

variable {Z : Word}

theorem allAxes {g t : Nat} (hv : 0 < v) (cop : Nat.Coprime v g)
    (h : ∀ k, Axis b v Z (t+g*k)) : ∀ a, Axis b v Z a := by
  let Q := fun i => ∃ k, (t+g*k)%v = i%v
  have per (i) : Q (i+v) ↔ Q i := by simp [Q]
  have add : Moves Q g := by
    intro i z
    obtain ⟨k,q⟩ := z
    refine ⟨k+1,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_mod, q, ← Nat.add_mod]
  intro a
  obtain ⟨k,e⟩ := cover hv cop per t ⟨0,by simp⟩ add a
  obtain ⟨c,r,s⟩ := h k
  exact ⟨c,r,fun i j E => s i j (E.trans e.symm)⟩

theorem simpleInside (h : ∀ a, Axis b v Z a) : Inside b Z := by
  constructor
  · intro i j
    obtain ⟨c,_,t⟩ := h (i+j)
    exact ⟨_,_,_,_,t i j rfl⟩
  · intro i
    obtain ⟨c,_,t⟩ := h (i+(i+1))
    exact ⟨_,_,_,t i (i+1) rfl⟩

theorem makeMirror (h : ∀ a, Axis 3 v Z a) : Mirror Z := by
  intro i j
  obtain ⟨c,_,t⟩ := h (i+j)
  refine ⟨fun k => c (i+k),fun k => c (j+1-k),fun k hk => ?_⟩
  have p := t (i+k) (j-k) (by rw [show i+k+(j-k) = i+j by omega])
  rw [show j-k+1 = j+1-k by omega] at p
  change Column 3 _ _ _ _ _ (c (j+1-(k+1)))
  rw [show j+1-(k+1) = j-k by omega]
  exact p

theorem list_last (Y : Word) (i k) : block Y i (k+1) = block Y i k ++ [Y (i+k)] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [block, ih, block, List.cons_append]
    rw [show i+1+k = i+(k+1) by omega]

theorem oneBool (f : Bool → Bool) (w : Bool) (h : f w = true) :
    [false,true].any f = true := by
  cases w <;> simp [h]

theorem makeCentered (h : ∀ a, Axis b v Z a) : Centered b Z := by
  intro i n
  obtain ⟨c,R,T⟩ := h (i+i+n-1)
  suffices aux : ∀ k j, (j+j+k-1)%v = (i+i+n-1)%v →
      segment b (block Z j k) (c j) (c (j+k)) = true from
    oneBool _ (c i) (oneBool _ (c (i+n)) (aux n i rfl))
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j eq
    match k with
    | 0 => simp [block,segment]
    | 1 => simp [block,segment,R j]
    | k+2 =>
      have step := T j (j+(k+1)) (by rw [show j+(j+(k+1)) = j+j+(k+2)-1 by omega]; exact eq)
      rw [block,block,segment]
      apply oneBool _ (c (j+1))
      apply oneBool _ (c (j+(k+1)))
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      have tail : Z (j+1) :: block Z (j+1+1) k =
          block Z (j+1) k ++ [Z (j+(k+1))] := by
        simpa only [block,show j+1+k = j+(k+1) by omega] using list_last Z (j+1) k
      rw [tail,List.dropLast_concat]
      constructor
      · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
        exact ⟨step,R j⟩
      · rw [show j+(k+1) = j+1+k by omega]
        exact ih k (by omega) (j+1)
          (by rw [show j+1+(j+1)+k-1 = j+j+(k+2)-1 by omega];exact eq)

/-- The copy of the long word in the outer strip can have the
opposite reading direction from the copy in the center. Only the
inclusion of its alphabet is needed. -/
theorem transferInside (hb : 4 ≤ b) (dz : Digits b Z) (h : Inside b Z)
    (letters : ∀ i, ∃ j, Y i = Z j) : Inside b Y := by
  constructor
  · intro i j
    obtain ⟨s,u⟩ := letters i
    obtain ⟨t,w⟩ := letters j
    rw [u,w]
    exact h.1 s t
  intro i
  by_cases e : Y i = Y (i+1)
  · exact ⟨false,false,false,by simp [Column,e]⟩
  have nc : ¬ ∀ k, Z k = Z 0 := by
    intro f
    obtain ⟨s,u⟩ := letters i
    obtain ⟨t,w⟩ := letters (i+1)
    exact e (u.trans ((f s).trans ((f t).symm.trans w.symm)))
  obtain ⟨s,f⟩ := differs nc
  have pick : ∃ a i j, Z i = a ∧ Z j = a+1 := by
    rcases closeNeighbor (by omega) (dz s) (dz (s+1)) (h.2 s) with v | v | v
    · exact (f v).elim
    · exact ⟨Z s,s,s+1,rfl,v.symm⟩
    · exact ⟨Z (s+1),s+1,s,rfl,v.symm⟩
  obtain ⟨a,j,k,u,w⟩ := pick
  have lim : a+1 < b := w ▸ dz k
  have colors (l) : Y l = a ∨ Y l = a+1 := by
    obtain ⟨t,v⟩ := letters l
    rw [v]
    exact adjacentAlphabet hb lim (dz t) (u ▸ h.1 t j) (w ▸ h.1 t k)
  have := colors i
  have := colors (i+1)
  by_cases lt : Y i < Y (i+1)
  · exact ⟨false,true,true,by simp [Column];omega⟩
  · exact ⟨true,false,false,by simp [Column];omega⟩

theorem ternaryViews (hv : 0 < v) (cop : Nat.Coprime v u)
    (px : Period X u) (py : Period Y v) (pz : Period Z v)
    (dx : Digits 3 X) (dy : Digits 3 Y) (dz : Digits 3 Z)
    (h : Outside 3 X Y) (mir : Mirror Z)
    (letters : ∀ i, ∃ j, Y i = Z j) : Flat Y ∨ Flat Z := by
  by_cases t : ∃ i, Y i = 2
  · by_cases z : ∃ i, Y i = 0
    · obtain ⟨i,f⟩ := z
      obtain ⟨j,g⟩ := t
      obtain ⟨l,a⟩ := letters i
      obtain ⟨r,b⟩ := letters j
      exact .inr (extremes dz pz hv mir ⟨l,a.symm.trans f⟩ ⟨r,b.symm.trans g⟩)
    · left
      apply Flat.inv' dy
      apply word01 hv cop (X:=inv X) _ _ (invDigits _) _ (h.inv' dx dy)
      · intro i; simp [inv,px i]
      · intro i; simp [inv,py i]
      · intro i
        have e : Y i ≠ 0 := fun g => z ⟨i,g⟩
        unfold inv
        omega
  · left
    apply word01 hv cop px py dx _ h
    intro i
    have e : Y i ≠ 2 := fun g => t ⟨i,g⟩
    have := dy i
    omega

/-- The short strip has period u. The two readings of the long
strip have period v. The central reflection axis advances by a
stride coprime to v each time the repetition parameter increases by one. -/
theorem movingAxis {g t} (hb : 2 ≤ b) (hv : 0 < v) (cop : Nat.Coprime v u)
    (px : Period X u) (py : Period Y v) (pz : Period Z v)
    (dx : Digits b X) (dy : Digits b Y) (dz : Digits b Z)
    (letters : ∀ i, ∃ j, Y i = Z j) (h : Aligned b X Y)
    (hg : Nat.Coprime v g) (f : ∀ k, Axis b v Z (t+g*k)) : Flat Y ∨ Flat Z := by
  have out := outsideFromOne hv cop px py h
  have ax := allAxes hv hg f
  by_cases b₂ : b = 2
  · subst b
    exact .inr (binary dz (makeCentered ax))
  by_cases b₃ : b = 3
  · subst b
    exact ternaryViews hv cop px py pz dx dy dz out (makeMirror ax) letters
  have inn := transferInside (by omega) dz (simpleInside ax) letters
  exact .inl (constantFlat (largeBase (by omega) hv cop px py dx dy out inn))

end Overlap

#print axioms Overlap.movingAxis
