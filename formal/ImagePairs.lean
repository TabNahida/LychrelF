import Ordinary

/-!
All fixed-width preimages of one reverse-and-add output. The outer
digits are a and c. The next image fixes their sum uniquely. The
remaining independent choices are exactly the splits of each sum.
-/
namespace ImagePairs
open Coded
variable {b : Nat}
set_option maxHeartbeats 1200000

def wrap (a : Fin b) (w : Word b) (c : Fin b) : Word b := a::(w ++ [c])

def layer (b n q z : Nat) := q + b*(q*b^n+z)

theorem sum (a c : Fin b) (w : Word b) :
    mirrorSum (wrap a w c) = layer b w.length (a.val+c.val) (mirrorSum w) := by
  have h := sum_wrap (Pair.mk [a] [c]) w rfl
  change mirrorSum (wrap a w c) = _ at h
  rw [h]
  simp only [List.reverse_singleton,List.length_singleton,Nat.pow_one,layer]
  have one (x : Fin b) : value [x] = x.val := by simp [value,fromLow]
  rw [one,one]
  grind

theorem separates {u v x y : Nat} (h : u < v)
    (e : u + b*x = v + b*y) : u+b ≤ v := by
  by_cases le : x ≤ y
  · have := Nat.mul_le_mul_left b le
    omega
  have t := Nat.mul_le_mul_left b (show y+1 ≤ x by omega)
  rw [Nat.mul_add,Nat.mul_one] at t
  omega

theorem order {n u v x y : Nat} (hb : 1 < b) (small : x < 2*b^n)
    (e : layer b n u x = layer b n v y) : v ≤ u := by
  by_cases h : v ≤ u
  · exact h
  unfold layer at e
  have s := separates (b:=b) (show u < v by omega) e
  have a := Nat.mul_le_mul_right (b^n) s
  rw [Nat.add_mul] at a
  have t := Nat.mul_le_mul_right (b^n) (show 2 ≤ b from hb)
  have z := Nat.mul_le_mul_left b (show u*b^n+x ≤ v*b^n+y by omega)
  omega

theorem unique {u v : Word b} {x y : Nat} (hb : 1 < b) (n : Nat)
    (lu : u.length = n) (lv : v.length = n)
    (e : layer b n x (mirrorSum u) = layer b n y (mirrorSum v)) :
    x = y ∧ mirrorSum u = mirrorSum v := by
  have bound (w : Word b) (len : w.length = n) : mirrorSum w < 2*b^n := by
    have p := EndpointGrowth.word_bound hb w
    have q := EndpointGrowth.word_bound hb w.reverse
    rw [List.length_reverse,len] at q
    rw [len] at p
    unfold mirrorSum
    omega
  have same := Nat.le_antisymm (order hb (bound v lv) e.symm) (order hb (bound u lu) e)
  subst y
  unfold layer at e
  exact ⟨rfl, Nat.add_left_cancel (Nat.mul_left_cancel (by omega : 0 < b) (Nat.add_left_cancel e))⟩

theorem peel {n : Nat} {w : Word b} (len : w.length = n+2) :
    ∃ (a c : Fin b) (u : Word b), w = wrap a u c ∧ u.length = n := by
  cases w with
  | nil => simp at len
  | cons a rest =>
    cases h : rest.reverse with
    | nil => simp at h; simp [h] at len
    | cons c us =>
      have t := congrArg List.reverse h
      simp only [List.reverse_reverse,List.reverse_cons] at t
      rw [t] at len
      exact ⟨a,c,us.reverse,by rw [t]; rfl,by simpa using len⟩

theorem product (m n : Nat) (pos : 0 < m) :
    ∃ f : Fin (m*n) → Fin m × Fin n, Function.Injective f ∧ Function.Surjective f := by
  let f (i : Fin (m*n)) : Fin m × Fin n :=
    (⟨i.val % m,Nat.mod_lt _ pos⟩,⟨i.val / m,(Nat.div_lt_iff_lt_mul pos).mpr
      (by exact Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩)
  refine ⟨f,?_,?_⟩
  · intro i j e
    have x := congrArg (fun r => r.1.val) e
    have y := congrArg (fun r => r.2.val) e
    dsimp only [f] at x y
    apply Fin.ext
    conv => lhs; rw [← Nat.mod_add_div i.val m]
    rw [x,y,Nat.mod_add_div]
  · rintro ⟨i,j⟩
    have lim := Nat.mul_le_mul_left m j.isLt
    rw [Nat.mul_succ] at lim
    refine ⟨⟨i.val+m*j.val,by omega⟩,?_⟩
    simp [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt i.isLt]

def start (b f q : Nat) := max f (q+1-b)
def ways (b f q : Nat) := min b (q+1) - start b f q

def count (b : Nat) : List Nat → Nat → Nat
  | [], _ => 1
  | q::qs, f => ways b f q * count b qs 0

def span (w : Word b) (qs : List Nat) := 2*qs.length+w.length

def image (w : Word b) : List Nat → Nat
  | [] => mirrorSum w
  | q::qs => layer b (span w qs) q (image w qs)

def oddSum : List Nat → Bool
  | [] => false
  | q::qs => (q%2 == 1) || oddSum qs

def Fits (m : Word b) (qs : List Nat) (f : Nat) (w : Word b) : Prop :=
  w.length = span m qs ∧ f ≤ lead w ∧ mirrorSum w = image m qs

theorem splits (b f q : Nat) :
    ∃ s : Fin (ways b f q) → Fin b × Fin b,
      Function.Injective s ∧
      (∀ i, f ≤ (s i).1.val ∧ (s i).1.val + (s i).2.val = q) ∧
      (∀ a c : Fin b, f ≤ a.val → a.val+c.val = q → ∃ i, s i = (a,c)) := by
  let s (i : Fin (ways b f q)) : Fin b × Fin b :=
    have h := i.isLt
    have r : i.val < min b (q+1) - max f (q+1-b) := h
    (⟨start b f q+i.val,by unfold start; omega⟩,
     ⟨q-(start b f q+i.val),by unfold start; omega⟩)
  refine ⟨s,?_,?_,?_⟩
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun p => p.1.val) h))
  · intro i
    have h := i.isLt
    dsimp only [s]
    unfold ways start at *
    omega
  · intro a c ha eq
    have low : start b f q ≤ a.val := by unfold start; omega
    refine ⟨⟨a.val-start b f q,by unfold ways; omega⟩,?_⟩
    exact Prod.ext (Fin.ext (by dsimp only [s]; omega)) (Fin.ext (by dsimp only [s]; omega))

theorem unwrap {a c d e : Fin b} {u v : Word b}
    (z : wrap a u c = wrap d v e) : a = d ∧ c = e ∧ u = v := by
  simp only [wrap,List.cons.injEq] at z
  have eq := z.2
  have r := List.append_inj eq (by
    have := congrArg List.length eq
    simpa using this)
  exact ⟨z.1,by simpa using r.2,r.1⟩

theorem odd {a c : Fin b} {u : Word b} {q : Nat} {qs : List Nat}
    (s : a.val+c.val = q) (different : oddSum qs = true → u ≠ u.reverse)
    (flag : oddSum (q::qs) = true) : wrap a u c ≠ (wrap a u c).reverse := by
  intro eq
  have e : wrap a u c = wrap c u.reverse a := by
    rw [eq]
    simp [wrap]
  have p := unwrap e
  simp only [oddSum,Bool.or_eq_true,beq_iff_eq] at flag
  rcases flag with flag|flag
  · rw [p.1] at s
    omega
  · exact different flag p.2.2

theorem tiny {m w : Word b} (short : m.length ≤ 1)
    (len : w.length = m.length) (eq : mirrorSum w = mirrorSum m) : w = m := by
  cases m with
  | nil => simpa using len
  | cons a u =>
    have t : u = [] := by simpa using short
    subst u
    cases w with
    | nil => simp at len
    | cons c v =>
      have z : v = [] := by simpa using len
      subst v
      simp [mirrorSum,value,fromLow] at eq
      rw [Fin.ext (show c.val = a.val by omega)]

theorem enumerate (hb : 1 < b) (m : Word b) (short : m.length ≤ 1)
    (qs : List Nat) (f : Nat) (nonzero : 0 < count b qs f) (edge : qs = [] → f = 0) :
    ∃ g : Fin (count b qs f) → Word b, Function.Injective g ∧
      (∀ i, Fits m qs f (g i) ∧ (oddSum qs = true → g i ≠ (g i).reverse)) ∧
      (∀ w, Fits m qs f w → ∃ i, g i = w) := by
  induction qs generalizing f with
  | nil =>
    have hf := edge rfl
    subst f
    refine ⟨fun _ => m, fun i j _ => Fin.ext (by have : count b [] 0 = 1 := rfl; omega),?_,?_⟩
    · simp [Fits,span,image,oddSum]
    · intro w h
      exact ⟨⟨0,nonzero⟩,(tiny short (by simpa [span] using h.1) h.2.2).symm⟩
  | cons q qs ih =>
    rw [count] at nonzero
    have p : 0 < ways b f q := Nat.pos_of_ne_zero fun e => by simp [e] at nonzero
    have t : 0 < count b qs 0 := Nat.pos_of_ne_zero fun e => by simp [e] at nonzero
    obtain ⟨g,gi,good,onto⟩ := ih 0 t (fun _ => rfl)
    obtain ⟨s,si,sg,so⟩ := splits b f q
    obtain ⟨h,hi,ho⟩ := product (ways b f q) (count b qs 0) p
    let out (i : Fin (ways b f q * count b qs 0)) :=
      wrap (s (h i).1).1 (g (h i).2) (s (h i).1).2
    rw [count]
    refine ⟨out,?_,?_,?_⟩
    · intro i j e
      have z := unwrap e
      exact hi (Prod.ext (si (Prod.ext z.1 z.2.1)) (gi z.2.2))
    · intro i
      have a := sg (h i).1
      have d := good (h i).2
      refine ⟨⟨?_,a.1,?_⟩,odd a.2 d.2⟩
      · simp only [out,wrap,List.length_cons,List.length_append,List.length_nil,d.1.1,span]
        omega
      · dsimp only [out]
        rw [sum,d.1.1,a.2,d.1.2.2,image]
    · intro w hw
      obtain ⟨a,c,u,rfl,len⟩ := peel (n:=span m qs) (w:=w) (by
        have := hw.1
        simp only [span,List.length_cons] at *
        omega)
      have z := hw.2.2
      rw [sum,len,image] at z
      have r := (good ⟨0,t⟩).1
      rw [← r.2.2] at z
      have e := unique hb _ len r.1 z
      obtain ⟨i,ei⟩ := so a c hw.2.1 e.1
      obtain ⟨j,ej⟩ := onto u ⟨len,Nat.zero_le _,e.2.trans r.2.2⟩
      obtain ⟨k,ek⟩ := ho (i,j)
      refine ⟨k,?_⟩
      simp only [out,ek,ei,ej]

/-- Exact cardinality of the one-step inverse at the specified width.
    An odd pair sum is a certificate that every preimage is nonpalindromic. -/
theorem fiber (hb : 1 < b) {m : Word b} (short : m.length ≤ 1) (qs : List Nat)
    (nonzero : 0 < count b qs 1) (flag : oddSum qs = true)
    (safe : Lychrel hb (image m qs)) :
    ∃ g : Fin (count b qs 1) → Nat, Function.Injective g ∧
      (∀ i, Lychrel hb (g i)) ∧
      (∀ n, (Ordinary.width b n = span m qs ∧ n + Ordinary.rev b n = image m qs) ↔
        ∃ i, g i = n) := by
  have active : qs ≠ [] := by rintro rfl; simp [oddSum] at flag
  have long : 0 < span m qs := by cases qs <;> simp [span] at * <;> omega
  obtain ⟨f,inj,good,onto⟩ := enumerate hb m short qs 1 nonzero (fun e => (active e).elim)
  have rep (i : Fin (count b qs 1)) :
      digits hb (value (f i)) = (f i).reverse := (correct hb _ (good i).1.2.1).2
  have reached (i : Fin (count b qs 1)) :
      value (f i) + Ordinary.rev b (value (f i)) = image m qs := by
    rw [Ordinary.reversal hb,rep]
    exact (good i).1.2.2
  refine ⟨fun i => value (f i),?_,?_,?_⟩
  · intro i j eq
    apply inj
    apply List.reverse_inj.mp
    rw [← rep,← rep]
    exact congrArg (digits hb) eq
  · intro i
    rw [Ordinary.equivalence hb]
    refine ⟨Nat.lt_of_lt_of_le (by rw [(good i).1.1]; exact long)
      (correct hb _ (good i).1.2.1).1,?_⟩
    intro s
    cases s with
    | zero =>
      rw [Ordinary.orbit]
      intro eq
      have h := (Ordinary.palindrome hb _).mp eq
      rw [rep,List.reverse_reverse] at h
      exact (good i).2 flag h.symm
    | succ t =>
      have z : Ordinary.orbit b (value (f i)) (t+1) = Ordinary.orbit b (image m qs) t := by
        induction t with
        | zero => exact reached i
        | succ t ih => exact congrArg (fun x => x + Ordinary.rev b x) ih
      rw [z]
      exact ((Ordinary.equivalence hb _).mp safe).2 t
  · intro n
    constructor
    · rintro ⟨l,v⟩
      have pos : 0 < n := by
        by_cases zero : n = 0
        · subst n
          rw [Ordinary.width] at l
          simp at l
          omega
        omega
      have r := EndpointGrowth.standard_form hb n
      have x : value (digits hb n).reverse = n := by
        rw [value,List.reverse_reverse,r.1]
      rw [Ordinary.width_eq hb] at l
      have h : Fits m qs 1 (digits hb n).reverse := by
        refine ⟨by rw [List.length_reverse,l],r.2 pos,?_⟩
        rw [mirrorSum,x,List.reverse_reverse,← Ordinary.reversal hb,v]
      obtain ⟨i,e⟩ := onto _ h
      exact ⟨i,(congrArg value e).trans x⟩
    · rintro ⟨i,rfl⟩
      exact ⟨by rw [Ordinary.width_eq hb,rep,List.length_reverse,(good i).1.1],reached i⟩

end ImagePairs
