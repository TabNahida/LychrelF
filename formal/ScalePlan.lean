import ScaleStretch

/-! Encode an eight-gap schedule and concatenate symbolic and ordinary stretches. -/
namespace ScaleDigits

def gap (L : Nat) (k : Nat) : List Beat :=
  List.replicate (L-1-k) .quiet ++ List.replicate k .land ++ [.gain]

def rounds (L : Nat) : Nat → List Beat
  | 0 => []
  | n+1 => gap L 0 ++ rounds L n

def plan (L : Nat) := gap (L+1) 0 ++ gap L 1 ++ rounds L 6

def march (B : Digit) (p : Part) : Tape → List Beat → Option Tape
  | x,[] => some x
  | x,e :: es =>
    match next B p e x with
    | none => none
    | some y => march B p y es

def checkLine (B : Digit) (p : Part) (x : Tape) (es : List Beat) : Bool :=
  (march B p x es).isSome

variable {m n b L i j k l r : Nat} {p : Part} {B : Digit}
  {x y z : Tape} {es : List Beat}

theorem marchOK (eq : B.atUV i j = b) (h : march B p x es = some y) :
    Line b p (showAt x i j) es (showAt y i j) := by
  induction es generalizing x with
  | nil =>
    simp only [march,Option.some.injEq] at h
    subst y
    exact .nil _
  | cons e es ih =>
    simp only [march] at h
    split at h
    · contradiction
    · rename_i w hw
      exact .cons (nextOK eq hw) (ih h)

theorem concrete (h : checkLine B p x es) (eq : B.atUV i j = b) :
    ∃ v, Line b p (showAt x i j) es v := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
  exact ⟨_, marchOK eq hy⟩

structure Patch where
  wait : Nat
  slopes : Row

def bridge (m : Nat) (p : Part) (x : Tape) (L k : Nat) (s : Patch) : Option Tape :=
  if s.wait+1+k ≤ L then do
    let y ← march (base m) p x (List.replicate s.wait .quiet)
    let z ← stretch m p y s.slopes
    march (base m) p z (gap (L-s.wait) k)
  else none

theorem copies {α : Type} (n k : Nat) (a : α) :
    List.replicate (n+k) a = List.replicate n a ++ List.replicate k a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem bridgeOK {s : Patch} (hm : 0<m) (h : bridge m p x L k s = some y) (n : Nat) :
    Line (m*2^n-1) p (atN x n) (gap (L+n) k) (atN y n) := by
  simp only [bridge] at h
  split at h
  · rename_i len
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,q⟩ := Option.bind_eq_some_iff.mp h
    have f := (marchOK (base_at hm n) hu).join (stretchOK hv hm n)
    have g := f.join (marchOK (base_at hm n) q)
    have eq : L+n-1-k = s.wait+n+(L-s.wait-1-k) := by omega
    unfold gap at *
    rw [eq,copies,copies]
    simpa only [atN,List.append_assoc] using g
  · contradiction

def chain (m : Nat) (p : Part) (L : Nat) : Tape → List Patch → Option Tape
  | x,[] => some x
  | x,s :: ss => do
    let y ← bridge m p x L 0 s
    chain m p L y ss

theorem chainOK {ss : List Patch} (hm : 0<m) (h : chain m p L x ss = some y) (n : Nat) :
    Line (m*2^n-1) p (atN x n) (rounds (L+n) ss.length) (atN y n) := by
  induction ss generalizing x with
  | nil =>
    simp only [chain,Option.some.injEq] at h
    subst y
    exact .nil _
  | cons s ss ih =>
    rw [chain] at h
    obtain ⟨u,hu,q⟩ := Option.bind_eq_some_iff.mp h
    exact (bridgeOK hm hu n).join (ih q)

def complete (m : Nat) (p : Part) (x : Tape) (L : Nat) : List Patch → Bool
  | s :: t :: ss =>
    ss.length == 6 && (do
      let y ← bridge m p x (L+1) 0 s
      let z ← bridge m p y L 1 t
      chain m p L z ss).isSome
  | _ => false

theorem allScales {ss : List Patch} (hm : 0<m) (h : complete m p x L ss) (n : Nat) :
    ∃ u, Line (m*2^n-1) p (atN x n) (plan (L+n)) u := by
  match ss with
  | s :: t :: ss =>
    simp only [complete,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨len,q⟩ := h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp q
    obtain ⟨y,hy,hz⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨z,hw,hf⟩ := Option.bind_eq_some_iff.mp hz
    have f := ((bridgeOK hm hy n).join (bridgeOK hm hw n)).join (chainOK hm hf n)
    rw [len,show L+1+n=L+n+1 by omega] at f
    exact ⟨_,f⟩
  | [] | [_] => contradiction

end ScaleDigits
