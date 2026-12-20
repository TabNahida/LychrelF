import DecimalStep

/-!
Contracting a four-phase group outwards. The time axis may be any
bi-infinite sequence, and in particular any closed walk repeated forever.
Only a necessary condition for each edge is retained.
-/
namespace FourPhase

abbrev Stream := Int → Cut
def flat (i : Cut) : Stream := fun _ => i

def Layer (o i : Stream) : Prop :=
  ∃ q : Int → Nat, ∀ t, Block (o t) (i t) (q t) (q (t+1))

def Path : Nat → Stream → Stream → Prop
  | 0, o, i => o = i
  | k+1, o, i => ∃ m, Path k o m ∧ Layer m i

structure Edge where
  a : Nat
  b : Nat
  cut : Cut
  first : Cut
deriving Repr

def join (e : Edge) (v : Link) (initial : Bool) : Edge :=
  ⟨19*e.a+v.a, 19*e.b+v.b, v.cut, if initial then v.cut else e.first⟩

def extend (es : List Edge) (initial : Bool) : List Edge :=
  es.flatMap fun e => (invert e.cut).map fun v => join e v initial

def trim (es : List Edge) : List Edge :=
  let starts := (es.map Edge.a).eraseDups
  let ends := (es.map Edge.b).eraseDups
  es.filter fun e => ends.contains e.a && starts.contains e.b

def grow (es : List Edge) (initial : Bool := false) := trim (extend es initial)

def Tracks (es : List Edge) (i m : Stream) : Prop :=
  ∃ a : Int → Nat, ∀ t, Edge.mk (a t) (a (t+1)) (i t) (m t) ∈ es

theorem trim_ok {es : List Edge} {i m : Stream} (p : Tracks es i m) :
    Tracks (trim es) i m := by
  obtain ⟨a,f⟩ := p
  refine ⟨a,fun t => List.mem_filter.mpr ⟨f t,?_⟩⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.contains_iff_mem.mpr
    apply List.mem_eraseDups.mpr
    refine List.mem_map.mpr ⟨_,f (t-1),?_⟩
    simp
  · apply List.contains_iff_mem.mpr
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨_,f (t+1),rfl⟩

theorem grow_ok {es : List Edge} {o i m : Stream} (p : Tracks es i m)
    (s : Layer o i) (initial : Bool := false) :
    Tracks (grow es initial) o (if initial then o else m) := by
  obtain ⟨a,f⟩ := p
  obtain ⟨q,h⟩ := s
  apply trim_ok
  refine ⟨fun t => 19*a t + q t,fun t => ?_⟩
  refine List.mem_flatMap.mpr ⟨_,f t,List.mem_map.mpr ⟨_,invert_complete (h t),?_⟩⟩
  cases initial <;> rfl

def start (d : Cut) : List Edge := [⟨0,0,d,d⟩]
def one (d : Cut) := grow (start d) true
def two (d : Cut) := grow (one d)
def threeLayers (d : Cut) := grow (two d)
def four (d : Cut) := grow (threeLayers d)

theorem enter {d : Cut} {o : Stream} (s : Layer o (flat d)) :
    Tracks (one d) o o := by
  have st : Tracks (start d) (flat d) (flat d) :=
    ⟨fun _ => 0, fun t => List.mem_cons_self⟩
  exact grow_ok st s true

def away (es : List Edge) : Bool := es.all fun e => decide (e.cut ≠ outside)

def check (d : Cut) : Bool :=
  decide (d ≠ outside) && away (one d) && away (two d) && away (threeLayers d) &&
    (four d).all fun e => decide (e.first = d)

theorem blocked {es : List Edge} {m : Stream} (pass : away es = true) :
    ¬ Tracks es (flat outside) m := by
  rintro ⟨_,h⟩
  exact of_decide_eq_true (List.all_eq_true.mp pass _ (h 0)) rfl

theorem fixed {d : Cut} {v m : Stream} (pass : check d = true)
    (full : Tracks (four d) v m) : m = flat d := by
  have last := (Bool.and_eq_true_iff.mp pass).2
  obtain ⟨_,h⟩ := full
  funext t
  exact of_decide_eq_true (List.all_eq_true.mp last _ (h t))

theorem exclude {d : Cut} (pass : check d = true) (k : Nat) :
    ¬ Path k (flat outside) (flat d) := by
  have info := pass
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at info
  obtain ⟨⟨⟨⟨ne,p₁⟩,p₂⟩,p₃⟩,_⟩ := info
  induction k with
  | zero =>
    intro eq
    exact ne (congrFun (Eq.symm (show flat outside = flat d from eq)) 0)
  | succ k ih =>
    rintro ⟨u,h,e⟩
    have a := enter e
    suffices u = flat d from ih (this ▸ h)
    clear ih
    cases k with
    | zero =>
      rw [Path] at h
      exact (blocked p₁ (h.symm ▸ a)).elim
    | succ k =>
      obtain ⟨w,h,e⟩ := h
      have b : Tracks (two d) w u := grow_ok a e
      cases k with
      | zero =>
        rw [Path] at h
        exact (blocked p₂ (h.symm ▸ b)).elim
      | succ k =>
        obtain ⟨v,h,e⟩ := h
        have c : Tracks (threeLayers d) v u := grow_ok b e
        cases k with
        | zero =>
          rw [Path] at h
          exact (blocked p₃ (h.symm ▸ c)).elim
        | succ k =>
          obtain ⟨z,_,e⟩ := h
          exact fixed (v:=z) pass (grow_ok c e)

#print axioms FourPhase.trim_ok
#print axioms FourPhase.grow_ok
#print axioms FourPhase.fixed
#print axioms FourPhase.exclude
end FourPhase
