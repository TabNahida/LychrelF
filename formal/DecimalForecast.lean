import DecimalGap

/-!
A forecast is a sequence of trial high carries, checked with the same
two one-step locks as for a real input. We exhibit a run with neither lock
active that first matches at seven. It persists at every larger depth.
-/
namespace DecimalGap
open DecimalDelay
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- Trial high carry, low carry, growth bit, then the extra high digit
on a growing addition. -/
structure Port where
  bit : Nat
  low : Nat
  grow : Nat
  extra : Nat
  deriving DecidableEq

def Port.open (u : Port) : Prop :=
  u.bit < 2 ∧ u.low < 2 ∧ u.grow < 2 ∧ u.extra < 10 ∧
    code u.grow u.bit u.low u.extra ≠ 6 ∧ code u.grow u.bit u.low u.extra ≠ 41

instance (u : Port) : Decidable u.open := by unfold Port.open; infer_instance

def recorded (q : List Nat) (u : Port) (l h : List Nat) : Prop :=
  let r := add q 0 u.bit
  u.open ∧ r.top = u.grow ∧ r.bottom = u.low ∧ r.units = l ∧
    r.full = h ++ spill u.grow u.extra ∧ l.length = q.length ∧ h.length = q.length

def trace : List Nat → List Port → Prop
  | _, [] => False
  | q, u::us => ∃ l h, recorded q u l h ∧
    if us = [] then l = h else l ≠ h ∧ trace (List.zipWith (·+·) l h) us

def forecast : List Nat → List Nat → Prop
  | _, [] => False
  | q, b::bs => b < 2 ∧ locked q b = false ∧ oneLocked q b = false ∧
    if bs = [] then different q b = false
    else different q b = true ∧ forecast (out q b) bs

theorem no_lock {q l h : List Nat} {u : Port} (e : recorded q u l h) :
    locked q u.bit = false ∧ oneLocked q u.bit = false := by
  obtain ⟨⟨_,_,_,_,a,b⟩,g,c,_,f,_⟩ := e
  simp only [locked,oneLocked,g,c,f]
  by_cases v : u.grow = 1
  · simp only [spill,v,↓reduceIte,List.getLast?_concat,code] at *
    constructor
    · apply Bool.eq_false_iff.mpr
      intro yes
      simp only [Bool.and_eq_true,beq_iff_eq,Option.some.injEq] at yes
      omega
    · apply Bool.eq_false_iff.mpr
      intro yes
      simp only [Bool.and_eq_true,beq_iff_eq,Option.some.injEq] at yes
      omega
  · simp [v]

theorem predict {q : List Nat} {us : List Port} (t : trace q us) :
    forecast q (us.map Port.bit) := by
  induction us generalizing q with
  | nil => contradiction
  | cons u us ih =>
    rw [trace] at t
    obtain ⟨l,h,e,s⟩ := t
    have a := no_lock e
    rw [List.map_cons,forecast]
    refine ⟨e.1.1,a.1,a.2,?_⟩
    obtain ⟨_,_,_,el,eh,_,len⟩ := e
    have d : (add q 0 u.bit).full.take q.length = h := by
      rw [eh,←len,List.take_left]
    simp only [List.map_eq_nil_iff,different,out,d,el]
    split at s
    · next eq => simp [eq,s]
    · next ne => simp only [ne,↓reduceIte,bne_iff_ne]; exact ⟨s.1,ih s.2⟩

def test : Frame → List Port → Bool
  | _, [] => false
  | f, u::us =>
    let z := compute f u.bit
    decide (works f u.bit z ∧ u.open ∧ z.grow = u.grow ∧ z.bottom = u.low ∧
      (u.grow = 1 → z.extra = u.extra)) &&
    if us = [] then decide (z.units = z.heads)
    else decide (z.units ≠ z.heads) && test z.dest us

theorem test_ok {m : Nat} {f : Frame} {us : List Port} (more : 0 < m)
    (ok : test f us = true) : trace (write f m) us := by
  induction us generalizing f with
  | nil => contradiction
  | cons u us ih =>
    let z := compute f u.bit
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨a,b,g,c,r⟩,s⟩ := ok
    obtain ⟨bg,bc,bl,bh⟩ := arithmetic a m
    rw [trace]
    refine ⟨write z.units m,write z.heads m,⟨b,bg.trans g,bc.trans c,bl,?_,?_,?_⟩,?_⟩
    · rw [bh,g]
      unfold spill
      split <;> first | rfl | rw [r (by assumption)]
    · exact (write_len a.2.1 m).trans (write_len a.1 m).symm
    · exact (write_len a.2.2.1 m).trans (write_len a.1 m).symm
    split at s
    · next eq =>
      rw [ite_eq_left eq]
      exact congrArg (fun r => write r m) (of_decide_eq_true s)
    · next ne =>
      rw [ite_eq_right ne,write_zip a.2.1 a.2.2.1]
      rw [Bool.and_eq_true,decide_eq_true_eq] at s
      exact ⟨mt (inject a.2.1 a.2.2.1 more) s.1,ih s.2⟩

def left (a : Nat) (u : Port) := (a+u.low)%10

def right (a : Nat) (u v : Port) :=
  if u.grow = 1 then u.extra else (a+v.bit)%10

def step (a : Nat) (u v : Port) : Prop :=
  v.open ∧ v.grow = u.grow ∧ (a+v.bit)/10 = u.bit ∧ (a+u.low)/10 = v.low ∧
  (u.grow = 1 → v.extra = (a+v.bit)%10)

instance (a : Nat) (u v : Port) : Decidable (step a u v) := by unfold step; infer_instance

theorem add_one {q l h : List Nat} {a : Nat} {u v : Port} (e : recorded q u l h)
    (r : step a u v) :
    recorded (q++[a]) v (l++[left a u]) (h++[right a u v]) := by
  obtain ⟨_,g,c,x,y,hl,hh⟩ := e
  obtain ⟨b,s,i,j,w⟩ := r
  have pass : (add q 0 0).bottom = u.low := by rw [←add_zero q 0 u.bit,c]
  have eq : add (q++[a]) 0 v.bit =
      ⟨u.grow,v.low,l++[left a u],(add q 0 u.bit).heads++[(a+v.bit)%10]⟩ := by
    simp only [add_append,pass,add,i,j,g,x,left]
  unfold recorded
  rw [eq,s]
  refine ⟨b,rfl,rfl,rfl,?_,by simp [hl],by simp [hh]⟩
  unfold Columns.full at y
  rw [g] at y
  have side : spill u.grow u.extra ++ [(a+v.bit)%10] =
      [right a u v] ++ spill u.grow v.extra := by
    by_cases k : u.grow = 1
    · simp [right,spill,k,w k]
    simp [right,spill,k]
  have glue := congrArg (· ++ [(a+v.bit)%10]) y
  rw [List.append_assoc,side,←List.append_assoc] at glue
  by_cases k : u.grow = 1 <;> simp only [Columns.full,k,↓reduceIte,List.cons_append] at glue ⊢ <;>
    exact glue

def across : Nat → List Port → List Port → Bool
  | a, u::us, v::vs =>
    decide (step a u v) &&
    if us = [] then decide (vs = [] ∧ left a u = right a u v)
    else decide (vs ≠ []) && across (left a u + right a u v) us vs
  | _,_,_ => false

theorem extend_trace {q : List Nat} {a : Nat} {us vs : List Port} (t : trace q us)
    (p : across a us vs = true) : trace (q++[a]) vs := by
  induction us generalizing q a vs with
  | nil => contradiction
  | cons u us ih =>
    obtain _|⟨v,vs⟩ := vs
    · contradiction
    rw [trace] at t
    obtain ⟨l,h,e,s⟩ := t
    rw [across,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [trace]
    refine ⟨_,_,add_one e p.1,?_⟩
    have ok := p.2
    split at s
    · next eq =>
      rw [ite_eq_left eq,decide_eq_true_eq] at ok
      rw [ite_eq_left ok.1,s,ok.2]
    · next ne =>
      rw [ite_eq_right ne,Bool.and_eq_true,decide_eq_true_eq] at ok
      have len : l.length = h.length := e.2.2.2.2.2.1.trans e.2.2.2.2.2.2.symm
      rw [ite_eq_right ok.1,List.zipWith_append len]
      exact ⟨fun f => s.1 (List.append_inj_left f len),ih s.2 ok.2⟩

def evenPort : List Port :=
  [⟨1,0,0,0⟩,⟨1,0,0,0⟩,⟨1,0,0,0⟩,⟨0,1,1,4⟩,⟨1,0,0,0⟩,⟨1,1,1,0⟩,⟨0,0,0,0⟩]
def oddPort : List Port :=
  [⟨0,1,0,0⟩,⟨0,1,0,0⟩,⟨0,1,0,0⟩,⟨1,0,1,5⟩,⟨1,0,0,0⟩,⟨1,1,1,0⟩,⟨0,0,0,0⟩]

theorem cycle : test seed evenPort = true ∧ across 18 evenPort oddPort = true ∧
    across 0 oddPort evenPort = true := by decide +kernel

def look (w : List Nat) : Nat → List Nat
  | 0 => w
  | n+1 => look w n ++ [if n%2 = 0 then 18 else 0]

theorem look_length (w : List Nat) (n : Nat) : (look w n).length = w.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [look,ih,Nat.add_assoc]

theorem look_prefix (w : List Nat) (n : Nat) : (look w n).take w.length = w := by
  induction n with
  | zero => simp [look]
  | succ n ih =>
    rw [look,List.take_append_of_le_length (by rw [look_length]; omega),ih]

theorem extend_all {m : Nat} (more : 0 < m) (n : Nat) :
    trace (look (write seed m) n) (if n%2 = 0 then evenPort else oddPort) := by
  induction n with
  | zero => exact test_ok more cycle.1
  | succ n ih =>
    by_cases e : n%2 = 0
    · rw [ite_eq_left e] at ih
      rw [look,ite_eq_left e,ite_eq_right (by omega : ¬ n.succ%2 = 0)]
      exact extend_trace ih cycle.2.1
    · rw [ite_eq_right e] at ih
      rw [look,ite_eq_right e,ite_eq_left (by omega : n.succ%2 = 0)]
      exact extend_trace ih cycle.2.2

def ports (n : Nat) := if n%2 = 0 then evenPort else oddPort

/-- Reverse a word of exactly d digits, retaining leading zeros. -/
def backwards : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | d+1, x, a => backwards d (x/10) (10*a+x%10)

def center (pal : Bool) : List Port → Nat → Nat → Bool
  | [], d, x => decide (x < 10^d) && (!pal || x == backwards d x 0)
  | u::us, d, x =>
      let y := x + backwards d x 0 + u.low
      let next := y % 10^d + (if u.grow = 1 then u.extra * 10^d else 0)
      decide (x < 10^d) && y / 10^d == u.bit && center pal us (d+u.grow) next

/-- Even the first five and the last six steps separately have
seven-digit middles. They cannot be joined. -/
theorem windows {m : Nat} (more : 0 < m) (n : Nat) :
    trace (look (write seed m) n) (ports n) ∧
    center false ((ports n).take 5) 7 (if n%2 = 0 then 9091909 else 910090) = true ∧
    center true ((ports n).drop 1) 7 (if n%2 = 0 then 9094307 else 2957090) = true := by
  refine ⟨extend_all more n,?_⟩
  unfold ports
  split <;> decide +kernel

theorem forecast_seven {m : Nat} (more : 0 < m) (n : Nat) :
    forecast (look (write seed m) n)
      (if n%2 = 0 then [1,1,1,0,1,1,0] else [0,0,0,1,1,1,0]) := by
  have t := extend_all more n
  split at t <;> first | rw [ite_eq_left (by assumption)]; exact predict t
                         | rw [ite_eq_right (by assumption)]; exact predict t

#print axioms DecimalGap.forecast_seven
#print axioms DecimalGap.windows
end DecimalGap
