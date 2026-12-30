import LanguageExact

namespace DecimalLanguage
open Coded
open DecimalStrip (Gate Cell ten W O cut factor)
set_option maxHeartbeats 1600000
variable {d i j k m n x : Nat} {s t : Gate}

variable {target good : Flags} {out : Prop}

inductive Front (n : Nat) (target : Flags) (d : Scale) :
    Nat → Cuts → Flags → Prop
  | outer : Front n target d 0 initial empty
  | column {s t ok j} (a : PairDigits)
      (prev : Front n target d j s ok)
      (head : j=0 → ∀ i, i≤n → 0 < (a.hi i).val)
      (bound : ∀ i, i<n → (t i).good (d i))
      (legal : a.fit n d s t)
      (keep : ∀ i, i<n → target i → a.mark ok i) :
      Front n target d (j+1) t (a.mark ok)

def aligned (x : Nat) : Nat → Flags
  | 0 => empty
  | j+1 => (pairs x j).mark (aligned x j)

theorem front_real (p : describes x n target) (room : 2*j ≤ W x) :
    Front n target (scales x) j (labels x j) (aligned x j) ∧
    Real n target (scales x) (labels x j) (aligned x j) (j=0) (rows x j) := by
  induction j with
  | zero =>
    constructor
    · rw [exterior p.1]
      exact Front.outer
    · simpa [aligned] using actual p
  | succ j ih =>
    obtain ⟨a,r⟩ := ih (by omega)
    have h : j=0 → ∀ i, i≤n → 0<((pairs x j).hi i).val := by
      intro e i _
      rw [e]
      exact Middle.leading ten (DecimalStrip.pos p.1 i)
    have eq : rows x j=(pairs x j).put (rows x (j+1)) := by
      funext i
      have z := DecimalStrip.room p.1 i
      exact unfold_core _ (by change 2*j+2≤W (O x i);omega)
    rw [eq] at r
    have law := legal p.1 n j
    have t := (trim_iff law h).mp r
    refine ⟨.column (pairs x j) a h (fun i _ => DecimalStrip.valid _ _) law
      (fun i u v => ((t.test i u).mp v).1), ?_⟩
    simpa [aligned] using t

def Live (n : Nat) (bits : Flags) (d : Scale) (j : Nat) (s : Cuts) (ok : Flags) :=
  Front n bits d j s ok ∧ Path n bits d s ok (j=0)

theorem live (p : describes x n target) (room : 2*j≤W x) :
    Live n target (scales x) j (labels x j) (aligned x j) := by
  obtain ⟨a,r⟩ := front_real p room
  exact ⟨a,reach p.1 id r⟩

def slice {α : Type} (m : Nat) (z : Nat → α) := fun i => z (m+i)

theorem time (x m i : Nat) : O (O x m) i=O x (m+i) := (Middle.shift 10 x m i).symm

theorem aligned_shift (x m j : Nat) :
    aligned (O x m) j=slice m (aligned x j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    simp only [aligned,PairDigits.mark,ih,pairs,word,slice,time,Nat.add_assoc]

theorem factor_word (p : describes x n target) (sub : m+k≤n) :
    describes (O x m) k (slice m target) := by
  refine ⟨DecimalStrip.pos p.1 _,?_⟩
  intro i hi
  rw [time,← Nat.add_assoc]
  exact p.2 (m+i) (by omega)

/-- A projected state need not finish at the same depth. It does have
a continuation to some centre of the restricted time window. -/
theorem slice_live (p : describes x n target) (sub : m+k≤n) (room : 2*j≤W x) :
    Live k (slice m target) (slice m (scales x)) j
      (slice m (labels x j)) (slice m (aligned x j)) := by
  have q := live (factor_word p sub) (Nat.le_trans room (DecimalStrip.room p.1 m))
  have a : scales (O x m)=slice m (scales x) := by funext i; simp [scales,slice,time]
  have b : labels (O x m) j=slice m (labels x j) := by funext i; simp [labels,slice,time]
  rwa [a,b,aligned_shift] at q

end DecimalLanguage
