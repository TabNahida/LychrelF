import SignalTurns

namespace DecimalSignal
set_option maxHeartbeats 5000000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}
variable {s₀ s₁ : Int} {u₀ u₁ : Nat → Nat}

def positions : List Nat := [4,11,16,18,20,22,34,41,47,50,51]

/-- Residue at entry, required difference (2 means any), unequal so far. -/
abbrev State := Int × Int × Bool

def wanted (d x : Int) := if d=10 then -x else 2
def mark (c : Bool) (x : Int) := c || decide (x≠0)

def steps (i : Nat) (d : Int) (s : State) : List State :=
  [-1,0,1].flatMap fun x =>
    if (s.2.1=2 ∨ s.2.1=x) ∧ (i∈positions → x=0) then
      [0,1,2,3,4,5,6,7].filterMap fun b =>
        if (d*b-(d+1)*s.1-d*(11*x))%8=0 then
          some (b,wanted d x,mark s.2.2 x) else none
    else []

def track8 (i : Nat) (d : Int) (s : List State) :=
  (s.flatMap (steps i d)).eraseDups

def final_ok (s : List State) :=
  s.all fun v => decide (v.1%2=0 → v.2.2=false)

def verify : List Int → Nat → List State → Bool
  | [],_,s => final_ok s
  | d::w,i,s => verify w (i+1) (track8 i d s)

def start8 : List State :=
  [(0,2,false),(2,2,false),(4,2,false),(6,2,false)]

theorem verified : verify block 0 start8=true := by decide +kernel

variable {S : List State} {c₀ : Bool}

theorem reached (g : d=1 ∨ d=10) (l : -1≤k ∧ k≤1) (m : s=2 ∨ s=k)
    (t : i∈positions → k=0) (p : 8∣d*b-(d+1)*a-d*(11*k))
    (e : (a%8,s,c₀) ∈ S) :
    (b%8,wanted d k,mark c₀ k) ∈ track8 i d S := by
  apply List.mem_eraseDups.mpr
  refine List.mem_flatMap.mpr ⟨_,e,?_⟩
  have h : k ∈ ([-1,0,1] : List Int) := by simp;omega
  unfold steps
  refine List.mem_flatMap.mpr ⟨k,h,?_⟩
  simp only [m,true_and]
  rw [ite_eq_left t]
  have y : b%8 ∈ ([0,1,2,3,4,5,6,7] : List Int) := by simp;omega
  refine List.mem_filterMap.mpr ⟨_,y,?_⟩
  have u : (d*(b%8)-(d+1)*(a%8)-d*(11*k))%8=0 := by
    rcases g with rfl|rfl <;> omega
  simp [u]

def TraceRules (w : List Int) (i : Nat) (x : Nat → Int) :=
  ∀ j, j<w.length → (-1≤x j ∧ x j≤1) ∧
    (w[j]?=some 10 → x (j+1) = -x j) ∧ (i+j∈positions → x j=0)

theorem certify (p : Alphabet w) (h : verify w i S=true) (r : TraceRules w i x)
    (f : Flow 8 w (fun j => 11*x j) a b) (e : (a%8,s,c₀) ∈ S)
    (m : s=2 ∨ s=x 0) (z : 2∣b) : c₀=false ∧ Silent w x := by
  induction w generalizing i S x a s c₀ with
  | nil =>
    change a=b at f
    have t : final_ok S=true := h
    unfold final_ok at t
    have y : a%8%2=0 → c₀=false :=
      of_decide_eq_true (List.all_eq_true.mp t _ e)
    exact ⟨y (by omega),by simp [Silent]⟩
  | cons d w ih =>
    rw [verify] at h
    obtain ⟨v,l,t⟩ := f
    obtain ⟨q,u,j⟩ := r 0 (by simp)
    have a' := reached (i:=i) (p _ List.mem_cons_self) q m j l e
    have r' : TraceRules w (i+1) (rest x) := by
      intro k b
      obtain ⟨v,t,s⟩ := r (k+1) (by simpa using b)
      exact ⟨v,t,fun y => s (by rwa [show i+(k+1)=i+1+k by omega])⟩
    have m' : wanted d (x 0)=2 ∨ wanted d (x 0)=rest x 0 := by
      by_cases g : d=10
      · subst d; exact .inr (u rfl).symm
      exact .inl (by simp [wanted,g])
    obtain ⟨b,y⟩ := ih (fun _ e => p _ (List.mem_cons_of_mem _ e)) h r' t a' m'
    simp [mark] at b
    exact ⟨b.1,y.cons b.2⟩

end DecimalSignal
