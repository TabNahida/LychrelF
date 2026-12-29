import PanelFive

namespace DecimalPanel
open DecimalStrip (Gate Cell ten W cut factor O)
set_option maxHeartbeats 1500000
variable {x y i j k n a b c f h l t u v : Nat}

open Middle (pair high low next upper lower)

set_option maxRecDepth 131072

deriving instance DecidableEq for Record

def record (x j : Nat) : Record := ⟨factor x,cut x j,cut x (j+1)⟩
def onOrbit (x j i : Nat) := record (O x i) j
def reading (x j i : Nat) := pair ten (O x i) j

theorem real_fit (p : j<W x) :
    Fits (record x j) (pair ten x j) (pair ten (next 10 x) j) := by
  refine ⟨DecimalStrip.factor_cases x,DecimalStrip.valid x _,DecimalStrip.valid x _,
    _,_,DecimalStrip.at_cell p,?_⟩
  unfold pair
  omega

theorem real_window (p : 0<x) (r : j<W x) (i n : Nat) :
    Window (onOrbit x j) i n (fun k => reading x j (i+k)) := by
  intro k _
  exact real_fit (Nat.lt_of_lt_of_le r (DecimalStrip.room p (i+k)))

def conflict : Nat → Record
  | 0 => record 10009 2
  | i+1 => onOrbit 101010 2 i

def blank : Record := ⟨1,⟨1,0⟩,⟨1,0⟩⟩

theorem shared (i : Nat) (r : i<4) :
    onOrbit 10009 2 (i+1)=blank ∧ onOrbit 101010 2 i=blank := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> constructor <;> decide +kernel

theorem true_front (i : Nat) (r : i<5) : conflict i=onOrbit 10009 2 i := by
  cases i with
  | zero => rfl
  | succ i => exact (shared i (by omega)).2.trans (shared i (by omega)).1.symm

theorem as_real (i : Nat) :
    ∃ x n, 0<x ∧ 2<W x ∧ ∀ k, k<5 → conflict (i+k)=onOrbit x 2 (n+k) := by
  cases i with
  | zero =>
    exact ⟨10009,0,by decide,by decide +kernel,fun k h => true_front _ (by omega)⟩
  | succ i =>
    refine ⟨101010,i,by decide,by decide +kernel,?_⟩
    intro k _
    rw [Nat.succ_add,conflict]

theorem short_windows (i : Nat) : ∃ q, Window conflict i 5 q := by
  obtain ⟨x,n,p,u,v⟩ := as_real i
  refine ⟨fun j => reading x 2 (n+j),?_⟩
  exact (show Window conflict i 5 (fun j => reading x 2 (n+j)) from by
    intro j h
    rw [v j h]
    exact real_window p u n 5 j h)

theorem real_clash : Window conflict 0 5 (reading 10009 2) ∧
    Window conflict 1 5 (reading 101010 2) ∧
    reading 10009 2 1=0 ∧ reading 101010 2 0=1 := by
  refine ⟨?_,?_,by decide +kernel,by decide +kernel⟩
  · intro j h
    rw [Nat.zero_add,true_front j h]
    have e := real_window (x:=10009) (j:=2) (by decide) (by decide +kernel) 0 5 j h
    simpa only [Nat.zero_add] using e
  intro j h
  rw [Nat.add_comm 1,conflict]
  have e := real_window (x:=101010) (j:=2) (by decide) (by decide +kernel) 0 5 j h
  simpa only [Nat.zero_add] using e

theorem six_sharp : (∀ i, ∃ q, Window conflict i 5 q) ∧ ¬∃ q, Window conflict 0 6 q := by
  refine ⟨short_windows,?_⟩
  rintro ⟨q,z⟩
  obtain ⟨s,t,m,n⟩ := real_clash
  have h : q 0=0 := by
    have r := five z.front s
    have e : reading 10009 2 0=0 := by decide +kernel
    omega
  have u : q 1=reading 101010 2 0 := five z.tail t
  obtain ⟨_,_,_,a,b,⟨_,_,_,c,d⟩,p⟩ := z 0 (by decide)
  have first : conflict (0+0)=⟨10,⟨1,0⟩,⟨1,0⟩⟩ := by decide +kernel
  rw [first] at c d
  change q 0+10*1=10*a+1+9 at c
  change q 0+0=b+10*0 at d
  change q 1=a+b at p
  rw [n] at u
  omega

end DecimalPanel
