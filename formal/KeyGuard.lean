import KeyFamily
import DecimalTypical

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

variable {f : Nat → Nat}

/-- Labels near either end are 1,8,8,1. The rest alternate, with
the innermost pair equal to 4 and a possible single middle equal to 5. -/
def label (w i : Nat) :=
  let h := min i (w-1-i)
  if h=0 ∨ h=3 then 1 else if h<3 then 8 else 4+(h+w/2+1)%2

theorem label_ok (w : Nat) : Label w (label w) := by
  constructor
  · simp [label]
  · intro i v
    unfold label
    dsimp only
    repeat' first | omega | split at *
  · intro i v
    unfold label
    rw [show w-1-(w-1-i)=i by omega,Nat.min_comm]

def span (w : Nat) := if w%2=0 then w/2-5 else w-9

theorem flank (v : 14≤w) :
    label w 1+label w 2=16 ∧ label w 3+label w 4<9 ∧
    label w (4+span w)+label w (4+span w+1)<9 := by
  have a : label w 1=8 := by simp [label,show min 1 (w-1-1)=1 by omega]
  have b : label w 2=8 := by simp [label,show min 2 (w-1-2)=2 by omega]
  have c : label w 3=1 := by simp [label,show min 3 (w-1-3)=3 by omega]
  have h : label w 4≤5 := by
    rw [label,show min 4 (w-1-4)=4 by omega]
    simp
    omega
  refine ⟨by omega,by omega,?_⟩
  by_cases e : w%2=0
  · have r : 4+span w=w/2-1 := by unfold span; split <;> omega
    rw [r]
    unfold label
    rw [show min (w/2-1) (w-1-(w/2-1))=w/2-1 by omega,
        show min (w/2-1+1) (w-1-(w/2-1+1))=w/2-1 by omega]
    dsimp only
    repeat' first | omega | split at *
  · have p : 4+span w=w-1-4 := by unfold span; split <;> omega
    have q : 4+span w+1=w-1-3 := by unfold span; split <;> omega
    rw [q,p,(label_ok w).reflect 4 (by omega),(label_ok w).reflect 3 (by omega)]
    omega

theorem inside (v : 14≤w) (p : 4≤i) (q : i+1≤4+span w) :
    label w i+label w (i+1)=9 := by
  unfold span at q
  unfold label
  dsimp only
  repeat' first | omega | split at *

theorem zone (v : 14≤w) (h : Match w (label w) x) :
    Marker.Run ten (T x) 4 (span w) ∧ Marker.Big ten (T x) := by
  have g := image_width h (by omega)
  have s : 4+span w+4≤w+1 := by unfold span; split <;> omega
  have f := flank v
  refine ⟨⟨by change _ < W (T x); omega,?_,?_,?_⟩,⟨2,by change _ < W (T x); omega,?_⟩⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (adjacent (label_ok w) h (by omega : 3+1<w))) f.2.1
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (adjacent (label_ok w) h (by omega : 4+span w+1<w))) f.2.2
  · rintro (_|i) a b
    · omega
    exact (adjacent (label_ok w) h (by omega : i+1<w)).trans (inside v (by omega) b)
  · have a := adjacent (label_ok w) h (by omega : 1+1<w)
    change 10≤Q (T x) (1+1)
    rw [a,show (1:Nat)+1=2 by rfl,f.1]; decide

theorem mirrored (h : x=Ordinary.rev 10 x) (i : Nat) : L x i=H x i :=
  congrArg (fun w => Middle.atPos w i) ((Ordinary.palindrome ten x).mp h)

theorem protected_steps (v : 14≤w) (h : Match w (label w) x)
    (s : Nat) (bound : 45*s+332≤61*span w) (i : Nat) (lo : 1≤i) (hi : i≤s+3) :
    Ordinary.orbit 10 x i≠Ordinary.rev 10 (Ordinary.orbit 10 x i) := by
  obtain ⟨r,b⟩ := zone v h
  have link (j : Nat) : Ordinary.orbit 10 x (j+1)=Ordinary.orbit 10 (T x) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change T (Ordinary.orbit 10 x (j+1))=T (Ordinary.orbit 10 (T x) j)
      rw [ih]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [link]
  match j with
  | 0 =>
    intro hit
    have eq : L (T x) 0=H (T x) 0 := mirrored hit 0
    have := boundary h (by omega)
    omega
  | 1 => exact Marker.Run.first ten (by decide) r b (by omega)
  | j+2 =>
    have fit : 4+span w+4≤W (T x) := by
      rw [image_width h (by omega)]
      unfold span; split <;> omega
    exact DecimalTypical.guarded r (by decide) fit j (by omega)

#print axioms protected_steps

end DecimalKeys
