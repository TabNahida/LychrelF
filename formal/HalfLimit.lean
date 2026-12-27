import HalfOrder
import HalfPlans
import HalfResult

/-! A bound for the minimum-growth phase, based on a strict order on
    changing opposite sums instead of counting all possible middles. -/
namespace Half.Time
open Coded Shift Middle Slow
set_option maxHeartbeats 3000000
variable {f : Nat → Bits} {N n : Nat}

theorem align (p : ∀ i, i≤2*N+1 → Step (f i) (f (i+1))) :
    ∃ X : Nat → Bits,
    (∀ i, i≤N → (X i).length=(f 0).length+2) ∧
    (∀ i, i≤N → pads (X i) i=pad (f (2*i))) ∧
    (∀ i, i<N → Window root root (X i) (pad (X (i+1)))) := by
  obtain ⟨u,d,e,_,_,_,l⟩ := bounded p
  let X i := pads (u (2*i)) (d (2*i)+1-i)
  have len (i : Nat) (h : i≤2*N) : (f i).length=(f 0).length+i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [(p i (by omega)).size,ih (by omega),Nat.add_assoc]
  have eq (i : Nat) (h : i≤N) : pads (X i) i=pad (f (2*i)) := by
    have a := len (2*i) (by omega)
    have b := l (2*i) (by omega)
    rw [e (2*i),padsLen] at a
    unfold X
    rw [padsAdd,e (2*i),show d (2*i)+1-i+i=d (2*i)+1 by omega]
    rfl
  refine ⟨X,fun i h => ?_,eq,fun i h => ?_⟩
  · have a := congrArg List.length (eq i h)
    rw [padsLen,pad,frameLen,len (2*i) (by omega)] at a
    omega
  · have a := (p (2*i) (by omega)).up
    rw [←eq i (by omega)] at a
    obtain ⟨z,g,t⟩ := a.strip
    have b := (p (2*i+1) (by omega)).up
    rw [t,show 2*i+1+1=2*(i+1) by omega,←eq (i+1) h] at b
    obtain ⟨w,q,s⟩ := b.strip
    rw [show pads (X (i+1)) (i+1)=pads (pad (X (i+1))) i by
      change _=pads (pads _ 1) i
      rw [padsAdd (X (i+1)) 1 i,Nat.add_comm 1 i]] at s
    rw [←padsInj s] at q
    exact ⟨z,g,q⟩

theorem reach (h : N=size plans ((f 0).length/2) 0)
    (p : ∀ i, i≤2*N+1 → Step (f i) (f (i+1))) :
    ∃ j, j≤N ∧ Four (num 0 (f (2*j))) := by
  obtain ⟨X,l,e,run⟩ := align p
  let n := (f 0).length/2
  let a i := label Data.board plans n (X i)
  have key (i : Nat) (w : i<N) :
      a i < N ∧ a (i+1) < N ∧
      (a i < a (i+1) ∨ mirrorSum (X i)=mirrorSum (X (i+1))) := by
    have q := monotone (n:=n) Data.start safe
      ((l i (by omega)).trans (l (i+1) w).symm)
      (by rw [l i (by omega)];unfold n;omega) (run i w)
    rw [h]
    exact q
  have existsEqual : ∃ i, i<N ∧ mirrorSum (X i)=mirrorSum (X (i+1)) := by
    apply Classical.byContradiction;intro bad
    have lower (i : Nat) (w : i≤N) : i≤a i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have g := ih (by omega)
        have t := (key i w).2.2.resolve_right (fun y => bad ⟨i,w,y⟩)
        omega
    have pos : 0<N := h.symm ▸ positive _ _ _
    have q := (key (N-1) (by omega)).2.1
    rw [show N-1+1=N by omega] at q
    exact Nat.not_lt.mpr (lower N (Nat.le_refl _)) q
  obtain ⟨i,j,g⟩ := existsEqual
  obtain ⟨z,t,v⟩ := run i j
  have y : f (2*(i+1))=pads (X (i+1)) i := padsInj (i:=1) (e (i+1) j).symm
  have w := p (2*(i+1)) (by omega)
  rw [y] at w
  obtain ⟨s,r,_⟩ := w.strip
  have a : z=s := Step.sum t r ((l i (by omega)).trans (l _ j).symm) g
  have m : Step s (pad (X (i+1))) := a ▸ (show Step z (pad (X (i+1))) from v)
  refine ⟨i+1,j,four.mpr ?_⟩
  rw [y]
  have b := m.lift i
  rw [show pads (pad (X (i+1))) i=pad (pads (X (i+1)) i) by
    change pads (pads _ 1) i=pads _ (i+1)
    rw [padsAdd,Nat.add_comm]] at b
  exact two (r.lift i) b

def budget (D : Nat) := size plans ((D-4)/2) 0

theorem criterion : Regime base 1 n ↔
    4≤width base n ∧ ∃ i, i≤budget (width base n) ∧
      (∀ j, j<2*i → Held base (sample 2 1 n j) 1) ∧ Four (sample 2 1 n (2*i)) := by
  constructor
  · intro h
    obtain ⟨f,q,p⟩ := track h
    have start : n=num 0 (f 0) := q 0
    have lim : budget (width base n)=size plans ((f 0).length/2) 0 := by
      unfold budget
      rw [start,widthNum _ (by decide),Nat.add_sub_cancel]
    obtain ⟨i,d,t⟩ := reach lim (fun i _ => p i)
    exact ⟨h.1,i,d,fun j _ => h.2 j,by rw [q];exact t⟩
  rintro ⟨w,i,_,a,f⟩
  refine ⟨w,fun j => ?_⟩
  by_cases d : j<2*i
  · exact a j d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  unfold sample
  rw [Nat.add_mul,sum]
  exact ((four.mp f).regime (by decide)).2 k

theorem horizon (w : 4≤width base n) :
    Regime base 1 n ↔
      ∀ j, j≤2*budget (width base n)+4 → Held base (sample 2 1 n j) 1 := by
  refine ⟨fun h i _ => h.2 i,?_⟩
  intro h
  let N := budget (width base n)
  change ∀ j, j≤2*N+4 → _ at h
  have sz (i : Nat) : 4≤width base (sample 2 1 n i) :=
    Nat.le_trans w (mono base n (Nat.zero_le _))
  have outer (i : Nat) (d : i≤2*N+2) : At base (sample 2 1 n i) 0 := by
    have a := h (i+1) (by omega)
    have b := h (i+2) (by omega)
    rw [later] at a
    rw [later,later 2 1 n i] at b
    exact three (h i (by omega)) (by decide) (by have := sz i;omega) a b
  have existsWord (i : Nat) : ∃ x, i≤2*N+2 → sample 2 1 n i=num 0 x := by
    by_cases v : i≤2*N+2
    · obtain ⟨x,l⟩ := fromAt (outer i v) (sz i)
      exact ⟨x,fun _ => l⟩
    · exact ⟨[],fun z => False.elim (v z)⟩
  let f (i : Nat) := Classical.choose (existsWord i)
  have g (i : Nat) (d : i≤2*N+2) : sample 2 1 n i=num 0 (f i) :=
    Classical.choose_spec (existsWord i) d
  have start : n=num 0 (f 0) := g 0 (Nat.zero_le _)
  have lim : N=size plans ((f 0).length/2) 0 := by
    unfold N budget
    rw [start,widthNum _ (by decide),Nat.add_sub_cancel]
  have p (i : Nat) (d : i≤2*N+1) : Step (f i) (f (i+1)) := by
    have l := outer (i+1) (by omega)
    rw [later] at l
    exact stepRound (sz i) ⟨h i (by omega),l.2.1,l.2.2.2⟩ (g i (by omega)) (g _ (by omega))
  obtain ⟨i,m,e⟩ := reach lim p
  exact criterion.mpr ⟨w,i,m,fun j d => h j (by omega),by rw [g _ (by omega)];exact e⟩

#print axioms horizon
#print axioms criterion
end Half.Time
