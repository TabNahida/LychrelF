import CapEdge
import FifthDigits

/-!
Pass from a covering assertion about K tight gaps to an unconditional
time bound for any walk satisfying that assertion. Coverage is a separate
finite-language computation in scripts/mersenne_caps.py.
-/
namespace MersenneRate.Cap
open FourPair
set_option maxHeartbeats 2000000
variable {b t r P C B x y u v z S T a f h d i j k l m n : Nat}
variable {p q : Port} {X Y : Frame}

variable {K g : Nat}

/-- The only computational hypothesis used below. No condition is
imposed on the endpoint after the Kth gap. -/
def Coverage (b r K : Nat) : Prop :=
  ∀ f : Nat → Frame, (f 0).s≤(f 0).q+1 → (f 0).q<b+(f 0).s →
    (∀ i, i<K → Tight b r (f i) (f (i+1))) → Forbidden b (f 0)

/-- The gap entering f 0 can have any length. -/
theorem short (band : Band b r) (cover : Coverage b r K) (pos : 0<K)
    (f : Nat → Frame) (prev : Stretch b X (f 0) t)
    (tight : ∀ i, i<n → Tight b r (f i) (f (i+1))) : n<K := by
  apply Nat.lt_of_not_ge
  intro ge
  have small := (tight 0 (by omega)).small band
  have e := after_growth prev band.size.2 small
  exact e.2 (cover f e.1 prev.1.ends.2.2 (fun i hi => tight i (by omega)))

/-- Count the entering gap as part of the suffix, even after a loss. -/
def Tail (b r : Nat) (Y : Frame) (k : Nat) : Prop :=
  k=0 ∨ ∃ (f : Nat → Frame) (X : Frame) (t n : Nat),
    k=n+1 ∧ f n=Y ∧ Stretch b X (f 0) t ∧
    ∀ i, i<n → Tight b r (f i) (f (i+1))

theorem enter (w : Stretch b X Y t) : Tail b r Y 1 :=
  .inr ⟨fun _ => Y,X,t,0,rfl,rfl,w,by intro i h;omega⟩

theorem keep (w : Tail b r X k) (e : Tight b r X Y) : Tail b r Y (k+1) := by
  rcases w with rfl|⟨f,T,a,n,rfl,rfl,prev,best⟩
  · obtain ⟨t,w,_⟩ := e
    exact enter w
  have far : ¬n+1≤n := by omega
  refine .inr ⟨fun i => if i≤n then f i else Y,T,a,n+1,rfl,by simp [far],by simpa,?_⟩
  intro i hi
  by_cases last : i=n
  · simpa [last,far] using e
  simpa [show i≤n by omega,show i+1≤n by omega] using best i (by omega)

theorem cap (band : Band b r) (cover : Coverage b r K) (pos : 0<K)
    (w : Tail b r X k) : k≤K := by
  rcases w with rfl|⟨f,_,_,_,rfl,_,prev,best⟩
  · omega
  · have := short band cover pos f prev best
    omega

theorem save (band : Band b r) (cover : Coverage b r K) (pos : 0<K)
    (w : Chain b X t g) : ∃ k, Tail b r X k ∧
    K*t+g≤K*((r+3)*g+credit X.toRim)+k := by
  induction w with
  | nil => exact ⟨0,.inl rfl,by simp⟩
  | @add X Y t m g _ edge ih =>
    obtain ⟨k,s,ts⟩ := ih
    have ceiling := cap band cover pos s
    have delay := cost edge.1 band
    by_cases best : m+1+credit X.toRim=r+3+credit Y.toRim
    · refine ⟨k+1,keep s ⟨m,edge,best⟩,?_⟩
      have eq := congrArg (fun t => K*t) best
      rw [Nat.mul_succ (r+3)]
      simp only [Nat.mul_add,Nat.mul_one] at eq ts ⊢
      omega
    · refine ⟨1,enter edge,?_⟩
      have loss := Nat.mul_le_mul_left K (show
        m+1+credit X.toRim+1≤r+3+credit Y.toRim by omega)
      rw [Nat.mul_succ (r+3)]
      simp only [Nat.mul_add,Nat.mul_one] at loss ts ⊢
      omega

theorem budget (band : Band b r) (cover : Coverage b r K) (pos : 0<K)
    (w : Walk b X n g) : K*n+g≤K*((r+3)*g+(r+3)+1) := by
  obtain ⟨x,t,m,a,s,eq⟩ := w
  obtain ⟨k,tail,ts⟩ := save band cover pos a
  have c := cap band cover pos tail
  have strip : Strip b x.toRim X.toRim m := by cases s;assumption
  have last := Nat.mul_le_mul_left K (limit strip band)
  rw [show n=t+m by omega]
  simp only [Nat.mul_add,Nat.mul_one] at last ts ⊢
  omega

open Coded EndpointGrowth DyadicGap
theorem digits_bound (hb : 1<b) (band : Band b r) (cover : Coverage b r K)
    (pos : 0<K) (n t : Nat) (len : 10≤(digits hb n).length) :
    let g := (digits hb (iterate hb n t)).length-(digits hb n).length
    K*t+g≤K*((r+3)*g+(r+3)+1) := by
  obtain ⟨same,positive⟩ := standard_form hb n
  have hn : 0<n := by
    by_cases h : n=0
    · simp [h,digits] at len
    · omega
  obtain ⟨p,hp⟩ := plateOf (by simpa using len) (positive hn)
  have hv : value p.panel.word=n := by rw [hp,value,List.reverse_reverse,same]
  obtain ⟨v,u,w,eq,length⟩ := p.follow hb (.empty p.valid p.last) t
  have bound := budget band cover pos w
  rw [hv] at eq
  rw [hp,List.length_reverse] at length
  rw [eq,(correct hb v.panel.word v.panel.lead).2,List.length_reverse,length,
    Nat.add_sub_cancel_left]
  simpa using bound

#print axioms digits_bound
end MersenneRate.Cap
