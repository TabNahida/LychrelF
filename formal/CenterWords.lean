import CenterMass

/-! Enumerate words in the order in which the carry masks are built.
No word has multiplicity, even if its mask has two entries. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

def around (w : W) (p : D × D) := wrap p.1 w p.2

def levels : Nat → List W
  | 0 => [[]]
  | 1 => words 1
  | k+2 => (levels k).flatMap fun w => pairs.map (around w)

theorem listed (n : Nat) (v : W) : v ∈ levels n ↔ v.length=n := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    match n with
    | 0 => simp [levels]
    | 1 => exact all_words v 1
    | k+2 =>
      rw [levels,List.mem_flatMap]
      constructor
      · rintro ⟨u,h,e⟩
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp e
        have l := (ih k (by omega) u).mp h
        simp [around,wrap,l]
      · intro l
        obtain ⟨a,c,u,rfl,e⟩ := peel l
        exact ⟨u,(ih k (by omega) _).mpr e,List.mem_map.mpr ⟨(a,c),pairs_all _,rfl⟩⟩

theorem once (n : Nat) : (levels n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [levels]
    | 1 => exact distinct _
    | k+2 =>
      rw [levels]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro w _
        refine List.Pairwise.map _ ?_ pairs_once
        intro p q ne eq
        obtain ⟨a,b,_⟩ := unwrap eq
        exact ne (Prod.ext a b)
      · refine List.Pairwise.imp ?_ (ih k (by omega))
        intro u v ne x m y h eq
        obtain ⟨p,_,a⟩ := List.mem_map.mp m
        obtain ⟨q,_,b⟩ := List.mem_map.mp h
        exact ne (unwrap (a.trans (eq.trans b.symm))).2.2

theorem level_size (n : Nat) : (levels n).length=10^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => decide +kernel
    | k+2 =>
      have count (ws : List W) :
          (ws.flatMap fun w => pairs.map (around w)).length=ws.length*100 := by
        induction ws with
        | nil => rfl
        | cons a l h =>
          have : pairs.length=100 := by decide +kernel
          rw [List.flatMap_cons,List.length_append,List.length_map,this,h,List.length_cons]
          omega
      rw [levels,count,ih k (by omega),Nat.pow_add]

def state (w : W) := scan w.length w

theorem unique_state {m : Mask} (e : Exact m v) : state v=m := by
  funext s
  exact Bool.eq_iff_iff.mpr ((scan_ok _ v (Nat.le_refl _) s).trans (e s).symm)

theorem outside (w : W) (p : D × D) : state (around w p) = send (state w) p :=
  unique_state (wrapped (scan_ok _ w (Nat.le_refl _)) p.1 p.2)

theorem ordinary (v : W) : regular (state v)=true := by
  suffices ∀ n, ∀ w : W, w.length=n → regular (state w)=true from this _ v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w l
    match n with
    | 0 =>
      obtain rfl := List.length_eq_zero_iff.mp l
      decide +kernel
    | 1 =>
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
      have g : state [a]=accepts (some a) := unique_state (start (some a))
      rw [g]
      have bit : a.val%2=0 ∨ a.val%2=1 := by omega
      rcases bit with b|b <;> simp [regular,degree,accepts,flag,Cut.lo,b]
    | k+2 =>
      obtain ⟨a,c,u,rfl,e⟩ := peel l
      rw [show wrap a u c=around u (a,c) from rfl,outside]
      exact (update (ih k (by omega) u e)).2.2.2.2.2 _

#print axioms ordinary
end DecimalObstruction
