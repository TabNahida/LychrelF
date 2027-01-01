import CenterUnion

/-! A nonempty middle is read with and without its first digit.
The pair of masks, together with this digit, determines both new masks. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
variable {u v w : W} {x y z b n k i j : Nat} {a c : D}

structure Joint where
  front : Nat
  whole : Mask
  tail : Mask

def Joint.hit (j : Joint) := flag (live j.whole && live j.tail)
def Joint.good (j : Joint) := j.front < 10 ∧ regular j.whole=true ∧ regular j.tail=true

def Joint.step (j : Joint) (p : D × D) : Joint :=
  ⟨p.1.val,extend j.whole p.1.val p.2.val,extend j.tail j.front p.2.val⟩

def here (v : W) : Joint := ⟨(v.headD 0).val,state v,state v.tail⟩

theorem here_good (v : W) : (here v).good :=
  ⟨Fin.isLt _,ordinary v,ordinary v.tail⟩

theorem together (v : W) (nonempty : 0<v.length) (p : D × D) :
    here (around v p)=(here v).step p := by
  cases v with
  | nil => simp at nonempty
  | cons a v =>
    have a₁ := outside (a::v) p
    have a₂ := outside v (a,p.2)
    unfold here Joint.step
    rw [a₁]
    change Joint.mk _ _ (state (around v (a,p.2))) = _
    rw [a₂]
    rfl

def evolve (f : Joint → Nat) (j : Joint) :=
  (pairs.map fun p => f (j.step p)).sum

def amountAt (ws : List W) (f : Joint → Nat) :=
  (ws.map (fun v => f (here v))).sum

def atWidth (n : Nat) := amountAt (levels n)

theorem change_width (ws : List W) (h : ∀ w∈ws, 0<w.length) (f : Joint → Nat) :
    amountAt (ws.flatMap fun v => pairs.map (around v)) f=amountAt ws (evolve f) := by
  induction ws with
  | nil => simp [amountAt]
  | cons v l ih =>
    have pos := h _ (List.mem_cons_self ..)
    have r := ih fun w p => h w (List.mem_cons_of_mem _ p)
    rw [List.flatMap_cons]
    simp only [amountAt,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at r ⊢
    rw [r,List.map_map]
    simp only [Function.comp_def,together v pos,evolve]

theorem propagate (n : Nat) (h : 0<n) (f : Joint → Nat) :
    atWidth (n+2) f=atWidth n (evolve f) := by
  unfold atWidth
  rw [levels,change_width]
  exact fun w p => ((listed _ _).mp p).symm ▸ h

theorem common_hit (n : Nat) : common n=atWidth n Joint.hit := by
  have q : ((words n).filter overlap).length=((levels n).filter overlap).length := by
    apply lengths (List.Pairwise.filter _ (distinct _)) (List.Pairwise.filter _ (once _))
    intro w
    rw [List.mem_filter,List.mem_filter,all_words,listed]
  have g (ws : List W) : (ws.filter overlap).length=amountAt ws Joint.hit := by
    induction ws with
    | nil => rfl
    | cons a l ih =>
      have eq : (here a).hit=flag (overlap a) := rfl
      unfold amountAt at ih ⊢
      rw [List.map_cons,List.sum_cons,eq]
      cases z : overlap a <;> simp [z,flag,ih,Nat.add_comm]
  exact q.trans (g _)

#print axioms common_hit
end DecimalObstruction
