import PanelLayer

namespace DecimalPanel
open DecimalStrip (Gate Cell ten W cut factor O)
set_option maxHeartbeats 1500000
variable {x y i j k n a b c f h l t u v : Nat}

open Middle (pair high low next upper lower)
variable {d : Nat} {G : Nat → Gate} {p : Nat → Nat}

def natural (x : Nat) : Chart where
  width i := W (O x i)
  step i := factor (O x i)
  boundary i := cut (O x i)

theorem observed (pos : 0<x) (h : j<W (O x i)) (n : Nat) :
    Window (column (natural x) j) i n (fun k => reading x j (i+k)) := by
  intro k _
  have b := DecimalStrip.room (DecimalStrip.pos pos i) k
  rw [show O (O x i) k=O x (i+k) from (Middle.shift 10 x i k).symm] at b
  exact real_fit (Nat.lt_of_lt_of_le h b)

theorem known (pos : 0<x) (h : j<W (O x i)) :
    Reads (natural x) i j (pair ten (O x i) j) := ⟨_,observed pos h 5,rfl⟩

theorem complete (pos : 0<x) : Coherent x (natural x) := by
  refine ⟨rfl,?_,fun i => left_edge (DecimalStrip.pos pos i),?_,?_,?_,?_⟩
  · intro i
    change W (next 10 (O x i))=W (O x i)+gain (factor (O x i))
    rw [gain_value]
    exact (Middle.grows ten _ (DecimalStrip.pos pos i)).1
  · intro i a r
    rw [r.unique (known pos (Middle.width_pos ten (DecimalStrip.pos pos i)))]
    exact right_edge (DecimalStrip.pos pos i)
  · intro j h
    exact known (i:=0) pos h
  · intro i a e r
    change factor (O x i)=10 at e
    have t : W (next 10 (O x i))=W (O x i)+1 := by
      unfold W
      rw [(Middle.grows ten _ (DecimalStrip.pos pos i)).1,←gain_value,e];rfl
    rw [r.unique (known pos (Middle.width_pos ten (DecimalStrip.pos pos (i+1))))]
    change Reads (natural x) (i+1) (W (O x i)) (pair ten (next 10 (O x i)) 0)
    rw [←new_pair t]
    exact known pos (show W (O x i)<W (next 10 (O x i)) by omega)
  intro i j h
  exact ⟨_,observed pos h 6⟩

theorem same (pos : 0<x) (S : Chart) : Coherent x S →
    ∀ i, S.width i=W (O x i) ∧ S.step i=factor (O x i) ∧
       ∀ j, j≤S.width i → S.boundary i j=cut (O x i) j := by
  intro h i
  have e := h.readback pos i
  obtain ⟨m,n,_⟩ := h.advance (DecimalStrip.pos pos i) e
  exact ⟨e.1,m,fun _ r => n _ (by rwa [←e.1])⟩

end DecimalPanel
