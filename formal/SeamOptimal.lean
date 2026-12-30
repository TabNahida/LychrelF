import SeamSharp
import SeamProfile
import SeamLong

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open Bytes (depth original long complete test_long full_record long_record)
open Bytes.Run (shared correct)

def ref (t : Nat) := O original.origin (t%53)

theorem positive (t : Nat) : 0<ref t :=
  DecimalStrip.pos (correct complete.1).1 _

theorem opening (t : Nat) : atCut (ref t) depth (code t) :=
  (full_record (t%53) (by omega)).1

theorem successor (t : Nat) : shared (next 10 (ref t)) (ref (t+1)) depth := by
  change shared (O original.origin (t%53+1)) (O original.origin ((t+1)%53)) depth
  by_cases h : t%53=52
  · rw [show t%53+1=53 by omega,show (t+1)%53=0 by omega]
    exact Bytes.original_ends
  rw [show t%53+1=(t+1)%53 by omega]
  exact fun _ _ => ⟨rfl,rfl⟩

theorem profile_change {a b c : Nat} (h : shared b c depth) :
    profile a b depth ↔ profile a c depth := by
  have e := shared_profile h
  exact ⟨fun p i l => (p i l).trans (e i l),fun p i l => (p i l).trans (e i l).symm⟩

theorem one_more (a : 0<x) (s : profile x (ref t) depth) :
    profile (next 10 x) (ref (t+1)) depth ↔ atCut x depth (code t) := by
  rw [←profile_change (successor t),boundary_iff a (positive t) s (by decide),
    (opening t).1,(opening t).2]
  rfl

def follows (x p n : Nat) :=
  ∀ t, t≤n → profile (O x t) (ref (p+t)) depth

def followsDigits (x p n : Nat) :=
  ∀ t, t≤n → shared (O x t) (ref (p+t)) depth

/-- No growth schedule has to be included with the profiles. -/
theorem profile_iff (a : 0<x) : follows x p n ↔
    profile x (ref p) depth ∧ copies x depth p n := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _),?_⟩
    intro t r
    exact (one_more (DecimalStrip.pos a t) (h t (by omega))).mp (h (t+1) r)
  rintro ⟨b,s⟩ t l
  induction t with
  | zero => exact b
  | succ i ih =>
    exact (one_more (DecimalStrip.pos a i) (ih (by omega))).mpr (s i l)

theorem forced_digits (a : 0<x) (m : follows x p n) (l : t<n) :
    shared (O x (t+1)) (ref (p+(t+1))) depth := by
  have e := m t (by omega)
  obtain ⟨f,g⟩ := ((profile_iff a).mp m).2 t l
  have u := opening (p+t)
  have q := digits_next (DecimalStrip.pos a t) (positive _) e
    (f.trans u.1.symm) (g.trans u.2.symm)
  intro j h
  have v := successor (p+t) j h
  exact ⟨(q j h).1.trans v.1,(q j h).2.trans v.2⟩

theorem reflect_all (p : Nat) : 0<O long.origin (start p) ∧
    followsDigits (O long.origin (start p)) p (bound p) ∧
    ∀ t, t<bound p → DecimalExtension.avoids (O long.origin (start p)) t := by
  have s := length p
  have l := (correct test_long.1).1
  refine ⟨DecimalStrip.pos l _,?_,?_⟩
  · intro t h
    rw [←Read.shift,ref,
      show (p+t)%53=(48+(start p+t))%53 by unfold start;omega]
    exact Bytes.long_ends (by omega)
  intro t h
  have e := marked long_record l (i:=start p+t) (by omega) rfl
  unfold DecimalExtension.avoids at *
  rw [←Read.shift,←Nat.add_assoc]
  exact e

theorem optimal_profiles (p n : Nat) :
    ((∃ x, 0<x ∧ follows x p n) ↔ n≤bound p) ∧
    ((∃ x, 0<x ∧ followsDigits x p n) ↔ n≤bound p) := by
  have v (x : Nat) (q : followsDigits x p n) : follows x p n :=
    fun t l => shared_profile (q t l)
  have z (x : Nat) (a : 0<x) (q : follows x p n) :=
    ceiling a ((profile_iff a).mp q).2
  have r (e : n≤bound p) : ∃ x, 0<x ∧ followsDigits x p n := by
    obtain ⟨a,b,_⟩ := reflect_all p
    exact ⟨_,a,fun t l => b t (by omega)⟩
  refine ⟨⟨fun ⟨x,a,q⟩ => z x a q,?_⟩,⟨fun ⟨x,a,q⟩ => z x a (v x q),r⟩⟩
  intro h
  obtain ⟨x,a,q⟩ := r h
  exact ⟨x,a,v x q⟩

end DecimalSeam
