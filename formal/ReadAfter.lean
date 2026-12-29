import ReadSound

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

theorem avoid_of (p : 0<x) (w : j<W x) (e : Agree x j y k (n+1))
    (f : Q (O x n) j≠9) : Avoid x j (n+1) := by
  induction n with
  | zero =>
    intro t u
    rw [show t=0 by omega]
    exact f
  | succ n ih =>
    obtain ⟨b,c,_,h,_⟩ := e n (by omega)
    have v : Q (O x n) j≠9 := by
      intro a
      exact f (DecimalSignal.keep (Nat.lt_of_lt_of_le w (DecimalStrip.room p n)) ⟨b,c,h⟩ a).2
    intro t l
    by_cases z : t=n+1
    · exact z ▸ f
    exact ih (fun i s => e i (by omega)) v t (by omega)

theorem Agree.symm (e : Agree x j y k n) : Agree y k x j n := by
  intro t h
  obtain ⟨b,c,d,f,g⟩ := e t h
  exact ⟨b,c,d.symm,d ▸ g,d ▸ f⟩

theorem leading_test (p : 0<x) (u : 0<y) (w : j+2≤W x) (v : k+2≤W y)
    (e : Agree x j y k 17) (a : Q x j<Q y k)
    (f : Q (O x 16) j≠9) (g : Q (O y 16) k≠9) : beginAt (Q x j)≠true := by
  have s := detected (n:=16) (ds:=[]) p u w v e
    (avoid_of p (by omega) e f) (avoid_of u (by omega) e.symm g)
    a (start (pair_bound x _)) (start (pair_bound y _))
    (root_start p) (by simpa using legal p (by omega) 17)
  intro d
  have z := List.all_eq_true.mp d (Q y k) (List.mem_range.mpr (Nat.lt_succ_of_le (pair_bound _ _)))
  simp only [s,Bool.not_true,Bool.false_eq_true] at z

end DecimalSeventeen
