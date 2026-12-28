import DecimalDelay
import EndAgreement

/-!
A certificate for the first three decimal opposite sums. A node may use a
shorter prefix for either successor. Both incoming carries are checked.
-/
namespace DecimalPhase53
open DecimalDelay (seen)
open Middle (next upper)
open Guard.Budget (ten)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def phases : List (List Nat) :=
  [[2,1,15],
   [4,3,10],
   [8,7,0],
   [16,14,0],
   [7,12,5],
   [15,4,12],
   [6,10,7],
   [13,0,15],
   [4,4,6],
   [8,8,13],
   [16,17,6],
   [7,15,14],
   [15,11,9],
   [6,8,2],
   [12,16,4],
   [3,10,11],
   [7,1,4],
   [14,2,8],
   [5,7,10],
   [10,15,1],
   [1,7,7],
   [2,14,14],
   [5,9,10],
   [11,9,0],
   [2,1,10],
   [4,3,0],
   [8,6,1],
   [16,12,2],
   [7,10,5],
   [15,0,12],
   [6,6,3],
   [12,12,6],
   [3,6,9],
   [6,13,9],
   [13,6,9],
   [4,10,16],
   [9,1,13],
   [18,3,6],
   [9,12,9],
   [10,2,3],
   [1,3,5],
   [2,6,11],
   [4,13,2],
   [9,6,5],
   [18,12,10],
   [9,12,4],
   [10,2,7],
   [1,3,9],
   [2,7,9],
   [4,14,18],
   [9,9,17],
   [10,9,7],
   [1,0,17]]

def anchor : List Nat := [2,1,15,4,0,11,7,10,8,17,5,6,4,3,10]

def phase (t : Nat) := phases[t % 53]?.getD []

theorem separate (s t : Nat) : phase s = phase t ↔ s % 53 = t % 53 := by
  have h : ∀ i j : Fin 53, phases[i.val]?.getD [] = phases[j.val]?.getD [] → i.val = j.val := by
    decide +kernel
  constructor
  · exact h ⟨s%53,by omega⟩ ⟨t%53,by omega⟩
  · intro e
    unfold phase
    rw [e]

def Fits (t : Nat) (q : List Nat) : Prop :=
  ∀ x, 0 < x → seen x q.length = q →
    ∀ i, t+i ≤ 55 → seen (Ordinary.orbit 10 x i) 3 = phase (t+i)

theorem short {x : Nat} {q v : List Nat} (h : seen x q.length = q)
    (len : v.length ≤ q.length) (pref : q.take v.length = v) :
    seen x v.length = v := by
  have e := congrArg (List.take v.length) h
  rw [seen,DecimalDelay.take _ _ len,pref] at e
  exact e

theorem terminal : Fits 55 [8,7,0] := by
  intro x _ u i b
  rw [show i=0 by omega]
  exact u

def Edge (q : List Nat) (bit : Nat) (v : List Nat) : Prop :=
  v.length ≤ q.length ∧ (DecimalDelay.out q bit).take v.length = v

instance (q : List Nat) (bit : Nat) (v : List Nat) : Decidable (Edge q bit v) := by
  unfold Edge
  infer_instance

private theorem step {x t bit : Nat} {q v : List Nat}
    (pos : 0 < x) (obs : seen x q.length = q)
    (c : upper ten x q.length = bit)
    (fit : Fits (t+1) v) (edge : Edge q bit v) (i : Nat) (le : t+(i+1) ≤ 55) :
    seen (Ordinary.orbit 10 x (i+1)) 3 = phase (t+(i+1)) := by
  have h := (DecimalDelay.output pos q.length).1
  rw [obs,c] at h
  have take := edge.2
  rw [h,seen,DecimalDelay.take _ _ edge.1] at take
  rw [DecimalDelay.shift,show t+(i+1)=t+1+i by omega]
  exact fit (next 10 x) (by unfold next; omega) take i (by omega)

theorem fork {t : Nat} {q a b : List Nat} (f : Fits (t+1) a) (g : Fits (t+1) b)
    (ok : 3 ≤ q.length ∧ q.take 3 = phase t ∧ Edge q 0 a ∧ Edge q 1 b) :
    Fits t q := by
  intro x pos obs i le
  cases i with
  | zero =>
    have h := congrArg (List.take 3) obs
    rw [seen,DecimalDelay.take _ _ ok.1,ok.2.1] at h
    exact h
  | succ i =>
    rcases Middle.bit ten (n:=x) (j:=q.length) with c|c
    · exact step pos obs c f ok.2.2.1 i le
    · exact step pos obs c g ok.2.2.2 i le

private theorem e0 : Fits 54 [4,3,10,9,8] :=
  fork terminal terminal (by decide +kernel)
private theorem e1 : Fits 54 [4,3,10,9,7] :=
  fork terminal terminal (by decide +kernel)
private theorem e2 : Fits 54 [4,3,10,9,6] :=
  fork terminal terminal (by decide +kernel)
private theorem e3 : Fits 54 [4,3,10,9,5] :=
  fork terminal terminal (by decide +kernel)
private theorem e4 : Fits 54 [4,3,10,9,4] :=
  fork terminal terminal (by decide +kernel)
private theorem e5 : Fits 54 [4,3,10,9,3] :=
  fork terminal terminal (by decide +kernel)
private theorem e6 : Fits 54 [4,3,10,9,2] :=
  fork terminal terminal (by decide +kernel)
private theorem e7 : Fits 54 [4,3,10,9,1] :=
  fork terminal terminal (by decide +kernel)
private theorem e8 : Fits 54 [4,3,10,9,0] :=
  fork terminal terminal (by decide +kernel)
private theorem e9 : Fits 54 [4,3,10,8] :=
  fork terminal terminal (by decide +kernel)
private theorem e10 : Fits 54 [4,3,10,7] :=
  fork terminal terminal (by decide +kernel)
private theorem e11 : Fits 54 [4,3,10,6] :=
  fork terminal terminal (by decide +kernel)
private theorem e12 : Fits 54 [4,3,10,5] :=
  fork terminal terminal (by decide +kernel)
private theorem e13 : Fits 54 [4,3,10,4] :=
  fork terminal terminal (by decide +kernel)
private theorem e14 : Fits 54 [4,3,10,3] :=
  fork terminal terminal (by decide +kernel)
private theorem e15 : Fits 53 [2,1,15,4,4,6] :=
  fork e0 e0 (by decide +kernel)
private theorem e16 : Fits 53 [2,1,15,4,4,5] :=
  fork e0 e0 (by decide +kernel)
private theorem e17 : Fits 53 [2,1,15,4,4,4] :=
  fork e0 e0 (by decide +kernel)
private theorem e18 : Fits 53 [2,1,15,4,4,3] :=
  fork e0 e0 (by decide +kernel)
private theorem e19 : Fits 53 [2,1,15,4,4,2] :=
  fork e0 e0 (by decide +kernel)
private theorem e20 : Fits 53 [2,1,15,4,4,1] :=
  fork e0 e0 (by decide +kernel)
private theorem e21 : Fits 53 [2,1,15,4,4,0] :=
  fork e0 e0 (by decide +kernel)
private theorem e22 : Fits 53 [2,1,15,4,3] :=
  fork e2 e1 (by decide +kernel)
private theorem e23 : Fits 53 [2,1,15,4,2] :=
  fork e4 e3 (by decide +kernel)
private theorem e24 : Fits 53 [2,1,15,4,1] :=
  fork e6 e5 (by decide +kernel)
private theorem e25 : Fits 53 [2,1,15,4,0] :=
  fork e8 e7 (by decide +kernel)
private theorem e26 : Fits 53 [2,1,15,3] :=
  fork e10 e9 (by decide +kernel)
private theorem e27 : Fits 53 [2,1,15,2] :=
  fork e12 e11 (by decide +kernel)
private theorem e28 : Fits 53 [2,1,15,1] :=
  fork e14 e13 (by decide +kernel)
private theorem e29 : Fits 52 [1,0,17,11,11,12] :=
  fork e16 e15 (by decide +kernel)
private theorem e30 : Fits 52 [1,0,17,11,11,11] :=
  fork e18 e17 (by decide +kernel)
private theorem e31 : Fits 52 [1,0,17,11,11,10] :=
  fork e20 e19 (by decide +kernel)
private theorem e32 : Fits 52 [1,0,17,11,11,9] :=
  fork e22 e21 (by decide +kernel)
private theorem e33 : Fits 52 [1,0,17,11,10] :=
  fork e24 e23 (by decide +kernel)
private theorem e34 : Fits 52 [1,0,17,11,9] :=
  fork e26 e25 (by decide +kernel)
private theorem e35 : Fits 52 [1,0,17,11,8] :=
  fork e26 e26 (by decide +kernel)
private theorem e36 : Fits 52 [1,0,17,11,7] :=
  fork e26 e26 (by decide +kernel)
private theorem e37 : Fits 52 [1,0,17,11,6] :=
  fork e26 e26 (by decide +kernel)
private theorem e38 : Fits 52 [1,0,17,11,5] :=
  fork e26 e26 (by decide +kernel)
private theorem e39 : Fits 52 [1,0,17,11,4] :=
  fork e26 e26 (by decide +kernel)
private theorem e40 : Fits 52 [1,0,17,11,3] :=
  fork e26 e26 (by decide +kernel)
private theorem e41 : Fits 52 [1,0,17,10] :=
  fork e28 e27 (by decide +kernel)
private theorem e42 : Fits 51 [10,9,7,13,12] :=
  fork e36 e36 (by decide +kernel)
private theorem e43 : Fits 51 [10,9,7,13,11] :=
  fork e37 e37 (by decide +kernel)
private theorem e44 : Fits 51 [10,9,7,13,10] :=
  fork e38 e38 (by decide +kernel)
private theorem e45 : Fits 51 [10,9,7,13,9] :=
  fork e40 e39 (by decide +kernel)
private theorem e46 : Fits 51 [10,9,7,13,7,5] :=
  fork e29 e29 (by decide +kernel)
private theorem e47 : Fits 51 [10,9,7,13,7,4] :=
  fork e30 e30 (by decide +kernel)
private theorem e48 : Fits 51 [10,9,7,13,7,3] :=
  fork e31 e31 (by decide +kernel)
private theorem e49 : Fits 51 [10,9,7,13,7,2] :=
  fork e32 e32 (by decide +kernel)
private theorem e50 : Fits 51 [10,9,7,13,6] :=
  fork e33 e33 (by decide +kernel)
private theorem e51 : Fits 51 [10,9,7,13,5] :=
  fork e34 e34 (by decide +kernel)
private theorem e52 : Fits 51 [10,9,7,13,4] :=
  fork e35 e35 (by decide +kernel)
private theorem e53 : Fits 51 [10,9,7,12] :=
  fork e41 e41 (by decide +kernel)
private theorem e54 : Fits 50 [9,9,17,14,9] :=
  fork e52 e51 (by decide +kernel)
private theorem e55 : Fits 50 [9,9,17,14,7] :=
  fork e42 e42 (by decide +kernel)
private theorem e56 : Fits 50 [9,9,17,14,6] :=
  fork e43 e43 (by decide +kernel)
private theorem e57 : Fits 50 [9,9,17,14,5] :=
  fork e44 e44 (by decide +kernel)
private theorem e58 : Fits 50 [9,9,17,14,4] :=
  fork e45 e45 (by decide +kernel)
private theorem e59 : Fits 50 [9,9,17,13] :=
  fork e53 e53 (by decide +kernel)
private theorem e60 : Fits 50 [9,9,17,5,2,3] :=
  fork e46 e46 (by decide +kernel)
private theorem e61 : Fits 50 [9,9,17,5,2,2] :=
  fork e47 e47 (by decide +kernel)
private theorem e62 : Fits 50 [9,9,17,5,2,1] :=
  fork e48 e48 (by decide +kernel)
private theorem e63 : Fits 50 [9,9,17,5,2,0] :=
  fork e49 e49 (by decide +kernel)
private theorem e64 : Fits 50 [9,9,17,5,1] :=
  fork e50 e50 (by decide +kernel)
private theorem e65 : Fits 50 [9,9,17,5,0] :=
  fork e51 e51 (by decide +kernel)
private theorem e66 : Fits 49 [4,14,18,6,13] :=
  fork e56 e55 (by decide +kernel)
private theorem e67 : Fits 49 [4,14,18,6,12] :=
  fork e58 e57 (by decide +kernel)
private theorem e68 : Fits 49 [4,14,18,6,9] :=
  fork e59 e54 (by decide +kernel)
private theorem e69 : Fits 49 [4,14,18,6,8] :=
  fork e59 e59 (by decide +kernel)
private theorem e70 : Fits 49 [4,14,18,6,7] :=
  fork e59 e59 (by decide +kernel)
private theorem e71 : Fits 49 [4,14,18,6,6] :=
  fork e59 e59 (by decide +kernel)
private theorem e72 : Fits 49 [4,14,18,2,1,1] :=
  fork e61 e60 (by decide +kernel)
private theorem e73 : Fits 49 [4,14,18,2,1,0] :=
  fork e63 e62 (by decide +kernel)
private theorem e74 : Fits 49 [4,14,18,2,0] :=
  fork e65 e64 (by decide +kernel)
private theorem e75 : Fits 48 [2,7,9,3,6] :=
  fork e67 e66 (by decide +kernel)
private theorem e76 : Fits 48 [2,7,9,3,4] :=
  fork e69 e68 (by decide +kernel)
private theorem e77 : Fits 48 [2,7,9,3,3] :=
  fork e71 e70 (by decide +kernel)
private theorem e78 : Fits 48 [2,7,9,1,0,10] :=
  fork e73 e72 (by decide +kernel)
private theorem e79 : Fits 48 [2,7,9,1,0,8] :=
  fork e74 e74 (by decide +kernel)
private theorem e80 : Fits 48 [2,7,9,1,0,7] :=
  fork e74 e74 (by decide +kernel)
private theorem e81 : Fits 48 [2,7,9,1,0,6] :=
  fork e74 e74 (by decide +kernel)
private theorem e82 : Fits 48 [2,7,9,1,0,5] :=
  fork e74 e74 (by decide +kernel)
private theorem e83 : Fits 48 [2,7,9,1,0,4] :=
  fork e74 e74 (by decide +kernel)
private theorem e84 : Fits 48 [2,7,9,1,0,3] :=
  fork e74 e74 (by decide +kernel)
private theorem e85 : Fits 48 [2,7,9,1,0,2] :=
  fork e74 e74 (by decide +kernel)
private theorem e86 : Fits 48 [2,7,9,1,0,1] :=
  fork e74 e74 (by decide +kernel)
private theorem e87 : Fits 47 [1,3,9,11,12,16] :=
  fork e75 e75 (by decide +kernel)
private theorem e88 : Fits 47 [1,3,9,11,11] :=
  fork e77 e76 (by decide +kernel)
private theorem e89 : Fits 47 [1,3,9,10,9,14,18] :=
  fork e78 e78 (by decide +kernel)
private theorem e90 : Fits 47 [1,3,9,10,9,14,17] :=
  fork e78 e78 (by decide +kernel)
private theorem e91 : Fits 47 [1,3,9,10,9,14,16] :=
  fork e78 e78 (by decide +kernel)
private theorem e92 : Fits 47 [1,3,9,10,9,14,15] :=
  fork e78 e78 (by decide +kernel)
private theorem e93 : Fits 47 [1,3,9,10,9,14,14] :=
  fork e78 e78 (by decide +kernel)
private theorem e94 : Fits 47 [1,3,9,10,9,14,13] :=
  fork e78 e78 (by decide +kernel)
private theorem e95 : Fits 47 [1,3,9,10,9,14,12] :=
  fork e78 e78 (by decide +kernel)
private theorem e96 : Fits 47 [1,3,9,10,9,14,11] :=
  fork e78 e78 (by decide +kernel)
private theorem e97 : Fits 47 [1,3,9,10,9,14,10] :=
  fork e78 e78 (by decide +kernel)
private theorem e98 : Fits 47 [1,3,9,10,9,13] :=
  fork e80 e79 (by decide +kernel)
private theorem e99 : Fits 47 [1,3,9,10,9,12] :=
  fork e82 e81 (by decide +kernel)
private theorem e100 : Fits 47 [1,3,9,10,9,11] :=
  fork e84 e83 (by decide +kernel)
private theorem e101 : Fits 47 [1,3,9,10,9,10] :=
  fork e86 e85 (by decide +kernel)
private theorem e102 : Fits 46 [10,2,7,13,17,8] :=
  fork e87 e87 (by decide +kernel)
private theorem e103 : Fits 46 [10,2,7,13,16] :=
  fork e88 e88 (by decide +kernel)
private theorem e104 : Fits 46 [10,2,7,12,15,16] :=
  fork e98 e98 (by decide +kernel)
private theorem e105 : Fits 46 [10,2,7,12,15,15] :=
  fork e99 e99 (by decide +kernel)
private theorem e106 : Fits 46 [10,2,7,12,15,14] :=
  fork e100 e100 (by decide +kernel)
private theorem e107 : Fits 46 [10,2,7,12,15,13] :=
  fork e101 e101 (by decide +kernel)
private theorem e108 : Fits 46 [10,2,7,12,15,8,9] :=
  fork e90 e89 (by decide +kernel)
private theorem e109 : Fits 46 [10,2,7,12,15,8,8] :=
  fork e91 e91 (by decide +kernel)
private theorem e110 : Fits 46 [10,2,7,12,15,8,7] :=
  fork e92 e92 (by decide +kernel)
private theorem e111 : Fits 46 [10,2,7,12,15,8,6] :=
  fork e93 e93 (by decide +kernel)
private theorem e112 : Fits 46 [10,2,7,12,15,8,5] :=
  fork e94 e94 (by decide +kernel)
private theorem e113 : Fits 46 [10,2,7,12,15,8,4] :=
  fork e95 e95 (by decide +kernel)
private theorem e114 : Fits 46 [10,2,7,12,15,8,3] :=
  fork e96 e96 (by decide +kernel)
private theorem e115 : Fits 46 [10,2,7,12,15,8,2] :=
  fork e97 e97 (by decide +kernel)
private theorem e116 : Fits 46 [10,2,7,12,15,7] :=
  fork e98 e98 (by decide +kernel)
private theorem e117 : Fits 46 [10,2,7,12,15,6] :=
  fork e99 e99 (by decide +kernel)
private theorem e118 : Fits 45 [9,12,4,9,8,0] :=
  fork e102 e102 (by decide +kernel)
private theorem e119 : Fits 45 [9,12,4,9,7] :=
  fork e103 e103 (by decide +kernel)
private theorem e120 : Fits 45 [9,12,4,8,16,18] :=
  fork e104 e104 (by decide +kernel)
private theorem e121 : Fits 45 [9,12,4,8,16,17] :=
  fork e105 e105 (by decide +kernel)
private theorem e122 : Fits 45 [9,12,4,8,16,16] :=
  fork e106 e106 (by decide +kernel)
private theorem e123 : Fits 45 [9,12,4,8,16,15] :=
  fork e107 e107 (by decide +kernel)
private theorem e124 : Fits 45 [9,12,4,8,16,10,8] :=
  fork e108 e108 (by decide +kernel)
private theorem e125 : Fits 45 [9,12,4,8,16,10,7] :=
  fork e109 e109 (by decide +kernel)
private theorem e126 : Fits 45 [9,12,4,8,16,10,6] :=
  fork e110 e110 (by decide +kernel)
private theorem e127 : Fits 45 [9,12,4,8,16,10,5] :=
  fork e111 e111 (by decide +kernel)
private theorem e128 : Fits 45 [9,12,4,8,16,10,4] :=
  fork e112 e112 (by decide +kernel)
private theorem e129 : Fits 45 [9,12,4,8,16,10,3] :=
  fork e113 e113 (by decide +kernel)
private theorem e130 : Fits 45 [9,12,4,8,16,10,2] :=
  fork e114 e114 (by decide +kernel)
private theorem e131 : Fits 45 [9,12,4,8,16,10,1] :=
  fork e115 e115 (by decide +kernel)
private theorem e132 : Fits 45 [9,12,4,8,16,9] :=
  fork e117 e116 (by decide +kernel)
private theorem e133 : Fits 45 [9,12,4,8,16,8] :=
  fork e105 e105 (by decide +kernel)
private theorem e134 : Fits 44 [18,12,10,17,9,9] :=
  fork e119 e118 (by decide +kernel)
private theorem e135 : Fits 44 [18,12,10,16,18,18] :=
  fork e120 e120 (by decide +kernel)
private theorem e136 : Fits 44 [18,12,10,16,18,17] :=
  fork e121 e121 (by decide +kernel)
private theorem e137 : Fits 44 [18,12,10,16,18,16] :=
  fork e122 e122 (by decide +kernel)
private theorem e138 : Fits 44 [18,12,10,16,18,15] :=
  fork e123 e123 (by decide +kernel)
private theorem e139 : Fits 44 [18,12,10,16,18,10,7] :=
  fork e124 e124 (by decide +kernel)
private theorem e140 : Fits 44 [18,12,10,16,18,10,6] :=
  fork e125 e125 (by decide +kernel)
private theorem e141 : Fits 44 [18,12,10,16,18,10,5] :=
  fork e126 e126 (by decide +kernel)
private theorem e142 : Fits 44 [18,12,10,16,18,10,4] :=
  fork e127 e127 (by decide +kernel)
private theorem e143 : Fits 44 [18,12,10,16,18,10,3] :=
  fork e128 e128 (by decide +kernel)
private theorem e144 : Fits 44 [18,12,10,16,18,10,2] :=
  fork e129 e129 (by decide +kernel)
private theorem e145 : Fits 44 [18,12,10,16,18,10,1] :=
  fork e130 e130 (by decide +kernel)
private theorem e146 : Fits 44 [18,12,10,16,18,10,0] :=
  fork e131 e131 (by decide +kernel)
private theorem e147 : Fits 44 [18,12,10,16,18,9] :=
  fork e133 e132 (by decide +kernel)
private theorem e148 : Fits 44 [18,12,10,16,18,8] :=
  fork e121 e121 (by decide +kernel)
private theorem e149 : Fits 43 [9,6,5,8,9,9] :=
  fork e135 e134 (by decide +kernel)
private theorem e150 : Fits 43 [9,6,5,8,9,8] :=
  fork e137 e136 (by decide +kernel)
private theorem e151 : Fits 43 [9,6,5,8,9,7,18] :=
  fork e138 e138 (by decide +kernel)
private theorem e152 : Fits 43 [9,6,5,8,9,7,17] :=
  fork e138 e138 (by decide +kernel)
private theorem e153 : Fits 43 [9,6,5,8,9,7,16] :=
  fork e138 e138 (by decide +kernel)
private theorem e154 : Fits 43 [9,6,5,8,9,7,15] :=
  fork e138 e138 (by decide +kernel)
private theorem e155 : Fits 43 [9,6,5,8,9,7,14] :=
  fork e138 e138 (by decide +kernel)
private theorem e156 : Fits 43 [9,6,5,8,9,7,13] :=
  fork e138 e138 (by decide +kernel)
private theorem e157 : Fits 43 [9,6,5,8,9,5,3] :=
  fork e140 e139 (by decide +kernel)
private theorem e158 : Fits 43 [9,6,5,8,9,5,2] :=
  fork e142 e141 (by decide +kernel)
private theorem e159 : Fits 43 [9,6,5,8,9,5,1] :=
  fork e144 e143 (by decide +kernel)
private theorem e160 : Fits 43 [9,6,5,8,9,5,0] :=
  fork e146 e145 (by decide +kernel)
private theorem e161 : Fits 43 [9,6,5,8,9,4] :=
  fork e148 e147 (by decide +kernel)
private theorem e162 : Fits 42 [4,13,2,4,4,14] :=
  fork e150 e149 (by decide +kernel)
private theorem e163 : Fits 42 [4,13,2,4,4,13,18] :=
  fork e152 e151 (by decide +kernel)
private theorem e164 : Fits 42 [4,13,2,4,4,13,17] :=
  fork e154 e153 (by decide +kernel)
private theorem e165 : Fits 42 [4,13,2,4,4,13,16] :=
  fork e156 e155 (by decide +kernel)
private theorem e166 : Fits 42 [4,13,2,4,4,12,11,4] :=
  fork e157 e157 (by decide +kernel)
private theorem e167 : Fits 42 [4,13,2,4,4,12,11,3] :=
  fork e157 e157 (by decide +kernel)
private theorem e168 : Fits 42 [4,13,2,4,4,12,11,2] :=
  fork e157 e157 (by decide +kernel)
private theorem e169 : Fits 42 [4,13,2,4,4,12,11,1] :=
  fork e157 e157 (by decide +kernel)
private theorem e170 : Fits 42 [4,13,2,4,4,12,11,0] :=
  fork e157 e157 (by decide +kernel)
private theorem e171 : Fits 42 [4,13,2,4,4,12,10] :=
  fork e159 e158 (by decide +kernel)
private theorem e172 : Fits 42 [4,13,2,4,4,12,9] :=
  fork e161 e160 (by decide +kernel)
private theorem e173 : Fits 42 [4,13,2,4,4,12,8] :=
  fork e161 e161 (by decide +kernel)
private theorem e174 : Fits 42 [4,13,2,4,4,12,7] :=
  fork e161 e161 (by decide +kernel)
private theorem e175 : Fits 42 [4,13,2,4,4,12,6] :=
  fork e161 e161 (by decide +kernel)
private theorem e176 : Fits 42 [4,13,2,4,4,12,5] :=
  fork e161 e161 (by decide +kernel)
private theorem e177 : Fits 42 [4,13,2,4,4,12,4] :=
  fork e161 e161 (by decide +kernel)
private theorem e178 : Fits 42 [4,13,2,4,4,12,3] :=
  fork e161 e161 (by decide +kernel)
private theorem e179 : Fits 42 [4,13,2,4,4,12,2] :=
  fork e161 e161 (by decide +kernel)
private theorem e180 : Fits 41 [2,6,11,1,12,6,10] :=
  fork e162 e162 (by decide +kernel)
private theorem e181 : Fits 41 [2,6,11,1,12,6,9] :=
  fork e163 e162 (by decide +kernel)
private theorem e182 : Fits 41 [2,6,11,1,12,6,8] :=
  fork e165 e164 (by decide +kernel)
private theorem e183 : Fits 41 [2,6,11,1,12,5,15,11] :=
  fork e167 e166 (by decide +kernel)
private theorem e184 : Fits 41 [2,6,11,1,12,5,15,10] :=
  fork e169 e168 (by decide +kernel)
private theorem e185 : Fits 41 [2,6,11,1,12,5,15,9] :=
  fork e171 e170 (by decide +kernel)
private theorem e186 : Fits 41 [2,6,11,1,12,5,15,8] :=
  fork e171 e171 (by decide +kernel)
private theorem e187 : Fits 41 [2,6,11,1,12,5,14] :=
  fork e173 e172 (by decide +kernel)
private theorem e188 : Fits 41 [2,6,11,1,12,5,13] :=
  fork e175 e174 (by decide +kernel)
private theorem e189 : Fits 41 [2,6,11,1,12,5,12] :=
  fork e177 e176 (by decide +kernel)
private theorem e190 : Fits 41 [2,6,11,1,12,5,11] :=
  fork e179 e178 (by decide +kernel)
private theorem e191 : Fits 40 [1,3,5,10,15,12,14] :=
  fork e181 e180 (by decide +kernel)
private theorem e192 : Fits 40 [1,3,5,10,15,12,13,18] :=
  fork e182 e182 (by decide +kernel)
private theorem e193 : Fits 40 [1,3,5,10,15,12,13,17] :=
  fork e182 e182 (by decide +kernel)
private theorem e194 : Fits 40 [1,3,5,10,15,12,13,16] :=
  fork e182 e182 (by decide +kernel)
private theorem e195 : Fits 40 [1,3,5,10,15,12,7,5] :=
  fork e184 e183 (by decide +kernel)
private theorem e196 : Fits 40 [1,3,5,10,15,12,7,4] :=
  fork e186 e185 (by decide +kernel)
private theorem e197 : Fits 40 [1,3,5,10,15,12,6] :=
  fork e188 e187 (by decide +kernel)
private theorem e198 : Fits 40 [1,3,5,10,15,12,5] :=
  fork e190 e189 (by decide +kernel)
private theorem e199 : Fits 39 [10,2,3,7,8,4,11] :=
  fork e197 e197 (by decide +kernel)
private theorem e200 : Fits 39 [10,2,3,7,8,4,10] :=
  fork e198 e198 (by decide +kernel)
private theorem e201 : Fits 39 [10,2,3,7,8,4,9,16] :=
  fork e191 e191 (by decide +kernel)
private theorem e202 : Fits 39 [10,2,3,7,8,4,9,15] :=
  fork e191 e191 (by decide +kernel)
private theorem e203 : Fits 39 [10,2,3,7,8,4,9,14] :=
  fork e191 e191 (by decide +kernel)
private theorem e204 : Fits 39 [10,2,3,7,8,4,9,13] :=
  fork e191 e191 (by decide +kernel)
private theorem e205 : Fits 39 [10,2,3,7,8,4,9,12] :=
  fork e191 e191 (by decide +kernel)
private theorem e206 : Fits 39 [10,2,3,7,8,4,9,11] :=
  fork e191 e191 (by decide +kernel)
private theorem e207 : Fits 39 [10,2,3,7,8,4,9,10] :=
  fork e191 e191 (by decide +kernel)
private theorem e208 : Fits 39 [10,2,3,7,8,4,9,9] :=
  fork e192 e191 (by decide +kernel)
private theorem e209 : Fits 39 [10,2,3,7,8,4,9,8] :=
  fork e193 e193 (by decide +kernel)
private theorem e210 : Fits 39 [10,2,3,7,8,4,9,7] :=
  fork e194 e194 (by decide +kernel)
private theorem e211 : Fits 39 [10,2,3,7,8,4,3,2] :=
  fork e195 e195 (by decide +kernel)
private theorem e212 : Fits 39 [10,2,3,7,8,4,3,1] :=
  fork e196 e196 (by decide +kernel)
private theorem e213 : Fits 38 [9,12,9,16,1,3,8] :=
  fork e199 e199 (by decide +kernel)
private theorem e214 : Fits 38 [9,12,9,16,1,3,7] :=
  fork e200 e200 (by decide +kernel)
private theorem e215 : Fits 38 [9,12,9,16,1,3,6,15] :=
  fork e205 e205 (by decide +kernel)
private theorem e216 : Fits 38 [9,12,9,16,1,3,6,14] :=
  fork e206 e206 (by decide +kernel)
private theorem e217 : Fits 38 [9,12,9,16,1,3,6,13] :=
  fork e207 e207 (by decide +kernel)
private theorem e218 : Fits 38 [9,12,9,16,1,3,6,12] :=
  fork e208 e208 (by decide +kernel)
private theorem e219 : Fits 38 [9,12,9,16,1,3,6,11] :=
  fork e209 e209 (by decide +kernel)
private theorem e220 : Fits 38 [9,12,9,16,1,3,6,10] :=
  fork e210 e210 (by decide +kernel)
private theorem e221 : Fits 38 [9,12,9,16,1,3,6,9] :=
  fork e202 e201 (by decide +kernel)
private theorem e222 : Fits 38 [9,12,9,16,1,3,6,8] :=
  fork e203 e203 (by decide +kernel)
private theorem e223 : Fits 38 [9,12,9,16,1,3,6,7] :=
  fork e204 e204 (by decide +kernel)
private theorem e224 : Fits 38 [9,12,9,16,1,3,6,6] :=
  fork e205 e205 (by decide +kernel)
private theorem e225 : Fits 38 [9,12,9,16,1,3,0,11] :=
  fork e211 e211 (by decide +kernel)
private theorem e226 : Fits 38 [9,12,9,16,1,3,0,10] :=
  fork e212 e212 (by decide +kernel)
private theorem e227 : Fits 37 [18,3,6,9,11,10,9,1] :=
  fork e225 e225 (by decide +kernel)
private theorem e228 : Fits 37 [18,3,6,9,11,10,9,0] :=
  fork e226 e226 (by decide +kernel)
private theorem e229 : Fits 37 [18,3,6,9,11,10,7] :=
  fork e213 e213 (by decide +kernel)
private theorem e230 : Fits 37 [18,3,6,9,11,10,6] :=
  fork e214 e214 (by decide +kernel)
private theorem e231 : Fits 37 [18,3,6,9,11,10,5,17] :=
  fork e217 e217 (by decide +kernel)
private theorem e232 : Fits 37 [18,3,6,9,11,10,5,16] :=
  fork e218 e218 (by decide +kernel)
private theorem e233 : Fits 37 [18,3,6,9,11,10,5,15] :=
  fork e219 e219 (by decide +kernel)
private theorem e234 : Fits 37 [18,3,6,9,11,10,5,14] :=
  fork e220 e220 (by decide +kernel)
private theorem e235 : Fits 37 [18,3,6,9,11,10,5,13] :=
  fork e221 e221 (by decide +kernel)
private theorem e236 : Fits 37 [18,3,6,9,11,10,5,12] :=
  fork e222 e222 (by decide +kernel)
private theorem e237 : Fits 37 [18,3,6,9,11,10,5,11] :=
  fork e223 e223 (by decide +kernel)
private theorem e238 : Fits 37 [18,3,6,9,11,10,5,10] :=
  fork e224 e224 (by decide +kernel)
private theorem e239 : Fits 37 [18,3,6,9,11,10,5,9] :=
  fork e216 e215 (by decide +kernel)
private theorem e240 : Fits 37 [18,3,6,9,11,10,5,8] :=
  fork e217 e217 (by decide +kernel)
private theorem e241 : Fits 37 [18,3,6,9,11,10,5,7] :=
  fork e218 e218 (by decide +kernel)
private theorem e242 : Fits 37 [18,3,6,9,11,10,5,6] :=
  fork e219 e219 (by decide +kernel)
private theorem e243 : Fits 37 [18,3,6,9,11,10,5,5] :=
  fork e220 e220 (by decide +kernel)
private theorem e244 : Fits 37 [18,3,6,9,11,10,5,4] :=
  fork e221 e221 (by decide +kernel)
private theorem e245 : Fits 37 [18,3,6,9,11,10,5,3] :=
  fork e222 e222 (by decide +kernel)
private theorem e246 : Fits 37 [18,3,6,9,11,10,5,2] :=
  fork e223 e223 (by decide +kernel)
private theorem e247 : Fits 36 [9,1,13,9,5,5,4,10] :=
  fork e228 e227 (by decide +kernel)
private theorem e248 : Fits 36 [9,1,13,9,5,5,3] :=
  fork e230 e229 (by decide +kernel)
private theorem e249 : Fits 36 [9,1,13,9,5,5,2,18] :=
  fork e232 e231 (by decide +kernel)
private theorem e250 : Fits 36 [9,1,13,9,5,5,2,17] :=
  fork e234 e233 (by decide +kernel)
private theorem e251 : Fits 36 [9,1,13,9,5,5,2,16] :=
  fork e236 e235 (by decide +kernel)
private theorem e252 : Fits 36 [9,1,13,9,5,5,2,15] :=
  fork e238 e237 (by decide +kernel)
private theorem e253 : Fits 36 [9,1,13,9,5,5,2,14] :=
  fork e240 e239 (by decide +kernel)
private theorem e254 : Fits 36 [9,1,13,9,5,5,2,13] :=
  fork e242 e241 (by decide +kernel)
private theorem e255 : Fits 36 [9,1,13,9,5,5,2,12] :=
  fork e244 e243 (by decide +kernel)
private theorem e256 : Fits 36 [9,1,13,9,5,5,2,11] :=
  fork e246 e245 (by decide +kernel)
private theorem e257 : Fits 36 [9,1,13,9,5,5,2,9,18] :=
  fork e239 e239 (by decide +kernel)
private theorem e258 : Fits 36 [9,1,13,9,5,5,2,9,17] :=
  fork e239 e239 (by decide +kernel)
private theorem e259 : Fits 35 [4,10,16,9,2,2,12,4,10] :=
  fork e247 e247 (by decide +kernel)
private theorem e260 : Fits 35 [4,10,16,9,2,2,12,4,9,17] :=
  fork e247 e247 (by decide +kernel)
private theorem e261 : Fits 35 [4,10,16,9,2,2,12,4,9,16] :=
  fork e247 e247 (by decide +kernel)
private theorem e262 : Fits 35 [4,10,16,9,2,2,12,4,9,15] :=
  fork e247 e247 (by decide +kernel)
private theorem e263 : Fits 35 [4,10,16,9,2,2,12,4,9,14] :=
  fork e247 e247 (by decide +kernel)
private theorem e264 : Fits 35 [4,10,16,9,2,2,12,4,9,13] :=
  fork e247 e247 (by decide +kernel)
private theorem e265 : Fits 35 [4,10,16,9,2,2,12,4,9,12] :=
  fork e247 e247 (by decide +kernel)
private theorem e266 : Fits 35 [4,10,16,9,2,2,11,11] :=
  fork e248 e248 (by decide +kernel)
private theorem e267 : Fits 35 [4,10,16,9,2,2,11,10] :=
  fork e248 e248 (by decide +kernel)
private theorem e268 : Fits 35 [4,10,16,9,2,2,11,9,8] :=
  fork e258 e257 (by decide +kernel)
private theorem e269 : Fits 35 [4,10,16,9,2,2,11,8] :=
  fork e250 e249 (by decide +kernel)
private theorem e270 : Fits 35 [4,10,16,9,2,2,11,7] :=
  fork e252 e251 (by decide +kernel)
private theorem e271 : Fits 35 [4,10,16,9,2,2,11,6] :=
  fork e254 e253 (by decide +kernel)
private theorem e272 : Fits 35 [4,10,16,9,2,2,11,5] :=
  fork e256 e255 (by decide +kernel)
private theorem e273 : Fits 34 [13,6,9,9,12,9,2,11,8] :=
  fork e259 e259 (by decide +kernel)
private theorem e274 : Fits 34 [13,6,9,9,12,9,2,11,7,17] :=
  fork e262 e262 (by decide +kernel)
private theorem e275 : Fits 34 [13,6,9,9,12,9,2,11,7,16] :=
  fork e263 e263 (by decide +kernel)
private theorem e276 : Fits 34 [13,6,9,9,12,9,2,11,7,15] :=
  fork e264 e264 (by decide +kernel)
private theorem e277 : Fits 34 [13,6,9,9,12,9,2,11,7,14] :=
  fork e265 e265 (by decide +kernel)
private theorem e278 : Fits 34 [13,6,9,9,12,9,2,11,7,9] :=
  fork e261 e260 (by decide +kernel)
private theorem e279 : Fits 34 [13,6,9,9,12,9,1,16] :=
  fork e269 e269 (by decide +kernel)
private theorem e280 : Fits 34 [13,6,9,9,12,9,1,15] :=
  fork e270 e270 (by decide +kernel)
private theorem e281 : Fits 34 [13,6,9,9,12,9,1,14] :=
  fork e271 e271 (by decide +kernel)
private theorem e282 : Fits 34 [13,6,9,9,12,9,1,13] :=
  fork e272 e272 (by decide +kernel)
private theorem e283 : Fits 34 [13,6,9,9,12,9,1,9] :=
  fork e267 e266 (by decide +kernel)
private theorem e284 : Fits 34 [13,6,9,9,12,9,1,8,0] :=
  fork e268 e268 (by decide +kernel)
private theorem e285 : Fits 34 [13,6,9,9,12,9,1,7] :=
  fork e269 e269 (by decide +kernel)
private theorem e286 : Fits 34 [13,6,9,9,12,9,1,6] :=
  fork e270 e270 (by decide +kernel)
private theorem e287 : Fits 34 [13,6,9,9,12,9,1,5] :=
  fork e271 e271 (by decide +kernel)
private theorem e288 : Fits 33 [6,13,9,9,5,9,11,5,4,4] :=
  fork e273 e273 (by decide +kernel)
private theorem e289 : Fits 33 [6,13,9,9,5,9,11,5,4,3] :=
  fork e273 e273 (by decide +kernel)
private theorem e290 : Fits 33 [6,13,9,9,5,9,11,5,4,2] :=
  fork e273 e273 (by decide +kernel)
private theorem e291 : Fits 33 [6,13,9,9,5,9,11,5,4,1] :=
  fork e273 e273 (by decide +kernel)
private theorem e292 : Fits 33 [6,13,9,9,5,9,11,5,4,0] :=
  fork e273 e273 (by decide +kernel)
private theorem e293 : Fits 33 [6,13,9,9,5,9,11,5,3,18] :=
  fork e275 e274 (by decide +kernel)
private theorem e294 : Fits 33 [6,13,9,9,5,9,11,5,3,17] :=
  fork e277 e276 (by decide +kernel)
private theorem e295 : Fits 33 [6,13,9,9,5,9,11,5,3,9,18] :=
  fork e278 e278 (by decide +kernel)
private theorem e296 : Fits 33 [6,13,9,9,5,9,11,5,3,9,17] :=
  fork e278 e278 (by decide +kernel)
private theorem e297 : Fits 33 [6,13,9,9,5,9,11,5,3,9,16] :=
  fork e278 e278 (by decide +kernel)
private theorem e298 : Fits 33 [6,13,9,9,5,9,11,5,3,9,15] :=
  fork e278 e278 (by decide +kernel)
private theorem e299 : Fits 33 [6,13,9,9,5,9,11,5,3,9,14] :=
  fork e278 e278 (by decide +kernel)
private theorem e300 : Fits 33 [6,13,9,9,5,9,11,5,3,9,13] :=
  fork e278 e278 (by decide +kernel)
private theorem e301 : Fits 33 [6,13,9,9,5,9,11,5,3,9,12] :=
  fork e278 e278 (by decide +kernel)
private theorem e302 : Fits 33 [6,13,9,9,5,9,11,5,3,9,11] :=
  fork e278 e278 (by decide +kernel)
private theorem e303 : Fits 33 [6,13,9,9,5,9,10,17] :=
  fork e280 e279 (by decide +kernel)
private theorem e304 : Fits 33 [6,13,9,9,5,9,10,16] :=
  fork e282 e281 (by decide +kernel)
private theorem e305 : Fits 33 [6,13,9,9,5,9,10,14,5] :=
  fork e283 e283 (by decide +kernel)
private theorem e306 : Fits 33 [6,13,9,9,5,9,10,14,4] :=
  fork e283 e283 (by decide +kernel)
private theorem e307 : Fits 33 [6,13,9,9,5,9,10,14,3] :=
  fork e283 e283 (by decide +kernel)
private theorem e308 : Fits 33 [6,13,9,9,5,9,10,14,2] :=
  fork e283 e283 (by decide +kernel)
private theorem e309 : Fits 33 [6,13,9,9,5,9,10,13,9] :=
  fork e285 e284 (by decide +kernel)
private theorem e310 : Fits 33 [6,13,9,9,5,9,10,12] :=
  fork e287 e286 (by decide +kernel)
private theorem e311 : Fits 32 [3,6,9,14,12,4,5,12,11,11] :=
  fork e289 e288 (by decide +kernel)
private theorem e312 : Fits 32 [3,6,9,14,12,4,5,12,11,10] :=
  fork e291 e290 (by decide +kernel)
private theorem e313 : Fits 32 [3,6,9,14,12,4,5,12,11,9,15] :=
  fork e292 e292 (by decide +kernel)
private theorem e314 : Fits 32 [3,6,9,14,12,4,5,12,11,9,14] :=
  fork e292 e292 (by decide +kernel)
private theorem e315 : Fits 32 [3,6,9,14,12,4,5,12,11,9,8] :=
  fork e296 e295 (by decide +kernel)
private theorem e316 : Fits 32 [3,6,9,14,12,4,5,12,11,9,7] :=
  fork e298 e297 (by decide +kernel)
private theorem e317 : Fits 32 [3,6,9,14,12,4,5,12,11,9,6] :=
  fork e300 e299 (by decide +kernel)
private theorem e318 : Fits 32 [3,6,9,14,12,4,5,12,11,9,5] :=
  fork e302 e301 (by decide +kernel)
private theorem e319 : Fits 32 [3,6,9,14,12,4,5,12,11,8] :=
  fork e294 e293 (by decide +kernel)
private theorem e320 : Fits 32 [3,6,9,14,12,4,5,8] :=
  fork e304 e303 (by decide +kernel)
private theorem e321 : Fits 32 [3,6,9,14,12,4,5,7,2] :=
  fork e306 e305 (by decide +kernel)
private theorem e322 : Fits 32 [3,6,9,14,12,4,5,7,1] :=
  fork e308 e307 (by decide +kernel)
private theorem e323 : Fits 32 [3,6,9,14,12,4,5,6,9] :=
  fork e310 e309 (by decide +kernel)
private theorem e324 : Fits 32 [3,6,9,14,12,4,5,6,8] :=
  fork e310 e310 (by decide +kernel)
private theorem e325 : Fits 32 [3,6,9,14,12,4,5,6,7] :=
  fork e310 e310 (by decide +kernel)
private theorem e326 : Fits 32 [3,6,9,14,12,4,5,6,6] :=
  fork e310 e310 (by decide +kernel)
private theorem e327 : Fits 32 [3,6,9,14,12,4,5,6,5] :=
  fork e310 e310 (by decide +kernel)
private theorem e328 : Fits 32 [3,6,9,14,12,4,5,6,4] :=
  fork e310 e310 (by decide +kernel)
private theorem e329 : Fits 32 [3,6,9,14,12,4,5,6,3] :=
  fork e310 e310 (by decide +kernel)
private theorem e330 : Fits 32 [3,6,9,14,12,4,5,6,2] :=
  fork e310 e310 (by decide +kernel)
private theorem e331 : Fits 32 [3,6,9,14,12,4,5,6,1] :=
  fork e310 e310 (by decide +kernel)
private theorem e332 : Fits 32 [3,6,9,14,12,4,5,6,0] :=
  fork e310 e310 (by decide +kernel)
private theorem e333 : Fits 31 [12,12,6,8,13,9,14,12] :=
  fork e320 e320 (by decide +kernel)
private theorem e334 : Fits 31 [12,12,6,8,13,9,14,11,9] :=
  fork e322 e321 (by decide +kernel)
private theorem e335 : Fits 31 [12,12,6,8,13,9,14,10,16] :=
  fork e324 e324 (by decide +kernel)
private theorem e336 : Fits 31 [12,12,6,8,13,9,14,10,15] :=
  fork e325 e325 (by decide +kernel)
private theorem e337 : Fits 31 [12,12,6,8,13,9,14,10,14] :=
  fork e326 e326 (by decide +kernel)
private theorem e338 : Fits 31 [12,12,6,8,13,9,14,10,13] :=
  fork e327 e327 (by decide +kernel)
private theorem e339 : Fits 31 [12,12,6,8,13,9,14,10,12] :=
  fork e328 e328 (by decide +kernel)
private theorem e340 : Fits 31 [12,12,6,8,13,9,14,10,11] :=
  fork e329 e329 (by decide +kernel)
private theorem e341 : Fits 31 [12,12,6,8,13,9,14,10,10] :=
  fork e330 e330 (by decide +kernel)
private theorem e342 : Fits 31 [12,12,6,8,13,9,14,10,9] :=
  fork e332 e331 (by decide +kernel)
private theorem e343 : Fits 31 [12,12,6,8,13,9,14,10,8] :=
  fork e323 e323 (by decide +kernel)
private theorem e344 : Fits 31 [12,12,6,8,13,9,14,10,7] :=
  fork e324 e324 (by decide +kernel)
private theorem e345 : Fits 31 [12,12,6,8,13,9,14,10,6] :=
  fork e325 e325 (by decide +kernel)
private theorem e346 : Fits 31 [12,12,6,8,13,9,14,10,5] :=
  fork e326 e326 (by decide +kernel)
private theorem e347 : Fits 31 [12,12,6,8,13,9,14,10,4] :=
  fork e327 e327 (by decide +kernel)
private theorem e348 : Fits 31 [12,12,6,8,13,9,14,10,3] :=
  fork e328 e328 (by decide +kernel)
private theorem e349 : Fits 31 [12,12,6,8,13,9,14,7,13,7] :=
  fork e311 e311 (by decide +kernel)
private theorem e350 : Fits 31 [12,12,6,8,13,9,14,7,13,6] :=
  fork e312 e312 (by decide +kernel)
private theorem e351 : Fits 31 [12,12,6,8,13,9,14,7,13,5,9] :=
  fork e314 e313 (by decide +kernel)
private theorem e352 : Fits 31 [12,12,6,8,13,9,14,7,13,5,3] :=
  fork e315 e315 (by decide +kernel)
private theorem e353 : Fits 31 [12,12,6,8,13,9,14,7,13,5,2] :=
  fork e316 e316 (by decide +kernel)
private theorem e354 : Fits 31 [12,12,6,8,13,9,14,7,13,5,1] :=
  fork e317 e317 (by decide +kernel)
private theorem e355 : Fits 31 [12,12,6,8,13,9,14,7,13,5,0] :=
  fork e318 e318 (by decide +kernel)
private theorem e356 : Fits 31 [12,12,6,8,13,9,14,7,13,4] :=
  fork e319 e319 (by decide +kernel)
private theorem e357 : Fits 30 [6,6,3,4,6,14,16,15,14] :=
  fork e333 e333 (by decide +kernel)
private theorem e358 : Fits 30 [6,6,3,4,6,14,16,15,13] :=
  fork e333 e333 (by decide +kernel)
private theorem e359 : Fits 30 [6,6,3,4,6,14,16,15,12] :=
  fork e333 e333 (by decide +kernel)
private theorem e360 : Fits 30 [6,6,3,4,6,14,16,15,11] :=
  fork e333 e333 (by decide +kernel)
private theorem e361 : Fits 30 [6,6,3,4,6,14,16,15,10] :=
  fork e333 e333 (by decide +kernel)
private theorem e362 : Fits 30 [6,6,3,4,6,14,16,15,9] :=
  fork e334 e333 (by decide +kernel)
private theorem e363 : Fits 30 [6,6,3,4,6,14,16,14,17] :=
  fork e336 e335 (by decide +kernel)
private theorem e364 : Fits 30 [6,6,3,4,6,14,16,14,16] :=
  fork e338 e337 (by decide +kernel)
private theorem e365 : Fits 30 [6,6,3,4,6,14,16,14,15] :=
  fork e340 e339 (by decide +kernel)
private theorem e366 : Fits 30 [6,6,3,4,6,14,16,14,14] :=
  fork e342 e341 (by decide +kernel)
private theorem e367 : Fits 30 [6,6,3,4,6,14,16,14,13] :=
  fork e344 e343 (by decide +kernel)
private theorem e368 : Fits 30 [6,6,3,4,6,14,16,14,12] :=
  fork e346 e345 (by decide +kernel)
private theorem e369 : Fits 30 [6,6,3,4,6,14,16,14,11] :=
  fork e348 e347 (by decide +kernel)
private theorem e370 : Fits 30 [6,6,3,4,6,14,16,13,6,3] :=
  fork e350 e349 (by decide +kernel)
private theorem e371 : Fits 30 [6,6,3,4,6,14,16,13,6,2,11] :=
  fork e353 e352 (by decide +kernel)
private theorem e372 : Fits 30 [6,6,3,4,6,14,16,13,6,2,10] :=
  fork e355 e354 (by decide +kernel)
private theorem e373 : Fits 30 [6,6,3,4,6,14,16,13,6,2,9] :=
  fork e356 e351 (by decide +kernel)
private theorem e374 : Fits 30 [6,6,3,4,6,14,16,13,6,2,8] :=
  fork e356 e356 (by decide +kernel)
private theorem e375 : Fits 30 [6,6,3,4,6,14,16,13,6,2,7] :=
  fork e356 e356 (by decide +kernel)
private theorem e376 : Fits 30 [6,6,3,4,6,14,16,13,6,2,6] :=
  fork e356 e356 (by decide +kernel)
private theorem e377 : Fits 30 [6,6,3,4,6,14,16,13,6,2,5] :=
  fork e356 e356 (by decide +kernel)
private theorem e378 : Fits 30 [6,6,3,4,6,14,16,13,6,2,4] :=
  fork e356 e356 (by decide +kernel)
private theorem e379 : Fits 30 [6,6,3,4,6,14,16,13,6,2,3] :=
  fork e356 e356 (by decide +kernel)
private theorem e380 : Fits 30 [6,6,3,4,6,14,16,13,6,2,2] :=
  fork e356 e356 (by decide +kernel)
private theorem e381 : Fits 30 [6,6,3,4,6,14,16,13,6,2,1] :=
  fork e356 e356 (by decide +kernel)
private theorem e382 : Fits 29 [15,0,12,1,5,18,7,15,9,12] :=
  fork e370 e370 (by decide +kernel)
private theorem e383 : Fits 29 [15,0,12,1,5,18,7,15,9,11,18] :=
  fork e371 e371 (by decide +kernel)
private theorem e384 : Fits 29 [15,0,12,1,5,18,7,15,9,11,17] :=
  fork e372 e372 (by decide +kernel)
private theorem e385 : Fits 29 [15,0,12,1,5,18,7,15,9,11,16] :=
  fork e373 e373 (by decide +kernel)
private theorem e386 : Fits 29 [15,0,12,1,5,18,7,15,9,11,15] :=
  fork e374 e374 (by decide +kernel)
private theorem e387 : Fits 29 [15,0,12,1,5,18,7,15,9,11,14] :=
  fork e375 e375 (by decide +kernel)
private theorem e388 : Fits 29 [15,0,12,1,5,18,7,15,9,11,13] :=
  fork e376 e376 (by decide +kernel)
private theorem e389 : Fits 29 [15,0,12,1,5,18,7,15,9,11,12] :=
  fork e377 e377 (by decide +kernel)
private theorem e390 : Fits 29 [15,0,12,1,5,18,7,15,9,11,11] :=
  fork e378 e378 (by decide +kernel)
private theorem e391 : Fits 29 [15,0,12,1,5,18,7,15,9,11,10] :=
  fork e379 e379 (by decide +kernel)
private theorem e392 : Fits 29 [15,0,12,1,5,18,7,15,9,11,9] :=
  fork e381 e380 (by decide +kernel)
private theorem e393 : Fits 29 [15,0,12,1,5,18,7,15,9,11,8] :=
  fork e372 e372 (by decide +kernel)
private theorem e394 : Fits 29 [15,0,12,1,5,18,7,15,9,11,7] :=
  fork e373 e373 (by decide +kernel)
private theorem e395 : Fits 29 [15,0,12,1,5,18,7,15,9,11,6] :=
  fork e374 e374 (by decide +kernel)
private theorem e396 : Fits 29 [15,0,12,1,5,18,7,8,6] :=
  fork e357 e357 (by decide +kernel)
private theorem e397 : Fits 29 [15,0,12,1,5,18,7,8,5] :=
  fork e358 e358 (by decide +kernel)
private theorem e398 : Fits 29 [15,0,12,1,5,18,7,8,4] :=
  fork e359 e359 (by decide +kernel)
private theorem e399 : Fits 29 [15,0,12,1,5,18,7,8,3] :=
  fork e360 e360 (by decide +kernel)
private theorem e400 : Fits 29 [15,0,12,1,5,18,7,8,2] :=
  fork e361 e361 (by decide +kernel)
private theorem e401 : Fits 29 [15,0,12,1,5,18,7,8,1] :=
  fork e362 e362 (by decide +kernel)
private theorem e402 : Fits 29 [15,0,12,1,5,18,7,7,18] :=
  fork e364 e364 (by decide +kernel)
private theorem e403 : Fits 29 [15,0,12,1,5,18,7,7,17] :=
  fork e365 e365 (by decide +kernel)
private theorem e404 : Fits 29 [15,0,12,1,5,18,7,7,16] :=
  fork e366 e366 (by decide +kernel)
private theorem e405 : Fits 29 [15,0,12,1,5,18,7,7,15] :=
  fork e367 e367 (by decide +kernel)
private theorem e406 : Fits 29 [15,0,12,1,5,18,7,7,14] :=
  fork e368 e368 (by decide +kernel)
private theorem e407 : Fits 29 [15,0,12,1,5,18,7,7,13] :=
  fork e369 e369 (by decide +kernel)
private theorem e408 : Fits 29 [15,0,12,1,5,18,7,7,9] :=
  fork e364 e363 (by decide +kernel)
private theorem e409 : Fits 29 [15,0,12,1,5,18,7,7,8] :=
  fork e365 e365 (by decide +kernel)
private theorem e410 : Fits 29 [15,0,12,1,5,18,7,7,7] :=
  fork e366 e366 (by decide +kernel)
private theorem e411 : Fits 28 [7,10,5,10,12,8,13,17,9,5,12] :=
  fork e382 e382 (by decide +kernel)
private theorem e412 : Fits 28 [7,10,5,10,12,8,13,17,9,5,11] :=
  fork e382 e382 (by decide +kernel)
private theorem e413 : Fits 28 [7,10,5,10,12,8,13,17,9,5,10] :=
  fork e382 e382 (by decide +kernel)
private theorem e414 : Fits 28 [7,10,5,10,12,8,13,17,9,5,9] :=
  fork e383 e382 (by decide +kernel)
private theorem e415 : Fits 28 [7,10,5,10,12,8,13,17,9,5,8] :=
  fork e385 e384 (by decide +kernel)
private theorem e416 : Fits 28 [7,10,5,10,12,8,13,17,9,5,7] :=
  fork e387 e386 (by decide +kernel)
private theorem e417 : Fits 28 [7,10,5,10,12,8,13,17,9,5,6] :=
  fork e389 e388 (by decide +kernel)
private theorem e418 : Fits 28 [7,10,5,10,12,8,13,17,9,5,5] :=
  fork e391 e390 (by decide +kernel)
private theorem e419 : Fits 28 [7,10,5,10,12,8,13,17,9,5,4] :=
  fork e393 e392 (by decide +kernel)
private theorem e420 : Fits 28 [7,10,5,10,12,8,13,17,9,5,3] :=
  fork e395 e394 (by decide +kernel)
private theorem e421 : Fits 28 [7,10,5,10,12,8,13,13,12] :=
  fork e397 e396 (by decide +kernel)
private theorem e422 : Fits 28 [7,10,5,10,12,8,13,13,11] :=
  fork e399 e398 (by decide +kernel)
private theorem e423 : Fits 28 [7,10,5,10,12,8,13,13,10] :=
  fork e401 e400 (by decide +kernel)
private theorem e424 : Fits 28 [7,10,5,10,12,8,13,13,9,5] :=
  fork e408 e408 (by decide +kernel)
private theorem e425 : Fits 28 [7,10,5,10,12,8,13,13,8] :=
  fork e403 e402 (by decide +kernel)
private theorem e426 : Fits 28 [7,10,5,10,12,8,13,13,7] :=
  fork e405 e404 (by decide +kernel)
private theorem e427 : Fits 28 [7,10,5,10,12,8,13,13,6] :=
  fork e407 e406 (by decide +kernel)
private theorem e428 : Fits 28 [7,10,5,10,12,8,13,13,3] :=
  fork e410 e409 (by decide +kernel)
private theorem e429 : Fits 27 [16,12,2,8,4,4,18,13,13] :=
  fork e425 e425 (by decide +kernel)
private theorem e430 : Fits 27 [16,12,2,8,4,4,18,13,12] :=
  fork e426 e426 (by decide +kernel)
private theorem e431 : Fits 27 [16,12,2,8,4,4,18,13,9,6] :=
  fork e428 e428 (by decide +kernel)
private theorem e432 : Fits 27 [16,12,2,8,4,4,18,13,9,5] :=
  fork e428 e428 (by decide +kernel)
private theorem e433 : Fits 27 [16,12,2,8,4,4,18,13,9,4] :=
  fork e428 e428 (by decide +kernel)
private theorem e434 : Fits 27 [16,12,2,8,4,4,18,13,9,3] :=
  fork e428 e428 (by decide +kernel)
private theorem e435 : Fits 27 [16,12,2,8,4,4,18,13,9,2] :=
  fork e428 e428 (by decide +kernel)
private theorem e436 : Fits 27 [16,12,2,8,4,4,18,13,9,1] :=
  fork e428 e428 (by decide +kernel)
private theorem e437 : Fits 27 [16,12,2,8,4,4,18,13,9,0] :=
  fork e428 e428 (by decide +kernel)
private theorem e438 : Fits 27 [16,12,2,8,4,4,18,13,8] :=
  fork e421 e421 (by decide +kernel)
private theorem e439 : Fits 27 [16,12,2,8,4,4,18,13,7] :=
  fork e422 e422 (by decide +kernel)
private theorem e440 : Fits 27 [16,12,2,8,4,4,18,13,6] :=
  fork e423 e423 (by decide +kernel)
private theorem e441 : Fits 27 [16,12,2,8,4,4,18,13,5,0] :=
  fork e424 e424 (by decide +kernel)
private theorem e442 : Fits 27 [16,12,2,8,4,4,18,13,4] :=
  fork e425 e425 (by decide +kernel)
private theorem e443 : Fits 27 [16,12,2,8,4,4,18,13,3] :=
  fork e426 e426 (by decide +kernel)
private theorem e444 : Fits 27 [16,12,2,8,4,4,18,13,2] :=
  fork e427 e427 (by decide +kernel)
private theorem e445 : Fits 27 [16,12,2,8,4,4,18,8,1,13,16] :=
  fork e412 e412 (by decide +kernel)
private theorem e446 : Fits 27 [16,12,2,8,4,4,18,8,1,13,15] :=
  fork e413 e413 (by decide +kernel)
private theorem e447 : Fits 27 [16,12,2,8,4,4,18,8,1,13,14] :=
  fork e414 e414 (by decide +kernel)
private theorem e448 : Fits 27 [16,12,2,8,4,4,18,8,1,13,13] :=
  fork e415 e415 (by decide +kernel)
private theorem e449 : Fits 27 [16,12,2,8,4,4,18,8,1,13,12] :=
  fork e416 e416 (by decide +kernel)
private theorem e450 : Fits 27 [16,12,2,8,4,4,18,8,1,13,11] :=
  fork e417 e417 (by decide +kernel)
private theorem e451 : Fits 27 [16,12,2,8,4,4,18,8,1,13,10] :=
  fork e418 e418 (by decide +kernel)
private theorem e452 : Fits 27 [16,12,2,8,4,4,18,8,1,13,9] :=
  fork e420 e419 (by decide +kernel)
private theorem e453 : Fits 27 [16,12,2,8,4,4,18,8,1,13,8] :=
  fork e411 e411 (by decide +kernel)
private theorem e454 : Fits 27 [16,12,2,8,4,4,18,8,1,13,7] :=
  fork e412 e412 (by decide +kernel)
private theorem e455 : Fits 27 [16,12,2,8,4,4,18,8,1,13,6] :=
  fork e413 e413 (by decide +kernel)
private theorem e456 : Fits 27 [16,12,2,8,4,4,18,8,1,13,5] :=
  fork e414 e414 (by decide +kernel)
private theorem e457 : Fits 27 [16,12,2,8,4,4,18,8,1,13,4] :=
  fork e415 e415 (by decide +kernel)
private theorem e458 : Fits 27 [16,12,2,8,4,4,18,8,1,13,3] :=
  fork e416 e416 (by decide +kernel)
private theorem e459 : Fits 27 [16,12,2,8,4,4,18,8,1,13,2] :=
  fork e417 e417 (by decide +kernel)
private theorem e460 : Fits 27 [16,12,2,8,4,4,18,8,1,13,1] :=
  fork e418 e418 (by decide +kernel)
private theorem e461 : Fits 27 [16,12,2,8,4,4,18,8,1,13,0] :=
  fork e419 e419 (by decide +kernel)
private theorem e462 : Fits 26 [8,6,1,4,2,2,9,6,16] :=
  fork e430 e429 (by decide +kernel)
private theorem e463 : Fits 26 [8,6,1,4,2,2,9,6,14,12] :=
  fork e432 e431 (by decide +kernel)
private theorem e464 : Fits 26 [8,6,1,4,2,2,9,6,14,11] :=
  fork e434 e433 (by decide +kernel)
private theorem e465 : Fits 26 [8,6,1,4,2,2,9,6,14,10] :=
  fork e436 e435 (by decide +kernel)
private theorem e466 : Fits 26 [8,6,1,4,2,2,9,6,14,9] :=
  fork e438 e437 (by decide +kernel)
private theorem e467 : Fits 26 [8,6,1,4,2,2,9,6,14,8] :=
  fork e438 e438 (by decide +kernel)
private theorem e468 : Fits 26 [8,6,1,4,2,2,9,6,14,7] :=
  fork e438 e438 (by decide +kernel)
private theorem e469 : Fits 26 [8,6,1,4,2,2,9,6,14,6] :=
  fork e438 e438 (by decide +kernel)
private theorem e470 : Fits 26 [8,6,1,4,2,2,9,6,14,5] :=
  fork e438 e438 (by decide +kernel)
private theorem e471 : Fits 26 [8,6,1,4,2,2,9,6,13] :=
  fork e440 e439 (by decide +kernel)
private theorem e472 : Fits 26 [8,6,1,4,2,2,9,6,12,9] :=
  fork e442 e441 (by decide +kernel)
private theorem e473 : Fits 26 [8,6,1,4,2,2,9,6,11] :=
  fork e444 e443 (by decide +kernel)
private theorem e474 : Fits 26 [8,6,1,4,2,2,9,4,0,16,17] :=
  fork e446 e445 (by decide +kernel)
private theorem e475 : Fits 26 [8,6,1,4,2,2,9,4,0,16,16] :=
  fork e448 e447 (by decide +kernel)
private theorem e476 : Fits 26 [8,6,1,4,2,2,9,4,0,16,15] :=
  fork e450 e449 (by decide +kernel)
private theorem e477 : Fits 26 [8,6,1,4,2,2,9,4,0,16,14] :=
  fork e452 e451 (by decide +kernel)
private theorem e478 : Fits 26 [8,6,1,4,2,2,9,4,0,16,13] :=
  fork e454 e453 (by decide +kernel)
private theorem e479 : Fits 26 [8,6,1,4,2,2,9,4,0,16,12] :=
  fork e456 e455 (by decide +kernel)
private theorem e480 : Fits 26 [8,6,1,4,2,2,9,4,0,16,11] :=
  fork e458 e457 (by decide +kernel)
private theorem e481 : Fits 26 [8,6,1,4,2,2,9,4,0,16,10] :=
  fork e460 e459 (by decide +kernel)
private theorem e482 : Fits 26 [8,6,1,4,2,2,9,4,0,16,9,9,15] :=
  fork e461 e461 (by decide +kernel)
private theorem e483 : Fits 26 [8,6,1,4,2,2,9,4,0,16,9,9,14] :=
  fork e461 e461 (by decide +kernel)
private theorem e484 : Fits 26 [8,6,1,4,2,2,9,4,0,16,9,9,13] :=
  fork e461 e461 (by decide +kernel)
private theorem e485 : Fits 26 [8,6,1,4,2,2,9,4,0,16,9,9,12] :=
  fork e461 e461 (by decide +kernel)
private theorem e486 : Fits 25 [4,3,0,12,0,11,9,2,18,3] :=
  fork e462 e462 (by decide +kernel)
private theorem e487 : Fits 25 [4,3,0,12,0,11,9,2,18,2] :=
  fork e462 e462 (by decide +kernel)
private theorem e488 : Fits 25 [4,3,0,12,0,11,9,2,18,1] :=
  fork e462 e462 (by decide +kernel)
private theorem e489 : Fits 25 [4,3,0,12,0,11,9,2,18,0] :=
  fork e462 e462 (by decide +kernel)
private theorem e490 : Fits 25 [4,3,0,12,0,11,9,2,17,5] :=
  fork e464 e463 (by decide +kernel)
private theorem e491 : Fits 25 [4,3,0,12,0,11,9,2,17,4] :=
  fork e466 e465 (by decide +kernel)
private theorem e492 : Fits 25 [4,3,0,12,0,11,9,2,17,3] :=
  fork e468 e467 (by decide +kernel)
private theorem e493 : Fits 25 [4,3,0,12,0,11,9,2,17,2] :=
  fork e470 e469 (by decide +kernel)
private theorem e494 : Fits 25 [4,3,0,12,0,11,9,2,16,9] :=
  fork e472 e471 (by decide +kernel)
private theorem e495 : Fits 25 [4,3,0,12,0,11,9,2,15,18] :=
  fork e473 e473 (by decide +kernel)
private theorem e496 : Fits 25 [4,3,0,12,0,11,9,2,15,17] :=
  fork e473 e473 (by decide +kernel)
private theorem e497 : Fits 25 [4,3,0,12,0,11,9,2,15,16] :=
  fork e473 e473 (by decide +kernel)
private theorem e498 : Fits 25 [4,3,0,12,0,11,9,2,15,15] :=
  fork e473 e473 (by decide +kernel)
private theorem e499 : Fits 25 [4,3,0,12,0,11,9,2,15,14] :=
  fork e473 e473 (by decide +kernel)
private theorem e500 : Fits 25 [4,3,0,12,0,11,9,2,15,13] :=
  fork e473 e473 (by decide +kernel)
private theorem e501 : Fits 25 [4,3,0,12,0,11,9,2,15,12] :=
  fork e473 e473 (by decide +kernel)
private theorem e502 : Fits 25 [4,3,0,12,0,11,9,2,15,11] :=
  fork e473 e473 (by decide +kernel)
private theorem e503 : Fits 25 [4,3,0,12,0,11,9,2,15,10] :=
  fork e473 e473 (by decide +kernel)
private theorem e504 : Fits 25 [4,3,0,12,0,11,9,1,10,7,18] :=
  fork e475 e474 (by decide +kernel)
private theorem e505 : Fits 25 [4,3,0,12,0,11,9,1,10,7,17] :=
  fork e477 e476 (by decide +kernel)
private theorem e506 : Fits 25 [4,3,0,12,0,11,9,1,10,7,16] :=
  fork e479 e478 (by decide +kernel)
private theorem e507 : Fits 25 [4,3,0,12,0,11,9,1,10,7,15] :=
  fork e481 e480 (by decide +kernel)
private theorem e508 : Fits 25 [4,3,0,12,0,11,9,1,10,7,9,9,17] :=
  fork e483 e482 (by decide +kernel)
private theorem e509 : Fits 25 [4,3,0,12,0,11,9,1,10,7,9,9,16] :=
  fork e485 e484 (by decide +kernel)
private theorem e510 : Fits 24 [2,1,10,5,10,5,4,11,8,11] :=
  fork e487 e486 (by decide +kernel)
private theorem e511 : Fits 24 [2,1,10,5,10,5,4,11,8,10] :=
  fork e489 e488 (by decide +kernel)
private theorem e512 : Fits 24 [2,1,10,5,10,5,4,11,8,2] :=
  fork e491 e490 (by decide +kernel)
private theorem e513 : Fits 24 [2,1,10,5,10,5,4,11,8,1] :=
  fork e493 e492 (by decide +kernel)
private theorem e514 : Fits 24 [2,1,10,5,10,5,4,11,7,9] :=
  fork e495 e494 (by decide +kernel)
private theorem e515 : Fits 24 [2,1,10,5,10,5,4,11,7,8] :=
  fork e497 e496 (by decide +kernel)
private theorem e516 : Fits 24 [2,1,10,5,10,5,4,11,7,7] :=
  fork e499 e498 (by decide +kernel)
private theorem e517 : Fits 24 [2,1,10,5,10,5,4,11,7,6] :=
  fork e501 e500 (by decide +kernel)
private theorem e518 : Fits 24 [2,1,10,5,10,5,4,11,7,5] :=
  fork e503 e502 (by decide +kernel)
private theorem e519 : Fits 24 [2,1,10,5,10,5,4,10,14,13,9,4,8] :=
  fork e509 e508 (by decide +kernel)
private theorem e520 : Fits 24 [2,1,10,5,10,5,4,10,14,13,8] :=
  fork e505 e504 (by decide +kernel)
private theorem e521 : Fits 24 [2,1,10,5,10,5,4,10,14,13,7] :=
  fork e507 e506 (by decide +kernel)
private theorem e522 : Fits 23 [11,9,0,5,5,0,13,16,1,9] :=
  fork e511 e510 (by decide +kernel)
private theorem e523 : Fits 23 [11,9,0,5,5,0,13,16,1,1] :=
  fork e512 e512 (by decide +kernel)
private theorem e524 : Fits 23 [11,9,0,5,5,0,13,16,1,0] :=
  fork e513 e513 (by decide +kernel)
private theorem e525 : Fits 23 [11,9,0,5,5,0,13,16,0,18] :=
  fork e514 e514 (by decide +kernel)
private theorem e526 : Fits 23 [11,9,0,5,5,0,13,16,0,17] :=
  fork e515 e515 (by decide +kernel)
private theorem e527 : Fits 23 [11,9,0,5,5,0,13,16,0,16] :=
  fork e516 e516 (by decide +kernel)
private theorem e528 : Fits 23 [11,9,0,5,5,0,13,16,0,15] :=
  fork e517 e517 (by decide +kernel)
private theorem e529 : Fits 23 [11,9,0,5,5,0,13,16,0,14] :=
  fork e518 e518 (by decide +kernel)
private theorem e530 : Fits 23 [11,9,0,5,5,0,13,15,17,5,12] :=
  fork e520 e520 (by decide +kernel)
private theorem e531 : Fits 23 [11,9,0,5,5,0,13,15,17,5,11] :=
  fork e521 e521 (by decide +kernel)
private theorem e532 : Fits 23 [11,9,0,5,5,0,13,15,17,5,4,0,17] :=
  fork e519 e519 (by decide +kernel)
private theorem e533 : Fits 23 [11,9,0,5,5,0,13,15,17,5,3] :=
  fork e520 e520 (by decide +kernel)
private theorem e534 : Fits 22 [5,9,10,2,2,10,6,8,0,10] :=
  fork e524 e523 (by decide +kernel)
private theorem e535 : Fits 22 [5,9,10,2,2,10,6,8,0,9] :=
  fork e525 e522 (by decide +kernel)
private theorem e536 : Fits 22 [5,9,10,2,2,10,6,8,0,8] :=
  fork e527 e526 (by decide +kernel)
private theorem e537 : Fits 22 [5,9,10,2,2,10,6,8,0,7] :=
  fork e529 e528 (by decide +kernel)
private theorem e538 : Fits 22 [5,9,10,2,2,10,6,7,18,12,5] :=
  fork e531 e530 (by decide +kernel)
private theorem e539 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,10,8,3] :=
  fork e532 e532 (by decide +kernel)
private theorem e540 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,10,8,2] :=
  fork e532 e532 (by decide +kernel)
private theorem e541 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,10,8,1] :=
  fork e532 e532 (by decide +kernel)
private theorem e542 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,10,8,0] :=
  fork e532 e532 (by decide +kernel)
private theorem e543 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,8] :=
  fork e533 e533 (by decide +kernel)
private theorem e544 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,5] :=
  fork e533 e533 (by decide +kernel)
private theorem e545 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,4] :=
  fork e533 e533 (by decide +kernel)
private theorem e546 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,3] :=
  fork e533 e533 (by decide +kernel)
private theorem e547 : Fits 22 [5,9,10,2,2,10,6,7,18,12,1,2] :=
  fork e533 e533 (by decide +kernel)
private theorem e548 : Fits 21 [2,14,14,10,10,14,12,13,9,14] :=
  fork e535 e534 (by decide +kernel)
private theorem e549 : Fits 21 [2,14,14,10,10,14,12,13,9,13] :=
  fork e537 e536 (by decide +kernel)
private theorem e550 : Fits 21 [2,14,14,10,10,14,12,13,8,16,2,9,9,3] :=
  fork e538 e538 (by decide +kernel)
private theorem e551 : Fits 21 [2,14,14,10,10,14,12,13,8,16,2,9,9,2] :=
  fork e538 e538 (by decide +kernel)
private theorem e552 : Fits 21 [2,14,14,10,10,14,12,13,8,16,2,9,9,1] :=
  fork e538 e538 (by decide +kernel)
private theorem e553 : Fits 21 [2,14,14,10,10,14,12,13,8,16,2,9,9,0] :=
  fork e538 e538 (by decide +kernel)
private theorem e554 : Fits 21 [2,14,14,10,10,14,12,13,8,16,2,9,8] :=
  fork e538 e538 (by decide +kernel)
private theorem e555 : Fits 21 [2,14,14,10,10,14,12,13,8,16,2,9,7] :=
  fork e538 e538 (by decide +kernel)
private theorem e556 : Fits 21 [2,14,14,10,10,14,12,13,8,16,2,9,6] :=
  fork e538 e538 (by decide +kernel)
private theorem e557 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,5,4,1] :=
  fork e540 e539 (by decide +kernel)
private theorem e558 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,5,4,0] :=
  fork e542 e541 (by decide +kernel)
private theorem e559 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,4,3] :=
  fork e543 e543 (by decide +kernel)
private theorem e560 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,4,2] :=
  fork e543 e543 (by decide +kernel)
private theorem e561 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,4,1] :=
  fork e543 e543 (by decide +kernel)
private theorem e562 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,4,0] :=
  fork e543 e543 (by decide +kernel)
private theorem e563 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,2] :=
  fork e545 e544 (by decide +kernel)
private theorem e564 : Fits 21 [2,14,14,10,10,14,12,13,8,16,0,1] :=
  fork e547 e546 (by decide +kernel)
private theorem e565 : Fits 20 [1,7,7,5,5,7,6,6,14,16] :=
  fork e549 e548 (by decide +kernel)
private theorem e566 : Fits 20 [1,7,7,5,5,7,6,6,14,7,11,4,4,11] :=
  fork e551 e550 (by decide +kernel)
private theorem e567 : Fits 20 [1,7,7,5,5,7,6,6,14,7,11,4,4,10] :=
  fork e553 e552 (by decide +kernel)
private theorem e568 : Fits 20 [1,7,7,5,5,7,6,6,14,7,11,4,4,2] :=
  fork e554 e554 (by decide +kernel)
private theorem e569 : Fits 20 [1,7,7,5,5,7,6,6,14,7,11,4,4,1] :=
  fork e554 e554 (by decide +kernel)
private theorem e570 : Fits 20 [1,7,7,5,5,7,6,6,14,7,11,4,3] :=
  fork e556 e555 (by decide +kernel)
private theorem e571 : Fits 20 [1,7,7,5,5,7,6,6,14,7,10,2,2,0] :=
  fork e558 e557 (by decide +kernel)
private theorem e572 : Fits 20 [1,7,7,5,5,7,6,6,14,7,10,1,11] :=
  fork e560 e559 (by decide +kernel)
private theorem e573 : Fits 20 [1,7,7,5,5,7,6,6,14,7,10,1,10] :=
  fork e562 e561 (by decide +kernel)
private theorem e574 : Fits 20 [1,7,7,5,5,7,6,6,14,7,10,0] :=
  fork e564 e563 (by decide +kernel)
private theorem e575 : Fits 19 [10,15,1,4,1,15,0,6,17,9,1,3,1,9] :=
  fork e567 e566 (by decide +kernel)
private theorem e576 : Fits 19 [10,15,1,4,1,15,0,6,17,9,1,3,1,1] :=
  fork e568 e568 (by decide +kernel)
private theorem e577 : Fits 19 [10,15,1,4,1,15,0,6,17,9,1,3,1,0] :=
  fork e569 e569 (by decide +kernel)
private theorem e578 : Fits 19 [10,15,1,4,1,15,0,6,17,9,1,3,0] :=
  fork e570 e570 (by decide +kernel)
private theorem e579 : Fits 19 [10,15,1,4,1,15,0,6,17,9,0,2,0,0] :=
  fork e571 e571 (by decide +kernel)
private theorem e580 : Fits 19 [10,15,1,4,1,15,0,6,17,9,0,1,9] :=
  fork e573 e572 (by decide +kernel)
private theorem e581 : Fits 19 [10,15,1,4,1,15,0,6,17,9,0,0] :=
  fork e574 e574 (by decide +kernel)
private theorem e582 : Fits 19 [10,15,1,4,1,15,0,6,17,8] :=
  fork e565 e565 (by decide +kernel)
private theorem e583 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,10] :=
  fork e577 e576 (by decide +kernel)
private theorem e584 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,9] :=
  fork e578 e575 (by decide +kernel)
private theorem e585 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,8] :=
  fork e578 e578 (by decide +kernel)
private theorem e586 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,7] :=
  fork e578 e578 (by decide +kernel)
private theorem e587 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,6] :=
  fork e578 e578 (by decide +kernel)
private theorem e588 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,5] :=
  fork e578 e578 (by decide +kernel)
private theorem e589 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,4] :=
  fork e578 e578 (by decide +kernel)
private theorem e590 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,3] :=
  fork e578 e578 (by decide +kernel)
private theorem e591 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,2] :=
  fork e578 e578 (by decide +kernel)
private theorem e592 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,1] :=
  fork e578 e578 (by decide +kernel)
private theorem e593 : Fits 18 [5,7,10,11,10,7,0,3,8,14,10,1,0,0] :=
  fork e578 e578 (by decide +kernel)
private theorem e594 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,9] :=
  fork e580 e579 (by decide +kernel)
private theorem e595 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,8] :=
  fork e580 e580 (by decide +kernel)
private theorem e596 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,7] :=
  fork e580 e580 (by decide +kernel)
private theorem e597 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,6] :=
  fork e580 e580 (by decide +kernel)
private theorem e598 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,5] :=
  fork e580 e580 (by decide +kernel)
private theorem e599 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,4] :=
  fork e580 e580 (by decide +kernel)
private theorem e600 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,3] :=
  fork e580 e580 (by decide +kernel)
private theorem e601 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,2] :=
  fork e580 e580 (by decide +kernel)
private theorem e602 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,1] :=
  fork e580 e580 (by decide +kernel)
private theorem e603 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,10,9,0] :=
  fork e580 e580 (by decide +kernel)
private theorem e604 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,9] :=
  fork e582 e581 (by decide +kernel)
private theorem e605 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,8] :=
  fork e582 e582 (by decide +kernel)
private theorem e606 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,7] :=
  fork e582 e582 (by decide +kernel)
private theorem e607 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,6] :=
  fork e582 e582 (by decide +kernel)
private theorem e608 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,5] :=
  fork e582 e582 (by decide +kernel)
private theorem e609 : Fits 18 [5,7,10,11,10,7,0,3,8,14,9,4] :=
  fork e582 e582 (by decide +kernel)
private theorem e610 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,12] :=
  fork e590 e590 (by decide +kernel)
private theorem e611 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,11] :=
  fork e591 e591 (by decide +kernel)
private theorem e612 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,10] :=
  fork e592 e592 (by decide +kernel)
private theorem e613 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,9] :=
  fork e584 e583 (by decide +kernel)
private theorem e614 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,8] :=
  fork e585 e585 (by decide +kernel)
private theorem e615 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,7] :=
  fork e586 e586 (by decide +kernel)
private theorem e616 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,6] :=
  fork e587 e587 (by decide +kernel)
private theorem e617 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,5] :=
  fork e588 e588 (by decide +kernel)
private theorem e618 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,4] :=
  fork e589 e589 (by decide +kernel)
private theorem e619 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,3] :=
  fork e590 e590 (by decide +kernel)
private theorem e620 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,2] :=
  fork e591 e591 (by decide +kernel)
private theorem e621 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,1] :=
  fork e592 e592 (by decide +kernel)
private theorem e622 : Fits 17 [14,2,8,12,16,0,0,3,14,18,1,0,0,0] :=
  fork e593 e593 (by decide +kernel)
private theorem e623 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,18] :=
  fork e604 e604 (by decide +kernel)
private theorem e624 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,17] :=
  fork e605 e605 (by decide +kernel)
private theorem e625 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,16] :=
  fork e606 e606 (by decide +kernel)
private theorem e626 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,15] :=
  fork e607 e607 (by decide +kernel)
private theorem e627 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,14] :=
  fork e608 e608 (by decide +kernel)
private theorem e628 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,13] :=
  fork e609 e609 (by decide +kernel)
private theorem e629 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,18] :=
  fork e595 e595 (by decide +kernel)
private theorem e630 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,17] :=
  fork e596 e596 (by decide +kernel)
private theorem e631 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,16] :=
  fork e597 e597 (by decide +kernel)
private theorem e632 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,15] :=
  fork e598 e598 (by decide +kernel)
private theorem e633 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,14] :=
  fork e599 e599 (by decide +kernel)
private theorem e634 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,13] :=
  fork e600 e600 (by decide +kernel)
private theorem e635 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,12] :=
  fork e601 e601 (by decide +kernel)
private theorem e636 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,11] :=
  fork e602 e602 (by decide +kernel)
private theorem e637 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,10] :=
  fork e603 e603 (by decide +kernel)
private theorem e638 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,9] :=
  fork e604 e594 (by decide +kernel)
private theorem e639 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,8] :=
  fork e604 e604 (by decide +kernel)
private theorem e640 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,7] :=
  fork e604 e604 (by decide +kernel)
private theorem e641 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,6] :=
  fork e604 e604 (by decide +kernel)
private theorem e642 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,5] :=
  fork e604 e604 (by decide +kernel)
private theorem e643 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,4] :=
  fork e604 e604 (by decide +kernel)
private theorem e644 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,3] :=
  fork e604 e604 (by decide +kernel)
private theorem e645 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,2] :=
  fork e604 e604 (by decide +kernel)
private theorem e646 : Fits 17 [14,2,8,12,16,0,0,3,14,18,0,9,9,1] :=
  fork e604 e604 (by decide +kernel)
private theorem e647 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,15] :=
  fork e611 e610 (by decide +kernel)
private theorem e648 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,14] :=
  fork e613 e612 (by decide +kernel)
private theorem e649 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,13] :=
  fork e615 e614 (by decide +kernel)
private theorem e650 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,12] :=
  fork e617 e616 (by decide +kernel)
private theorem e651 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,11] :=
  fork e619 e618 (by decide +kernel)
private theorem e652 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,10] :=
  fork e621 e620 (by decide +kernel)
private theorem e653 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,9] :=
  fork e638 e622 (by decide +kernel)
private theorem e654 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,8] :=
  fork e630 e629 (by decide +kernel)
private theorem e655 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,7] :=
  fork e632 e631 (by decide +kernel)
private theorem e656 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,6] :=
  fork e634 e633 (by decide +kernel)
private theorem e657 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,5] :=
  fork e636 e635 (by decide +kernel)
private theorem e658 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,4] :=
  fork e638 e637 (by decide +kernel)
private theorem e659 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,3] :=
  fork e640 e639 (by decide +kernel)
private theorem e660 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,2] :=
  fork e642 e641 (by decide +kernel)
private theorem e661 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,1] :=
  fork e644 e643 (by decide +kernel)
private theorem e662 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,9,9,0] :=
  fork e646 e645 (by decide +kernel)
private theorem e663 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,8] :=
  fork e624 e623 (by decide +kernel)
private theorem e664 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,7] :=
  fork e626 e625 (by decide +kernel)
private theorem e665 : Fits 16 [7,1,4,6,8,0,0,1,17,8,10,6] :=
  fork e628 e627 (by decide +kernel)
private theorem e666 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,17] :=
  fork e648 e647 (by decide +kernel)
private theorem e667 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,16] :=
  fork e650 e649 (by decide +kernel)
private theorem e668 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,15] :=
  fork e652 e651 (by decide +kernel)
private theorem e669 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,14] :=
  fork e654 e653 (by decide +kernel)
private theorem e670 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,13] :=
  fork e656 e655 (by decide +kernel)
private theorem e671 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,12] :=
  fork e658 e657 (by decide +kernel)
private theorem e672 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,11] :=
  fork e660 e659 (by decide +kernel)
private theorem e673 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,10] :=
  fork e662 e661 (by decide +kernel)
private theorem e674 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,9] :=
  fork e663 e653 (by decide +kernel)
private theorem e675 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,9,8] :=
  fork e663 e663 (by decide +kernel)
private theorem e676 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,8] :=
  fork e663 e663 (by decide +kernel)
private theorem e677 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,5] :=
  fork e663 e663 (by decide +kernel)
private theorem e678 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,4] :=
  fork e663 e663 (by decide +kernel)
private theorem e679 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,3] :=
  fork e663 e663 (by decide +kernel)
private theorem e680 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,2] :=
  fork e663 e663 (by decide +kernel)
private theorem e681 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,1] :=
  fork e663 e663 (by decide +kernel)
private theorem e682 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,4,0] :=
  fork e663 e663 (by decide +kernel)
private theorem e683 : Fits 15 [3,10,11,12,13,9,9,10,8,4,5,3] :=
  fork e665 e664 (by decide +kernel)
private theorem e684 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,15] :=
  fork e668 e668 (by decide +kernel)
private theorem e685 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,14] :=
  fork e669 e669 (by decide +kernel)
private theorem e686 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,13] :=
  fork e670 e670 (by decide +kernel)
private theorem e687 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,12] :=
  fork e671 e671 (by decide +kernel)
private theorem e688 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,11] :=
  fork e672 e672 (by decide +kernel)
private theorem e689 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,10] :=
  fork e673 e673 (by decide +kernel)
private theorem e690 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,9] :=
  fork e675 e674 (by decide +kernel)
private theorem e691 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,8] :=
  fork e666 e666 (by decide +kernel)
private theorem e692 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,7] :=
  fork e667 e667 (by decide +kernel)
private theorem e693 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,6] :=
  fork e668 e668 (by decide +kernel)
private theorem e694 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,5] :=
  fork e669 e669 (by decide +kernel)
private theorem e695 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,4] :=
  fork e670 e670 (by decide +kernel)
private theorem e696 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,3] :=
  fork e671 e671 (by decide +kernel)
private theorem e697 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,18,2] :=
  fork e672 e672 (by decide +kernel)
private theorem e698 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,17] :=
  fork e676 e676 (by decide +kernel)
private theorem e699 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,14] :=
  fork e677 e677 (by decide +kernel)
private theorem e700 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,13] :=
  fork e678 e678 (by decide +kernel)
private theorem e701 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,12] :=
  fork e679 e679 (by decide +kernel)
private theorem e702 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,11] :=
  fork e680 e680 (by decide +kernel)
private theorem e703 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,10] :=
  fork e681 e681 (by decide +kernel)
private theorem e704 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,9] :=
  fork e683 e682 (by decide +kernel)
private theorem e705 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,8] :=
  fork e683 e683 (by decide +kernel)
private theorem e706 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,7] :=
  fork e683 e683 (by decide +kernel)
private theorem e707 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,6] :=
  fork e683 e683 (by decide +kernel)
private theorem e708 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,5] :=
  fork e683 e683 (by decide +kernel)
private theorem e709 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,4] :=
  fork e683 e683 (by decide +kernel)
private theorem e710 : Fits 14 [12,16,4,17,5,4,14,14,12,10,13,9,3] :=
  fork e683 e683 (by decide +kernel)
private theorem e711 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,17] :=
  fork e685 e684 (by decide +kernel)
private theorem e712 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,16] :=
  fork e687 e686 (by decide +kernel)
private theorem e713 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,15] :=
  fork e689 e688 (by decide +kernel)
private theorem e714 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,14] :=
  fork e691 e690 (by decide +kernel)
private theorem e715 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,13] :=
  fork e693 e692 (by decide +kernel)
private theorem e716 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,12] :=
  fork e695 e694 (by decide +kernel)
private theorem e717 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,11] :=
  fork e697 e696 (by decide +kernel)
private theorem e718 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,9] :=
  fork e698 e690 (by decide +kernel)
private theorem e719 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,8,8] :=
  fork e698 e698 (by decide +kernel)
private theorem e720 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,6] :=
  fork e700 e699 (by decide +kernel)
private theorem e721 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,5] :=
  fork e702 e701 (by decide +kernel)
private theorem e722 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,4] :=
  fork e704 e703 (by decide +kernel)
private theorem e723 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,3] :=
  fork e706 e705 (by decide +kernel)
private theorem e724 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,2] :=
  fork e708 e707 (by decide +kernel)
private theorem e725 : Fits 13 [6,8,2,8,12,11,16,16,15,14,16,9,1] :=
  fork e710 e709 (by decide +kernel)
private theorem e726 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,9] :=
  fork e719 e718 (by decide +kernel)
private theorem e727 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,8] :=
  fork e711 e711 (by decide +kernel)
private theorem e728 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,7] :=
  fork e712 e712 (by decide +kernel)
private theorem e729 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,6] :=
  fork e713 e713 (by decide +kernel)
private theorem e730 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,5] :=
  fork e714 e714 (by decide +kernel)
private theorem e731 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,4] :=
  fork e715 e715 (by decide +kernel)
private theorem e732 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,3] :=
  fork e716 e716 (by decide +kernel)
private theorem e733 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,18,2] :=
  fork e717 e717 (by decide +kernel)
private theorem e734 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,16] :=
  fork e720 e720 (by decide +kernel)
private theorem e735 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,15] :=
  fork e721 e721 (by decide +kernel)
private theorem e736 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,14] :=
  fork e722 e722 (by decide +kernel)
private theorem e737 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,13] :=
  fork e723 e723 (by decide +kernel)
private theorem e738 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,12] :=
  fork e724 e724 (by decide +kernel)
private theorem e739 : Fits 12 [15,11,9,17,4,7,9,7,8,6,9,9,11] :=
  fork e725 e725 (by decide +kernel)
private theorem e740 : Fits 11 [7,15,14,8,2,3,9,13,13,12,14,9,8,14] :=
  fork e727 e726 (by decide +kernel)
private theorem e741 : Fits 11 [7,15,14,8,2,3,9,13,13,12,14,9,8,13] :=
  fork e729 e728 (by decide +kernel)
private theorem e742 : Fits 11 [7,15,14,8,2,3,9,13,13,12,14,9,8,12] :=
  fork e731 e730 (by decide +kernel)
private theorem e743 : Fits 11 [7,15,14,8,2,3,9,13,13,12,14,9,8,11] :=
  fork e733 e732 (by decide +kernel)
private theorem e744 : Fits 11 [7,15,14,8,2,3,9,13,13,12,14,9,7] :=
  fork e735 e734 (by decide +kernel)
private theorem e745 : Fits 11 [7,15,14,8,2,3,9,13,13,12,14,9,6] :=
  fork e737 e736 (by decide +kernel)
private theorem e746 : Fits 11 [7,15,14,8,2,3,9,13,13,12,14,9,5] :=
  fork e739 e738 (by decide +kernel)
private theorem e747 : Fits 10 [16,17,6,11,0,12,15,7,6,15,17,10,16,7] :=
  fork e740 e740 (by decide +kernel)
private theorem e748 : Fits 10 [16,17,6,11,0,12,15,7,6,15,17,10,16,6] :=
  fork e741 e741 (by decide +kernel)
private theorem e749 : Fits 10 [16,17,6,11,0,12,15,7,6,15,17,10,16,5] :=
  fork e742 e742 (by decide +kernel)
private theorem e750 : Fits 10 [16,17,6,11,0,12,15,7,6,15,17,10,16,4] :=
  fork e743 e743 (by decide +kernel)
private theorem e751 : Fits 10 [16,17,6,11,0,12,15,7,6,15,17,10,15] :=
  fork e744 e744 (by decide +kernel)
private theorem e752 : Fits 10 [16,17,6,11,0,12,15,7,6,15,17,10,14] :=
  fork e745 e745 (by decide +kernel)
private theorem e753 : Fits 10 [16,17,6,11,0,12,15,7,6,15,17,10,13] :=
  fork e746 e746 (by decide +kernel)
private theorem e754 : Fits 9 [8,8,13,5,0,6,7,13,12,17,8,5,8,3] :=
  fork e748 e747 (by decide +kernel)
private theorem e755 : Fits 9 [8,8,13,5,0,6,7,13,12,17,8,5,8,2] :=
  fork e750 e749 (by decide +kernel)
private theorem e756 : Fits 9 [8,8,13,5,0,6,7,13,12,17,8,5,7] :=
  fork e752 e751 (by decide +kernel)
private theorem e757 : Fits 9 [8,8,13,5,0,6,7,13,12,17,8,5,6,18] :=
  fork e753 e753 (by decide +kernel)
private theorem e758 : Fits 9 [8,8,13,5,0,6,7,13,12,17,8,5,6,17] :=
  fork e753 e753 (by decide +kernel)
private theorem e759 : Fits 9 [8,8,13,5,0,6,7,13,12,17,8,5,6,16] :=
  fork e753 e753 (by decide +kernel)
private theorem e760 : Fits 8 [4,4,6,12,9,12,13,6,6,8,14,2,4,1] :=
  fork e755 e754 (by decide +kernel)
private theorem e761 : Fits 8 [4,4,6,12,9,12,13,6,6,8,14,2,3,10] :=
  fork e756 e756 (by decide +kernel)
private theorem e762 : Fits 8 [4,4,6,12,9,12,13,6,6,8,14,2,3,9] :=
  fork e757 e756 (by decide +kernel)
private theorem e763 : Fits 8 [4,4,6,12,9,12,13,6,6,8,14,2,3,8] :=
  fork e759 e758 (by decide +kernel)
private theorem e764 : Fits 7 [13,0,15,6,3,9,4,11,13,4,9,12,1,0] :=
  fork e760 e760 (by decide +kernel)
private theorem e765 : Fits 7 [13,0,15,6,3,9,4,11,13,4,9,12,0,18] :=
  fork e762 e762 (by decide +kernel)
private theorem e766 : Fits 7 [13,0,15,6,3,9,4,11,13,4,9,12,0,17] :=
  fork e763 e763 (by decide +kernel)
private theorem e767 : Fits 7 [13,0,15,6,3,9,4,11,13,4,9,12,0,9] :=
  fork e762 e761 (by decide +kernel)
private theorem e768 : Fits 6 [6,10,7,3,1,9,12,5,6,12,9,5,10,9] :=
  fork e767 e764 (by decide +kernel)
private theorem e769 : Fits 6 [6,10,7,3,1,9,12,5,6,12,9,5,10,8] :=
  fork e766 e765 (by decide +kernel)
private theorem e770 : Fits 5 [15,4,12,9,10,17,13,1,5,16,2,3,16,11] :=
  fork e768 e768 (by decide +kernel)
private theorem e771 : Fits 5 [15,4,12,9,10,17,13,1,5,16,2,3,16,10] :=
  fork e769 e769 (by decide +kernel)
private theorem e772 : Fits 4 [7,12,5,9,15,8,6,10,12,7,11,1,8,5] :=
  fork e771 e770 (by decide +kernel)
private theorem e773 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,8] :=
  fork e772 e772 (by decide +kernel)
private theorem e774 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,7] :=
  fork e772 e772 (by decide +kernel)
private theorem e775 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,6] :=
  fork e772 e772 (by decide +kernel)
private theorem e776 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,5] :=
  fork e772 e772 (by decide +kernel)
private theorem e777 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,4] :=
  fork e772 e772 (by decide +kernel)
private theorem e778 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,3] :=
  fork e772 e772 (by decide +kernel)
private theorem e779 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,2] :=
  fork e772 e772 (by decide +kernel)
private theorem e780 : Fits 3 [16,14,0,18,6,11,4,6,15,1,9,11,15,9,1] :=
  fork e772 e772 (by decide +kernel)
private theorem e781 : Fits 2 [8,7,0,9,3,5,12,2,17,10,4,5,17,14,3] :=
  fork e774 e773 (by decide +kernel)
private theorem e782 : Fits 2 [8,7,0,9,3,5,12,2,17,10,4,5,17,14,2] :=
  fork e776 e775 (by decide +kernel)
private theorem e783 : Fits 2 [8,7,0,9,3,5,12,2,17,10,4,5,17,14,1] :=
  fork e778 e777 (by decide +kernel)
private theorem e784 : Fits 2 [8,7,0,9,3,5,12,2,17,10,4,5,17,14,0] :=
  fork e780 e779 (by decide +kernel)
private theorem e785 : Fits 1 [4,3,10,9,1,2,16,0,18,14,11,12,8,7,1] :=
  fork e782 e781 (by decide +kernel)
private theorem e786 : Fits 1 [4,3,10,9,1,2,16,0,18,14,11,12,8,7,0] :=
  fork e784 e783 (by decide +kernel)
private theorem e787 : Fits 0 [2,1,15,4,0,11,7,10,8,17,5,6,4,3,10] :=
  fork e786 e785 (by decide +kernel)

theorem fits : Fits 0 anchor := e787

theorem showPhase {x : Nat} (p : 0 < x) (h : seen x 15 = anchor)
    (i : Nat) (b : i ≤ 55) : seen (Ordinary.orbit 10 x i) 3 = phase i := by
  have a := fits x p h i (by omega)
  rwa [Nat.zero_add] at a

theorem samePhase {x y i j : Nat}
    (p : 0 < x) (h : seen x 15 = anchor) (u : 0 < y) (v : seen y 15 = anchor)
    (a : i ≤ 55) (b : j ≤ 55) :
    seen (Ordinary.orbit 10 x i) 3 = seen (Ordinary.orbit 10 y j) 3 ↔ i % 53 = j % 53 := by
  rw [showPhase p h i a,showPhase u v j b,separate]

private theorem literal {x k : Nat} (z : Coded.Word 10) (p : 0 < Coded.lead z)
    (eq : Coded.value z = x) :
    seen x k = DecimalDelay.block (fun i => Middle.atPos z.reverse i + Middle.atPos z i) 0 k := by
  have d := (Coded.correct ten z p).2
  rw [eq] at d
  unfold seen
  congr 1
  funext i
  simp only [Middle.pair,Middle.high,Middle.low,d,List.reverse_reverse]

theorem fourteen :
    ∃ x, 0 < x ∧ seen x 14 = anchor.take 14 ∧ seen (Ordinary.orbit 10 x 53) 3 ≠ phase 53 := by
  have val : Ordinary.orbit 10 118205354933214922328454602701 53 =
      117961995137006269194697888796501873600731490160701 :=
    EndAgreement.sound ten (d:=6) (ns:=[30,30,30,30,31,31,32,32,33,33,33,34,34,35,35,36,36,36,37,37,38,38,38,38,39,39,39,39,40,40,41,41,42,42,42,43,43,43,44,45,46,46,46,46,46,47,48,49,49,49,49,50,51])
      (by decide +kernel)
  refine ⟨118205354933214922328454602701, by decide, ?_, ?_⟩
  · rw [literal (k:=14) (x:=118205354933214922328454602701)
      [1,1,8,2,0,5,3,5,4,9,3,3,2,1,4,9,2,2,3,2,8,4,5,4,6,0,2,7,0,1] (by decide) (by decide)]
    decide +kernel
  · rw [val,literal (k:=3) (x:=117961995137006269194697888796501873600731490160701)
      [1,1,7,9,6,1,9,9,5,1,3,7,0,0,6,2,6,9,1,9,4,6,9,7,8,8,8,7,9,6,5,0,1,8,7,3,6,0,0,7,3,1,4,9,0,1,6,0,7,0,1] (by decide) (by decide)]
    decide +kernel

theorem fiftySix :
    ∃ x, 0 < x ∧ seen x 16 = anchor ++ [8] ∧ seen (Ordinary.orbit 10 x 56) 3 ≠ phase 56 := by
  have val : Ordinary.orbit 10 11820535493321544522328454602701 56 =
      87108305790088362446405574048540563525398998750489078 :=
    EndAgreement.sound ten (d:=6) (ns:=[32,32,32,32,33,33,34,34,35,35,35,36,36,37,37,38,38,38,39,39,40,40,40,40,41,41,41,41,42,42,43,43,44,44,44,45,45,45,46,47,48,48,48,48,48,49,50,51,51,51,51,52,53,53,53,53])
      (by decide +kernel)
  refine ⟨11820535493321544522328454602701, by decide, ?_, ?_⟩
  · rw [literal (k:=16) (x:=11820535493321544522328454602701)
      [1,1,8,2,0,5,3,5,4,9,3,3,2,1,5,4,4,5,2,2,3,2,8,4,5,4,6,0,2,7,0,1] (by decide) (by decide)]
    decide +kernel
  · rw [val,literal (k:=3) (x:=87108305790088362446405574048540563525398998750489078)
      [8,7,1,0,8,3,0,5,7,9,0,0,8,8,3,6,2,4,4,6,4,0,5,5,7,4,0,4,8,5,4,0,5,6,3,5,2,5,3,9,8,9,9,8,7,5,0,4,8,9,0,7,8] (by decide) (by decide)]
    decide +kernel

/-- A fixed initial segment of the reference sums, allowing overlap at the centre. -/
def Starts (x d : Nat) := seen x d = (anchor ++ [8]).take d

theorem restricts {x d k : Nat} (h : Starts x d) (b : k ≤ d) : Starts x k := by
  have g := congrArg (List.take k) h
  unfold Starts
  rw [seen,DecimalDelay.take _ _ b,List.take_take,Nat.min_eq_left b] at g
  exact g

def Clock (d bound : Nat) : Prop :=
  ∀ x, 0 < x → Starts x d → ∀ i j, i ≤ bound → j ≤ bound →
    (seen (Ordinary.orbit 10 x i) 3 = seen (Ordinary.orbit 10 x j) 3 ↔ i % 53 = j % 53)

theorem sharp (d bound : Nat) (depth : d ≤ 16) (time : 53 ≤ bound) :
    Clock d bound ↔ 15 ≤ d ∧ bound ≤ 55 := by
  constructor
  · intro f
    constructor
    · apply Classical.byContradiction
      intro bad
      obtain ⟨x,p,e,ne⟩ := fourteen
      have a : Starts x 14 := e
      have b := f x p (restricts a (show d ≤ 14 by omega)) 53 0 time (by omega)
      have c : seen x 3 = phase 53 := restricts a (show 3 ≤ 14 by decide)
      exact ne ((b.mpr (by decide)).trans c)
    · apply Classical.byContradiction
      intro bad
      obtain ⟨x,p,e,ne⟩ := fiftySix
      have a : Starts x 16 := e
      have b := f x p (restricts a depth) 56 3 (by omega) (by omega)
      have c : seen (Ordinary.orbit 10 x 3) 3 = phase 56 :=
        showPhase p (restricts a (show 15 ≤ 16 by decide)) 3 (by decide)
      exact ne ((b.mpr (by decide)).trans c)
  · rintro ⟨a,b⟩ x p h i j u v
    have z : seen x 15 = anchor := restricts h a
    exact samePhase p z p z (by omega) (by omega)

end DecimalPhase53
