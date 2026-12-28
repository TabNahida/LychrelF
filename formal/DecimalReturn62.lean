import DecimalLengths

/-!
Four consecutive decimal matches at distance 62, with a single common
palindrome. A finite test on exact decimal integers handles the short widths.
-/
namespace DecimalReturn62
open EndAgreement RunCertificate
open DecimalLengths (twin duplicate commute pad orbit_add)
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

abbrev orbit := Ordinary.orbit 10

def Wide (n x : Nat) : Prop := 10^(n-1) ≤ x ∧ x < 10^n
def Pal (x : Nat) : Prop := x = Ordinary.rev 10 x

def Pair (n x y : Nat) : Prop :=
  Wide n x ∧ Wide (n+22) y ∧ Agree (by decide : 1 < 10) 37 x y

def Example (n j x : Nat) : Prop :=
  Pal (orbit x j) ∧ Pair n x (orbit x 62)

def Four (n x : Nat) : Prop :=
  Pal (orbit x 55) ∧ ∀ i : Nat, i ≤ 3 →
    Pair (if i = 3 then n+1 else n) (orbit x i) (orbit x (62+i))

def high (x n : Nat) := x / 10^(n-37)
def low (x : Nat) := x % 10^37
def mid (x n : Nat) := (x / 10^37) % 10^(n-74)
def join (a c m r : Nat) := (a*10^m + r)*10^37+c

def pairCheck (n x y : Nat) : Bool :=
  let a := high x n
  let c := low x
  let u := mid x n
  let v := mid y (n+22)
  decide (10^(n-1) ≤ x ∧ x < 10^n ∧ 10^(n+22-1) ≤ y ∧ y < 10^(n+22) ∧
    10^36 ≤ a ∧ a < 10^37 ∧ c < 10^37 ∧
    u < 10^(n-74) ∧ v < 10^(n-52) ∧
    join a c (n-74) u = x ∧ join a c (n-52) v = y)

theorem pair_sound {n x y : Nat} (h : pairCheck n x y = true) : Pair n x y := by
  simp only [pairCheck, decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄,a,b,c,d,e,f,g⟩ := h
  refine ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩, ?_⟩
  exact common (by decide : 1 < 10) (w:=37) (a:=high x n) (c:=low x)
      (u:=mid x n) (v:=mid y (n+22)) (m:=n-74) (n:=n-52)
      ⟨by decide,a,b,c⟩ ⟨d,e⟩ f g

def next (n x : Nat) := x + fixedReverse 10 8 n x

theorem one {n x : Nat} (hn : 0 < n) (le : n ≤ 256) (hx : Wide n x) :
    orbit x 1 = next n x := by
  exact sound (by decide : 1 < 10) (d:=8) (ns:=[n])
    (by simp [march,hn,show n ≤ 2^8 from le,hx.1,hx.2,next])

def run (n x y : Nat) : Nat → Bool
  | 0 => pairCheck (n+1) x y
  | i+1 => pairCheck n x y && run n (next n x) (next (n+22) y) i

theorem run_sound {n x y z : Nat} (hn : 0 < n) (le : n+22 ≤ 256)
    (h : run n x y z = true) (i : Nat) (hi : i ≤ z) :
    Pair (if i = z then n+1 else n) (orbit x i) (orbit y i) := by
  induction z generalizing x y i with
  | zero =>
    have h0 : i = 0 := by omega
    subst i
    rw [ite_eq_left rfl]
    exact pair_sound h
  | succ z ih =>
    rw [run,Bool.and_eq_true] at h
    have t := pair_sound h.1
    cases i with
    | zero =>
      rw [ite_eq_right (by omega)]
      exact t
    | succ i =>
      have a := one hn (by omega) t.1
      have b := one (n:=n+22) (x:=y) (by omega) le t.2.1
      have u := ih h.2 i (by omega)
      rw [← a,← b] at u
      simp only [Nat.succ.injEq]
      rw [show orbit x (i+1) = orbit (orbit x 1) i by
            rw [show i+1 = 1+i by omega]; exact orbit_add _ _ _,
          show orbit y (i+1) = orbit (orbit y 1) i by
            rw [show i+1 = 1+i by omega]; exact orbit_add _ _ _]
      exact u

abbrev Row := Nat × Nat × Nat
def widths : List Nat := [100, 100, 100, 101, 101, 102, 102, 102, 102, 103, 103, 103, 103, 103, 104, 105, 106, 106, 106, 106, 107, 107, 107, 107, 108, 109, 109, 109, 109, 109, 110, 110, 111, 111, 112, 112, 112, 113, 113, 114, 115, 115, 115, 115, 115, 116, 116, 117, 117, 118, 118, 118, 119, 119, 120, 120, 120, 120, 121, 121, 121, 121, 122, 122, 122]
def schedule (n : Nat) := widths.map (fun w => w + (n-100))

def valid (n : Nat) (r : Row) : Bool :=
  let x := r.1
  let z := r.2.1
  let y := r.2.2
  decide (0 < n ∧ n+22 ≤ 256 ∧
    march 10 8 x ((schedule n).take 55) = some z ∧
    march 10 8 z [n+20] = some (z+z) ∧
    march 10 8 (z+z) (((schedule n).drop 56).take 6) = some y) &&
      run n x y 3

theorem sound_row {n : Nat} {r : Row} (hv : valid n r = true) : Four n r.1 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hn,le,p,q,t⟩,u⟩ := hv
  have before : ((schedule n).take 55).length = 55 := by simp [schedule,widths]
  have after : (((schedule n).drop 56).take 6).length = 6 := by simp [schedule,widths]
  have a : orbit r.1 55 = r.2.1 := by
    have h := sound (by decide : 1 < 10) p
    rw [before] at h
    exact h
  have b : orbit r.2.1 1 = r.2.1 + r.2.1 := sound (by decide) q
  have c : orbit (r.2.1+r.2.1) 6 = r.2.2 := by
    have h := sound (by decide : 1 < 10) t
    rw [after] at h
    exact h
  constructor
  · rw [a]
    change r.2.1 + Ordinary.rev 10 r.2.1 = r.2.1 + r.2.1 at b
    exact (Nat.add_left_cancel b).symm
  · intro i hi
    have h : orbit r.1 62 = r.2.2 := by
      change Ordinary.orbit 10 r.1 (55+(1+6)) = r.2.2
      rw [orbit_add,show Ordinary.orbit 10 r.1 55 = _ from a,orbit_add,
          show Ordinary.orbit 10 r.2.1 1 = _ from b]
      exact c
    have z := run_sound hn le u i hi
    rw [← h] at z
    rw [show orbit r.1 (62+i) = orbit (orbit r.1 62) i from orbit_add _ _ _]
    exact z

def consecutive (n : Nat) : List Row → Bool
  | [] => true
  | r::rs => valid n r && consecutive (n+1) rs

theorem interval {n : Nat} {rs : List Row} (h : consecutive n rs = true)
    (w : Nat) (lo : n ≤ w) (hi : w < n + rs.length) : ∃ x, Four w x := by
  induction rs generalizing n with
  | nil => simp at hi; omega
  | cons r rs ih =>
    rw [consecutive, Bool.and_eq_true] at h
    by_cases eq : n = w
    · subst w
      exact ⟨_, sound_row h.1⟩
    · rw [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

theorem wide_twin {n x k : Nat} (hn : 0 < n) (h : n ≤ k) (w : Wide n x) :
    Wide (n+k) (twin k x) := by
  obtain ⟨lo,hi⟩ := w
  constructor
  · rw [show n+k-1 = n-1+k by omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (Nat.le_add_right _ _)
  · have s := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) h)
    rw [Nat.pow_add]
    calc
      twin k x < x*10^k+10^k := Nat.add_lt_add_left s _
      _ = (x+1)*10^k := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ 10^n*10^k := Nat.mul_le_mul_right _ hi

theorem twin_pair {n x y k : Nat} (hn : 0 < n) (h : n+22 ≤ k)
    (m : Pair n x y) : Pair (n+k) (twin k x) (twin k y) := by
  obtain ⟨p,q,a,c,u,v,l,d,e,f⟩ := m
  have nk : n ≤ k := by omega
  refine ⟨wide_twin hn nk p, ?_, ?_⟩
  · rw [show n+k+22 = n+22+k by omega]
    exact wide_twin (by omega) h q
  · refine ⟨a,c,u ++ c ++ pad (k-n) ++ a ++ u,
        v ++ c ++ pad (k-(n+22)) ++ a ++ v, l,d,?_,?_⟩
    · have s := (duplicate n k x hn nk p.1 p.2).1
      dsimp at s
      rw [s,e]
      simp [List.append_assoc]
    · have s := (duplicate (n+22) k y (by omega) h q.1 q.2).1
      dsimp at s
      rw [s,f]
      simp [List.append_assoc]

theorem take_ok {x y : Nat} {ns : List Nat} (h : march 10 7 x ns = some y) (t : Nat) :
    ∃ z, march 10 7 x (ns.take t) = some z := by
  induction ns generalizing x t with
  | nil => exact ⟨x,by simp [march]⟩
  | cons n ns ih =>
    cases t with
    | zero => exact ⟨x,rfl⟩
    | succ i =>
      rw [march] at h
      split at h
      · rename_i cond
        obtain ⟨z,w⟩ := ih h i
        exact ⟨z,by rw [List.take_succ_cons,march,ite_eq_left cond,w]⟩
      · contradiction

def seed : Nat := 1282862361255955059950430955928160886020000000076059999516078963788060839548045049059569453162268282
def via : Nat := 177101448931016758832431046356443100488514637622008835278541145872538800226736415884001344653640134238857610139844101771
def last : Nat := 12828623612559550599504309559281608862275817170654181769577954598849671814659627085723788060839548045049059569453162268282
def finish : Nat := 142460598091005693566334555513460768402026659266094996658760111206875769840057395661910496715430665532475439650129089495434

theorem sample : Four 100 seed := sound_row (r:=(seed, via, last)) (by decide +kernel)

theorem lift_orbit (k : Nat) (hk : 123 ≤ k) (i : Nat) (hi : i ≤ 65) :
    orbit (twin k seed) i = twin k (orbit seed i) := by
  have ok : march 10 7 seed widths = some finish := by decide +kernel
  obtain ⟨z,hz⟩ := take_ok ok i
  have a : ∀ n ∈ widths.take i, n ≤ k := by
    intro n h
    have h' := List.mem_of_mem_take h
    have b : ∀ w ∈ widths, w ≤ 123 := by decide
    exact Nat.le_trans (b n h') hk
  have c := commute a hz
  have e := sound (by decide : 1 < 10) hz
  have l : (widths.take i).length = i := by
    rw [List.length_take, show widths.length = 65 by decide, Nat.min_eq_left hi]
  rw [l] at c e
  rw [← e] at c
  exact c

theorem large (k : Nat) (hk : 123 ≤ k) : Four (100+k) (twin k seed) := by
  constructor
  · have v : orbit seed 55 = via :=
      sound (by decide : 1 < 10) (d:=7) (ns:=widths.take 55) (by decide +kernel)
    have p := sample.1
    rw [v] at p
    rw [lift_orbit _ hk _ (by decide),v]
    unfold Pal
    rw [(duplicate 120 k via (by decide) (by omega) (by decide) (by decide)).2]
    exact congrArg (twin k) p
  · intro i hi
    rw [lift_orbit _ hk _ (by omega),lift_orbit _ hk _ (by omega)]
    have h := sample.2 i hi
    rw [show (if i = 3 then 100+k+1 else 100+k) =
          (if i = 3 then 100+1 else 100)+k by split <;> omega]
    exact twin_pair (by split <;> omega) (by split <;> omega) h

theorem rotate {n x : Nat} (a : Four n x) (i : Nat) (hi : i ≤ 3) :
    Example (if i = 3 then n+1 else n) (55-i) (orbit x i) := by
  have v (t : Nat) : orbit (orbit x i) t = orbit x (i+t) := (orbit_add x i t).symm
  unfold Example
  rw [v,v,show i+(55-i) = 55 by omega,show i+62 = 62+i by omega]
  exact ⟨a.1,a.2 i hi⟩

def small : Nat := 142460598091005693566334555513460768406300000045074992902219990496715430665532475439650129089495434
def shortWidths : List Nat := [99, 99, 100, 100, 100, 100, 101, 101, 101, 101, 101, 102, 103, 104, 104, 104, 104, 105, 105, 105, 105, 106, 107, 107, 107, 107, 107, 108, 108, 109, 109, 110, 110, 110, 111, 111, 112, 113, 113, 113, 113, 113, 114, 114, 115, 115, 116, 116, 116, 117, 117, 118, 118, 118, 118, 119, 119, 119, 119, 120, 120, 120]
theorem shortest_witness : Example 99 52 small := by
  let z : Nat := 1771014489310167588324310463564431004885144773755667884763773674887665573774415884001344653640134238857610139844101771
  let f : Nat := 1424605980910056935663345555134607684020231984448956368122928828132852659844599131910496715430665532475439650129089495434
  have a : orbit small 52 = z :=
    sound (by decide : 1 < 10) (d:=7) (ns:=shortWidths.take 52) (by decide +kernel)
  have b : orbit small 62 = f :=
    sound (by decide : 1 < 10) (d:=7) (ns:=shortWidths) (by decide +kernel)
  have c : orbit z 1 = z+z :=
    sound (by decide : 1 < 10) (d:=7) (ns:=[118]) (by decide +kernel)
  unfold Example
  rw [a,b]
  change z + Ordinary.rev 10 z = z+z at c
  exact ⟨(Nat.add_left_cancel c).symm,pair_sound (by decide +kernel)⟩

#print axioms shortest_witness
#print axioms large
#print axioms rotate

end DecimalReturn62
