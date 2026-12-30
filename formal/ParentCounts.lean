import ParentBands

/-! Count the unrestricted parents at even width. The arithmetic on
two halves is balanced so the kernel can evaluate very long products. -/
namespace ParentCounts
open CenterTransfer CenterParents ParentBands Ordinary
set_option maxHeartbeats 2200000

variable {d n x y k : Nat}

def mult (lead : Bool) (q : Nat) :=
  if q ≤ 9 then (if lead then q else q+1) else 19-q

def prod : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | r+1, a, c => mult false (a/10^r+c%10) * prod r (a%10^r) (c/10)

theorem prod_split (r s a c : Nat) (ha : a < 10^(r+s)) :
    prod (r+s) a c =
      prod r (a/10^s) (c%10^r) * prod s (a%10^s) (c/10^r) := by
  induction r generalizing a c with
  | zero => simp only [Nat.zero_add] at ha; simp [prod, Nat.mod_eq_of_lt ha]
  | succ r ih =>
    rw [show r+1+s=r+s+1 by omega,prod,prod,ih _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),Nat.mul_assoc]
    rw [Nat.mod_mod_of_dvd c (Nat.pow_dvd_pow 10 (show 1 ≤ r+1 by omega)),
        Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 10 (show s ≤ r+s by omega)),
        Nat.pow_succ 10 r,Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul,
        Nat.mul_comm 10 (10^r),Nat.div_div_eq_div_mul,Nat.pow_add,
        Nat.mod_mul_left_div_self,Nat.mul_comm (10^s) (10^r)]

def fast : Nat → Nat → Nat → Nat → Nat
  | 0, _, a, c => mult false (a+c)
  | d+1, n, a, c =>
    if n=1 then mult false (a+c)
    else
      let r := n/2
      let s := n-r
      fast d r (a/10^s) (c%10^r) * fast d s (a%10^s) (c/10^r)

theorem fast_ok (len : 0 < n ∧ n ≤ 2^d) (a c : Nat) (ha : a < 10^n) (hc : c < 10^n) :
    fast d n a c = prod n a c := by
  have endcase (a c : Nat) (e : c < 10) : prod 1 a c = mult false (a+c) := by
    simp [prod,Nat.mod_eq_of_lt e]
  induction d generalizing n a c with
  | zero =>
    obtain rfl : n=1 := by omega
    exact (endcase a c hc).symm
  | succ d ih =>
    rw [fast]
    split
    · rename_i e
      subst n
      exact (endcase a c hc).symm
    · let r := n/2
      let s := n-r
      have add : r+s=n := by unfold s r; omega
      rw [Nat.pow_succ] at len
      have a1 : 0<r ∧ r ≤ 2^d := by unfold r; omega
      have a2 : 0<s ∧ s ≤ 2^d := by unfold s r; omega
      have b : c/10^r < 10^s := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm,← Nat.pow_add,add]
        exact hc
      have a0 : a/10^s < 10^r := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_add,add]
        exact ha
      have b0 : a < 10^(r+s) := by rwa [add]
      dsimp only
      rw [ih a1 _ _ a0 (Nat.mod_lt _ (Nat.pow_pos (by decide))),
        ih a2 _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) b, ← prod_split r s a c b0, add]

def choices (lead : Bool) (q : Nat) :=
  (List.range 10).filter fun i => decide (i ≤ q ∧ q-i < 10 ∧ (lead = true → 0<i))

theorem choice_count (lead : Bool) (q : Nat) (h : q ≤ 18) :
    (choices lead q).length = mult lead q := by
  have test : (List.range 19).all (fun s =>
      decide ((choices lead s).length = mult lead s)) := by cases lead <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test q (List.mem_range.mpr (by omega)))

theorem choice_mem (lead : Bool) (q i : Nat) :
    i ∈ choices lead q ↔ i < 10 ∧ i ≤ q ∧ q-i < 10 ∧ (lead = true → 0 < i) := by
  cases lead <;> simp [choices]

def counted (lead : Bool) (n x : Nat) :=
  match n with
  | 0 => 1
  | r+1 => mult lead (edges (2*r) x) *
      prod r ((center 1 (2*r) x)/10^r) ((center 1 (2*r) x)%10^r)

theorem inner (r x : Nat) :
    counted false r x = prod r (x/10^r) (x%10^r) := by
  cases r with
  | zero => rfl
  | succ r =>
    rw [counted,prod,edges,center,Nat.pow_one]
    rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (show 1 ≤ r+1 by omega))]
    rw [Nat.pow_succ 10 r,Nat.mod_mul_left_div_self,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show r ≤ 2*r by omega)),
        show 2*r=r+r by omega, Nat.pow_add 10 r r,Nat.mod_mul_right_div_self,
        Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
        Nat.mul_comm 10 (10^r),Nat.pow_succ 10 (r+r),Nat.pow_add 10 r r,Nat.pow_one,
        Nat.mul_assoc (10^r) 10, Nat.mul_comm 10 (10^r), Nat.mul_assoc]

def wrap (n q i z : Nat) := (i*10^n+z)*10+(q-i)

def Words (lead : Bool) (d n x : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ xs.length = counted lead n x ∧ ∀ y, y ∈ xs ↔
    y < 10^(2*n) ∧ (lead = true → 10^(2*n-1) ≤ y) ∧ key 10 d (2*n) y = key 10 d (2*n) x

theorem outer_eq (cap : n+2 ≤ 2^d) (hx : x < 10^(n+2))
    (hy : y < 10^(n+2)) (e : key 10 d (n+2) y = key 10 d (n+2) x) :
    edges n y=edges n x ∧
      key 10 d n (center 1 n y) = key 10 d n (center 1 n x) := by
  rw [(peel cap hy).1,(peel cap hx).1,Nat.pow_succ'] at e
  have fit (v : Nat) : key 10 d n (center 1 n v) < 10*10^n := by
    have := bounds (d:=d) (n:=n) (x:=center 1 n v) (by omega) smaller
    omega
  have same := force (fit y) (fit x) e
  rw [same] at e
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_right_cancel e),same⟩

theorem shells (lead : Bool) (cap : 2*n+2 ≤ 2^d) (hx : x < 10^(2*n+2))
    {xs : List Nat} (inside : Words false d n (center 1 (2*n) x) xs) :
    ∃ ys, Words lead d (n+1) x ys := by
  let q := edges (2*n) x
  have qBound : q ≤ 18 := (peel cap hx).2
  let opts := choices lead q
  let ys := opts.flatMap fun i => xs.map (wrap (2*n) q i)
  have nd : opts.Nodup := List.Pairwise.filter _ List.nodup_range
  obtain ⟨unique,len,mem⟩ := inside
  refine ⟨ys,?_,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (by unfold wrap at e; omega)) unique
    · refine List.Pairwise.imp_of_mem ?_ nd
      intro i j hi hj ne v hv w hw e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨_,a,b,_⟩ := (choice_mem _ _ _).mp hi
      obtain ⟨_,c,f,_⟩ := (choice_mem _ _ _).mp hj
      unfold wrap at e
      omega
  · simp only [ys,opts,List.length_flatMap,List.length_map,List.map_const',
        List.sum_replicate_nat,len,inner,choice_count _ _ qBound]
    rfl
  · intro v
    rw [show 2*(n+1)=2*n+2 by omega]
    constructor
    · intro hv
      obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp hv
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp t
      obtain ⟨lo,le,b,front⟩ := (choice_mem _ _ _).mp hi
      obtain ⟨sm,_,same⟩ := (mem _).mp hz
      refine ⟨?_,?_,?_⟩
      · have bound := Nat.mul_le_mul_right (10^(2*n)) (show i≤9 by omega)
        unfold wrap
        rw [Nat.pow_succ 10 (2*n+1),Nat.pow_succ 10 (2*n)]
        omega
      · intro need
        have bound := Nat.mul_le_mul_right (10^(2*n)) (show 1 ≤ i from front need)
        unfold wrap
        rw [show 2*n+2-1=2*n+1 by omega,Nat.pow_succ]
        omega
      · rw [wrap,(wrapKey cap lo b sm).1,same,(peel cap hx).1, show i+(q-i)=q by omega]
    · rintro ⟨sm,front,e⟩
      obtain ⟨eq,rev⟩ := outer_eq cap hx sm e
      let i := v/10^(2*n+1)
      have hi : i < 10 := top sm
      have hq : i+v%10=q := eq
      have head : lead = true → 0<i := by
        intro t
        have pos := front t
        rw [show 2*n+2-1=2*n+1 by omega] at pos
        exact Nat.div_pos pos (Nat.pow_pos (by decide))
      apply List.mem_flatMap.mpr
      refine ⟨i,(choice_mem _ _ _).mpr ⟨hi,by omega,by omega,head⟩,List.mem_map.mpr
        ⟨_,(mem _).mpr ⟨smaller,by simp,rev⟩,?_⟩⟩
      rw [wrap,show q-i=v%10 by omega]
      exact (partition _ _).symm

theorem complete (cap : 2*n ≤ 2^d) (hx : x < 10^(2*n)) :
    ∃ xs, Words false d n x xs := by
  induction n generalizing x with
  | zero =>
    have e : x=0 := by omega
    refine ⟨[0],by decide,rfl,?_⟩
    intro y
    simp [e]
    intro h
    rw [h]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega] at cap hx
    obtain ⟨xs,h⟩ := ih (x:=center 1 (2*n) x) (by omega) smaller
    exact shells false cap hx h

/-- The count includes every positive parent without restricting its width. -/
theorem census (hx : proper (2*(n+1)) x)
    (width : forced (2*(n+1)) (orbit 10 x 1)) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length = counted true (n+1) x ∧
      ∀ y, y ∈ xs ↔ 0 < y ∧ orbit 10 y 1 = orbit 10 x 1 := by
  let d := 2*(n+1)
  have cap : 2*(n+1) ≤ 2^d := Nat.le_of_lt Nat.lt_two_pow_self
  have h : x < 10^(2*n+2) := by rw [show 2*n+2=2*(n+1) by omega]; exact hx.2
  obtain ⟨xs,c⟩ := complete (d:=d) (x:=center 1 (2*n) x) (by omega) smaller
  obtain ⟨ys,nd,len,mem⟩ := shells true (d:=d) (by omega) h c
  refine ⟨ys,nd,len,?_⟩
  intro y
  rw [mem]
  constructor
  · rintro ⟨sm,lo,e⟩
    have p := lo rfl
    exact ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) p,
      by rw [actual cap hx,actual cap ⟨p,sm⟩,e]⟩
  · rintro ⟨_,eq⟩
    have ok := width _ eq
    rw [actual cap hx,actual cap ok] at eq
    exact ⟨ok.2,fun _ => ok.1,eq⟩

def evaluate (d n x : Nat) :=
  mult true (edges (2*n) x) *
    fast d n ((center 1 (2*n) x)/10^n) ((center 1 (2*n) x)%10^n)

theorem evaluate_eq (len : 0 < n ∧ n ≤ 2^d) (x : Nat) :
    evaluate d n x = counted true (n+1) x := by
  have b : center 1 (2*n) x/10^n < 10^n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_add,← Nat.two_mul]
    exact smaller
  rw [evaluate, counted,fast_ok len _ _ b (Nat.mod_lt _ (Nat.pow_pos (by decide)))]

end ParentCounts
