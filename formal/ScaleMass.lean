import ScaleGlue

/-!
The sum of a fixed-width word and its reversal is a useful size bound.
Each carry toward the high end decreases the reversed value. Raising the
width adds one leading zero and multiplies just the reversed part by b.
-/
namespace ScaleDigits

variable {a b k i n : Nat} {u v : Row} {e : Beat}

def mass (b : Nat) (x : Row) := number b x + readLow b x

theorem num_cons (b d : Nat) (x : Row) :
    number b (d::x) = d*b^x.length + number b x := by
  simpa [number,readLow] using number_append b [d] x

theorem reverse_le (hb : 1<b) (hx : legal b u) (hy : legal b v)
    (len : u.length=v.length) (hk : k≤1) :
    ∃ (w : Row) (c : Nat), w.length=u.length ∧ legal b w ∧
      readLow b u + readLow b v + k = readLow b w + b^u.length*c ∧
      number b w ≤ number b u + number b v + b^u.length*k := by
  induction u generalizing v k with
  | nil =>
    cases v with
    | nil => exact ⟨[],k,rfl,by simp [legal],by simp [readLow],by simp [number,readLow]⟩
    | cons => simp at len
  | cons d x ih =>
    cases v with
    | nil => simp at len
    | cons f y =>
      have hd := hx d (by simp)
      have hf := hy f (by simp)
      have hxy : x.length=y.length := Nat.succ.inj len
      obtain ⟨r,l,hr,hl,eq⟩ : ∃ r l : Nat, r<b ∧ l≤1 ∧ d+f+k=r+b*l := by
        by_cases hi : d+f+k<b
        · exact ⟨_,0,hi,by decide,by simp⟩
        · exact ⟨d+f+k-b,1,by omega,by decide,by simp;omega⟩
      obtain ⟨w,c,lw,vw,fw,bw⟩ :=
        ih (v:=y) (fun q m => hx q (List.mem_cons_of_mem _ m))
          (fun q m => hy q (List.mem_cons_of_mem _ m)) hxy hl
      refine ⟨r::w,c,by simp [lw],?_,?_,?_⟩
      · intro q m
        rcases List.mem_cons.mp m with rfl|m
        · exact hr
        · exact vw q m
      · simp only [readLow,List.length_cons,Nat.pow_succ]
        have := congrArg (b*·) fw
        grind
      · rw [num_cons,num_cons,num_cons,lw,←hxy,List.length_cons,Nat.pow_succ]
        have a : r+l ≤ d+f+k := by
          have := Nat.le_mul_of_pos_left l (show 0<b by omega)
          omega
        have c1 := Nat.mul_le_mul_right (b^x.length) a
        have c2 := Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right (b^x.length) (show 0<b by omega))
        grind

theorem fixed_step (hb : 1<b) (hx : legal b u) (s : mass b u < b^u.length) :
    ∃ w, legal b w ∧ w.length=u.length ∧ number b w = mass b u ∧ readLow b w ≤ mass b u := by
  have rev : legal b u.reverse := by simpa [legal] using hx
  obtain ⟨z,c,len,h,eq,le⟩ := reverse_le hb rev hx (List.length_reverse ..) (k:=0) (by decide)
  simp only [number,List.reverse_reverse,List.length_reverse,Nat.mul_zero,Nat.add_zero] at eq le len
  unfold mass number at s
  have zero : c=0 := by
    apply Classical.byContradiction
    intro h
    have := Nat.le_mul_of_pos_right (b^u.length) (show 0<c by omega)
    omega
  refine ⟨z.reverse,by simpa [legal] using h,by simp [len],?_,?_⟩
  · simpa [zero,mass,number] using eq.symm
  · unfold mass number
    omega

theorem buffer_step (hb : 1<b) (hx : legal b u) (s : mass b u < b^u.length)
    (e : Beat) : ∃ v, legal b v ∧ Inner b e u v ∧ mass b v ≤ mass b u * (1+b^e.up) := by
  obtain ⟨w,vw,len,eq,le⟩ := fixed_step hb hx s
  refine ⟨pad e.up ++ w,?_,⟨?_,?_⟩,?_⟩
  · intro d m
    rcases List.mem_append.mp m with left|right
    · have := List.eq_of_mem_replicate left
      omega
    · exact vw d right
  · simp [len,Nat.add_comm]
  · simp [number_append,eq,mass]
  · rw [mass,number_append,read_append,pad_len,pad_zero,number_pad,eq]
    have h := Nat.mul_le_mul_left (b^e.up) le
    grind

theorem read_lt (hx : legal b u) : readLow b u < b^u.length := by
  induction u with
  | nil => simp [readLow]
  | cons d u ih =>
    have rem := ih (fun q m => hx q (List.mem_cons_of_mem _ m))
    have := Nat.mul_le_mul_left b rem
    have := hx d (by simp)
    rw [readLow,List.length_cons,Nat.pow_succ,Nat.mul_comm _ b]
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at *
    omega

theorem start_mass (hb : 1<b) (hx : legal b u) (k : Nat) :
    mass b (wrap k u) < 2*b^(u.length+k) := by
  have hi := read_lt (u:=u.reverse) (by simpa [legal] using hx)
  rw [List.length_reverse] at hi
  have lo := read_lt hx
  have pos := Nat.pow_pos (n:=k) (show 0<b by omega)
  have bound := Nat.mul_lt_mul_of_pos_right (show mass b u < 2*b^u.length by
    unfold mass number;omega) pos
  simp only [mass,wrap,number_append,read_append,number_pad,pad_zero,pad_len,Nat.pow_add] at *
  grind

end ScaleDigits
