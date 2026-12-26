import EndAgreement

/-! The sharp decimal palindrome exception at depth 27. -/
namespace DecimalException
open EndAgreement
set_option maxHeartbeats 0
set_option maxRecDepth 5000

def seed : Nat := 102592279571793202267237997620779799280072386219139718687318530
def via : Nat := 134986998899627974564657659948955679976559849956756465479726998899689431
def last : Nat := 102592279571793202267237997239396927036663082870383280072386219139718687318530
def widths : List Nat := [63, 63, 63, 63, 63, 64, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 69, 69, 69, 69, 69, 70, 71, 72, 72, 72, 72, 72, 73, 74, 75, 75, 75, 75, 75, 76, 77]

/-- The input with just the matching sums merges at the first step. -/
theorem join :
    Ordinary.orbit 10 100410066400730200051010080620779799999794998419499889999599730 1 = Ordinary.orbit 10 seed 1 := by
  have l : Ordinary.orbit 10 100410066400730200051010080620779799999794998419499889999599730 1 = 138406066389725114950508080618756826079805148421536894659613731 :=
    sound (by decide : 1 < 10) (d:=7) (ns:=[63]) (by decide +kernel)
  have r : Ordinary.orbit 10 seed 1 = 138406066389725114950508080618756826079805148421536894659613731 :=
    sound (by decide : 1 < 10) (d:=7) (ns:=[63]) (by decide +kernel)
  exact l.trans r.symm

theorem reaches : Ordinary.orbit 10 seed 27 = via :=
  sound (by decide : 1 < 10) (d:=7) (ns:=widths.take 27) (by decide +kernel)

theorem returns : Ordinary.orbit 10 seed 40 = last :=
  sound (by decide : 1 < 10) (d:=7) (ns:=widths) (by decide +kernel)

theorem sharp :
    0 < 102592279571793202267237997620779799280072386219139718687318530 ∧
    Ordinary.orbit 10 102592279571793202267237997620779799280072386219139718687318530 27 = Ordinary.rev 10 (Ordinary.orbit 10 102592279571793202267237997620779799280072386219139718687318530 27) ∧
    Agree (by decide : 1 < 10) 27 102592279571793202267237997620779799280072386219139718687318530 (Ordinary.orbit 10 102592279571793202267237997620779799280072386219139718687318530 40) := by
  change 0 < seed ∧ Ordinary.orbit 10 seed 27 = Ordinary.rev 10 (Ordinary.orbit 10 seed 27) ∧
    Agree (by decide : 1 < 10) 27 seed (Ordinary.orbit 10 seed 40)
  have h : Ordinary.orbit 10 seed 28 = via + via :=
    sound (by decide : 1 < 10) (d:=7) (ns:=widths.take 28) (by decide +kernel)
  change Ordinary.orbit 10 seed 27 + Ordinary.rev 10 (Ordinary.orbit 10 seed 27) = via + via at h
  rw [reaches] at h
  rw [reaches, returns]
  refine ⟨by decide, (Nat.add_left_cancel h).symm, ?_⟩
  exact common (by decide : 1 < 10)
    (a:=102592279571793202267237997) (c:=280072386219139718687318530)
    (u:=620779799) (m:=9)
    (v:=239396927036663082870383) (n:=24)
    (by decide) (by decide) (by decide) (by decide)

#print axioms join
#print axioms reaches
#print axioms returns
#print axioms sharp
end DecimalException
