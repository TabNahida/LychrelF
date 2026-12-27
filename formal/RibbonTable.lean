import RibbonMasks

/-! Regenerate the finite support cases with scripts/strip_periods.py. -/
namespace Ribbon
open Overlap
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
variable {X Y : Word} {u v : Nat}

theorem proof33 (p : Panel X Y u v 3 3) : Patterns X Y := by
  have d : possible 3 3=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof34 (p : Panel X Y u v 3 4) : Patterns X Y := by
  have r := p.right 100325776 100325776 100325776 (by decide +kernel) (by decide +kernel)
  have l := p.left 133131480 133131480 132869336 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 19 19 132345048 115567768 99801488 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    apply p.branch l r 21 19 113470616 1032 99801488 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact .inl (Within.widen p.dx l (by decide +kernel))
    · intro r
      exact r.impossible.elim
  · intro r
    exact r.impossible.elim

theorem proof35 (p : Panel X Y u v 3 5) : Patterns X Y := by
  have d : possible 3 5=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof36 (p : Panel X Y u v 3 6) : Patterns X Y := by
  have d : possible 3 6=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof37 (p : Panel X Y u v 3 7) : Patterns X Y := by
  have r := p.right 100325776 100325776 100325776 (by decide +kernel) (by decide +kernel)
  have l := p.left 16641051 16641051 15590427 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 4 24 1032 1032 83548560 16308368
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    exact .inl (Within.widen p.dx l (by decide +kernel))
  · intro r
    apply p.branch l r 10 23 8 0 7919760 7919760
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact l.impossible.elim
    · intro r
      apply p.branch l r 14 22 9240 1032 2099328 2099328
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · intro l
        exact .inl (Within.widen p.dx l (by decide +kernel))
      · intro r
        apply p.branch l r 15 21 14771224 14771224 128 0
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        · intro l
          apply p.branch l r 21 11 12674072 1032 2097280 0
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
          · intro l
            exact .inl (Within.widen p.dx l (by decide +kernel))
          · intro r
            exact r.impossible.elim
        · intro r
          exact r.impossible.elim

theorem proof38 (p : Panel X Y u v 3 8) : Patterns X Y := by
  have r := p.right 100325776 100325776 100325776 (by decide +kernel) (by decide +kernel)
  have l := p.left 8271372 1548 1032 (by decide +kernel) (by decide +kernel)
  exact .inl (Within.widen p.dx l (by decide +kernel))

theorem proof43 (p : Panel X Y u v 4 3) : Patterns X Y := by
  have r := p.right 117402840 117402840 117140696 (by decide +kernel) (by decide +kernel)
  have l := p.left 131652016 131652016 131652016 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 19 19 131127696 0 116616408 116616408
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    exact l.impossible.elim
  · intro r
    apply p.branch l r 19 21 131127696 0 114519256 1032
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact l.impossible.elim
    · intro r
      exact .inr (.inl (Within.widen p.dy r (by decide +kernel)))

theorem proof44 (p : Panel X Y u v 4 4) : Patterns X Y := by
  have r := p.right 117402840 117402840 117140696 (by decide +kernel) (by decide +kernel)
  have l := p.left 133131480 133131480 132869336 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 7 21 132869208 132869208 113467408 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    apply p.branch l r 14 6 8208 0 115567768 115567768
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact l.impossible.elim
    · intro r
      apply p.branch l r 3 10 132869200 132869200 115566736 0
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · intro l
        apply p.branch l r 6 10 132869136 132867088 115566736 0
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        · intro l
          apply p.branch l r 14 17 8208 0 14773400 14773400
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
          · intro l
            exact l.impossible.elim
          · intro r
            apply p.branch l r 14 22 8208 0 10579096 10579096
              (by decide +kernel) (by decide +kernel) (by decide +kernel)
            · intro l
              exact l.impossible.elim
            · intro r
              apply p.branch l r 17 14 14771216 14771216 8208 0
                (by decide +kernel) (by decide +kernel) (by decide +kernel)
              · intro l
                apply p.branch l r 10 3 14770192 0 10579088 10579088
                  (by decide +kernel) (by decide +kernel) (by decide +kernel)
                · intro l
                  exact l.impossible.elim
                · intro r
                  apply p.branch l r 10 23 14770192 0 2190480 2190480
                    (by decide +kernel) (by decide +kernel) (by decide +kernel)
                  · intro l
                    exact l.impossible.elim
                  · intro r
                    apply p.branch l r 21 11 12673040 0 2188304 2188304
                      (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    · intro l
                      exact l.impossible.elim
                    · intro r
                      apply p.branch l r 22 14 10576912 10576912 8208 0
                        (by decide +kernel) (by decide +kernel) (by decide +kernel)
                      · intro l
                        apply p.branch l r 23 10 2188304 2188304 2187280 0
                          (by decide +kernel) (by decide +kernel) (by decide +kernel)
                        · intro l
                          exact .inr (.inr (.inr (.inr ⟨Within.widen p.dx l (by decide +kernel), Within.widen p.dy r (by decide +kernel)⟩)))
                        · intro r
                          exact r.impossible.elim
                      · intro r
                        exact r.impossible.elim
              · intro r
                exact r.impossible.elim
        · intro r
          exact r.impossible.elim
      · intro r
        exact r.impossible.elim
  · intro r
    exact r.impossible.elim

theorem proof45 (p : Panel X Y u v 4 5) : Patterns X Y := by
  have d : possible 4 5=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof46 (p : Panel X Y u v 4 6) : Patterns X Y := by
  have l := p.left 16455734 6160 0 (by decide +kernel) (by decide +kernel)
  exact l.impossible.elim

theorem proof47 (p : Panel X Y u v 4 7) : Patterns X Y := by
  have r := p.right 117402840 117402840 117140696 (by decide +kernel) (by decide +kernel)
  have l := p.left 16641051 16641051 15590427 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 0 11 15590426 15590426 115565720 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    apply p.branch l r 14 6 8208 0 115567768 115567768
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact l.impossible.elim
    · intro r
      apply p.branch l r 14 17 8208 0 14773400 14773400
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · intro l
        exact l.impossible.elim
      · intro r
        apply p.branch l r 15 21 14771224 14771224 12673152 0
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        · intro l
          apply p.branch l r 21 11 12673040 0 14771352 0
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
          · intro l
            exact l.impossible.elim
          · intro r
            exact r.impossible.elim
        · intro r
          exact r.impossible.elim
  · intro r
    exact r.impossible.elim

theorem proof48 (p : Panel X Y u v 4 8) : Patterns X Y := by
  have d : possible 4 8=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof53 (p : Panel X Y u v 5 3) : Patterns X Y := by
  have r := p.right 41760360 6370856 6370344 (by decide +kernel) (by decide +kernel)
  have l := p.left 131652016 131652016 131652016 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 19 5 131127712 0 1032 1032
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    exact l.impossible.elim
  · intro r
    exact .inr (.inl (Within.widen p.dy r (by decide +kernel)))

theorem proof54 (p : Panel X Y u v 5 4) : Patterns X Y := by
  have d : possible 5 4=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof55 (p : Panel X Y u v 5 5) : Patterns X Y := by
  have r := p.right 41760360 6370856 6370344 (by decide +kernel) (by decide +kernel)
  have l := p.left 66172512 15840864 14758944 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 10 3 14757920 0 6370336 6370336
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    exact l.impossible.elim
  · intro r
    apply p.branch l r 23 10 6370336 6370336 6369312 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      apply p.branch l r 12 21 6366240 2163744 4273184 4273184
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · intro l
        apply p.branch l r 21 12 65568 0 6366240 2163744
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        · intro l
          exact l.impossible.elim
        · intro r
          exact .inr (.inr (.inl ⟨Within.widen p.dx l (by decide +kernel), Within.widen p.dy r (by decide +kernel)⟩))
      · intro r
        apply p.branch l r 21 12 4273184 4273184 4268064 0
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        · intro l
          exact .inr (.inr (.inr (.inl ⟨Within.widen p.dx l (by decide +kernel), Within.widen p.dy r (by decide +kernel)⟩)))
        · intro r
          exact r.impossible.elim
    · intro r
      exact r.impossible.elim

theorem proof56 (p : Panel X Y u v 5 6) : Patterns X Y := by
  have l := p.left 16455734 14882848 0 (by decide +kernel) (by decide +kernel)
  exact l.impossible.elim

theorem proof57 (p : Panel X Y u v 5 7) : Patterns X Y := by
  have d : possible 5 7=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof58 (p : Panel X Y u v 5 8) : Patterns X Y := by
  have d : possible 5 8=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof63 (p : Panel X Y u v 6 3) : Patterns X Y := by
  have d : possible 6 3=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof64 (p : Panel X Y u v 6 4) : Patterns X Y := by
  have r := p.right 45963824 10574352 0 (by decide +kernel) (by decide +kernel)
  exact r.impossible.elim

theorem proof65 (p : Panel X Y u v 6 5) : Patterns X Y := by
  have r := p.right 45963824 10553888 0 (by decide +kernel) (by decide +kernel)
  exact r.impossible.elim

theorem proof66 (p : Panel X Y u v 6 6) : Patterns X Y := by
  have d : possible 6 6=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof67 (p : Panel X Y u v 6 7) : Patterns X Y := by
  have d : possible 6 7=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof68 (p : Panel X Y u v 6 8) : Patterns X Y := by
  have d : possible 6 8=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof73 (p : Panel X Y u v 7 3) : Patterns X Y := by
  have r := p.right 64875544 14543896 13231128 (by decide +kernel) (by decide +kernel)
  have l := p.left 131652016 131652016 131652016 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 23 10 123263408 123263408 8 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    apply p.branch l r 22 14 128 0 9240 1032
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact l.impossible.elim
    · intro r
      exact .inr (.inl (Within.widen p.dy r (by decide +kernel)))
  · intro r
    exact r.impossible.elim

theorem proof74 (p : Panel X Y u v 7 4) : Patterns X Y := by
  have r := p.right 64875544 14543896 13231128 (by decide +kernel) (by decide +kernel)
  have l := p.left 133131480 133131480 132869336 (by decide +kernel) (by decide +kernel)
  apply p.branch l r 4 15 132869320 132869320 12673040 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro l
    apply p.branch l r 6 15 132869256 132869256 12673040 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      apply p.branch l r 17 14 14773384 14773384 8208 0
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · intro l
        apply p.branch l r 21 15 12673152 0 12673040 0
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        · intro l
          exact l.impossible.elim
        · intro r
          exact r.impossible.elim
      · intro r
        exact r.impossible.elim
    · intro r
      exact r.impossible.elim
  · intro r
    exact r.impossible.elim

theorem proof75 (p : Panel X Y u v 7 5) : Patterns X Y := by
  have d : possible 7 5=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof76 (p : Panel X Y u v 7 6) : Patterns X Y := by
  have d : possible 7 6=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof77 (p : Panel X Y u v 7 7) : Patterns X Y := by
  have d : possible 7 7=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof78 (p : Panel X Y u v 7 8) : Patterns X Y := by
  have d : possible 7 8=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof83 (p : Panel X Y u v 8 3) : Patterns X Y := by
  have r := p.right 89040392 1544 1032 (by decide +kernel) (by decide +kernel)
  have l := p.left 131652016 131652016 131652016 (by decide +kernel) (by decide +kernel)
  exact .inr (.inl (Within.widen p.dy r (by decide +kernel)))

theorem proof84 (p : Panel X Y u v 8 4) : Patterns X Y := by
  have d : possible 8 4=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof85 (p : Panel X Y u v 8 5) : Patterns X Y := by
  have d : possible 8 5=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof86 (p : Panel X Y u v 8 6) : Patterns X Y := by
  have d : possible 8 6=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof87 (p : Panel X Y u v 8 7) : Patterns X Y := by
  have d : possible 8 7=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem proof88 (p : Panel X Y u v 8 8) : Patterns X Y := by
  have d : possible 8 8=false := by decide +kernel
  have g := p.fit.possible p.dx p.dy p.hx p.hy
  simp [d] at g

theorem catalogue (hu : 0<u) (hv : 0<v) (px : Period X u) (py : Period Y v)
    (dx : Digits 3 X) (dy : Digits 3 Y) (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (xx : ∃ i,X i=0) (yy : ∃ i,Y i=0) (h : Windows X Y 3) : Patterns X Y := by
  obtain ⟨a,ha,ea⟩ := anchor hu px nx dx xx
  obtain ⟨b,hb,eb⟩ := anchor hv py ny dy yy
  have p : Panel X Y u v a b := ⟨hu,hv,px,py,dx,dy,ha,hb,h⟩
  rcases ea with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases eb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact proof33 p
  · exact proof34 p
  · exact proof35 p
  · exact proof36 p
  · exact proof37 p
  · exact proof38 p
  · exact proof43 p
  · exact proof44 p
  · exact proof45 p
  · exact proof46 p
  · exact proof47 p
  · exact proof48 p
  · exact proof53 p
  · exact proof54 p
  · exact proof55 p
  · exact proof56 p
  · exact proof57 p
  · exact proof58 p
  · exact proof63 p
  · exact proof64 p
  · exact proof65 p
  · exact proof66 p
  · exact proof67 p
  · exact proof68 p
  · exact proof73 p
  · exact proof74 p
  · exact proof75 p
  · exact proof76 p
  · exact proof77 p
  · exact proof78 p
  · exact proof83 p
  · exact proof84 p
  · exact proof85 p
  · exact proof86 p
  · exact proof87 p
  · exact proof88 p

#print axioms catalogue
end Ribbon
