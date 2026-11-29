module

public import ClaudesCyclesEven.Circuits
public import ClaudesCyclesEven.Cones
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ClaudesCycles.Certificate

set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

private theorem slice00 : ∀ c ux uy d, testCone 3 spInject2 0 0 c ux uy d = true := by
  decide +kernel

private theorem slice01 : ∀ c ux uy d, testCone 3 spInject2 0 1 c ux uy d = true := by
  decide +kernel

private theorem slice02 : ∀ c ux uy d, testCone 3 spInject2 0 2 c ux uy d = true := by
  decide +kernel

private theorem slice03 : ∀ c ux uy d, testCone 3 spInject2 0 3 c ux uy d = true := by
  decide +kernel

private theorem slice04 : ∀ c ux uy d, testCone 3 spInject2 0 4 c ux uy d = true := by
  decide +kernel

private theorem slice05 : ∀ c ux uy d, testCone 3 spInject2 0 5 c ux uy d = true := by
  decide +kernel

private theorem slice06 : ∀ c ux uy d, testCone 3 spInject2 0 6 c ux uy d = true := by
  decide +kernel

private theorem slice07 : ∀ c ux uy d, testCone 3 spInject2 0 7 c ux uy d = true := by
  decide +kernel

private theorem slice08 : ∀ c ux uy d, testCone 3 spInject2 0 8 c ux uy d = true := by
  decide +kernel

private theorem row0 : ∀ b c ux uy d, testCone 3 spInject2 0 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice00
  · exact slice01
  · exact slice02
  · exact slice03
  · exact slice04
  · exact slice05
  · exact slice06
  · exact slice07
  · exact slice08

private theorem slice10 : ∀ c ux uy d, testCone 3 spInject2 1 0 c ux uy d = true := by
  decide +kernel

private theorem slice11 : ∀ c ux uy d, testCone 3 spInject2 1 1 c ux uy d = true := by
  decide +kernel

private theorem slice12 : ∀ c ux uy d, testCone 3 spInject2 1 2 c ux uy d = true := by
  decide +kernel

private theorem slice13 : ∀ c ux uy d, testCone 3 spInject2 1 3 c ux uy d = true := by
  decide +kernel

private theorem slice14 : ∀ c ux uy d, testCone 3 spInject2 1 4 c ux uy d = true := by
  decide +kernel

private theorem slice15 : ∀ c ux uy d, testCone 3 spInject2 1 5 c ux uy d = true := by
  decide +kernel

private theorem slice16 : ∀ c ux uy d, testCone 3 spInject2 1 6 c ux uy d = true := by
  decide +kernel

private theorem slice17 : ∀ c ux uy d, testCone 3 spInject2 1 7 c ux uy d = true := by
  decide +kernel

private theorem slice18 : ∀ c ux uy d, testCone 3 spInject2 1 8 c ux uy d = true := by
  decide +kernel

private theorem row1 : ∀ b c ux uy d, testCone 3 spInject2 1 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice10
  · exact slice11
  · exact slice12
  · exact slice13
  · exact slice14
  · exact slice15
  · exact slice16
  · exact slice17
  · exact slice18

private theorem slice20 : ∀ c ux uy d, testCone 3 spInject2 2 0 c ux uy d = true := by
  decide +kernel

private theorem slice21 : ∀ c ux uy d, testCone 3 spInject2 2 1 c ux uy d = true := by
  decide +kernel

private theorem slice22 : ∀ c ux uy d, testCone 3 spInject2 2 2 c ux uy d = true := by
  decide +kernel

private theorem slice23 : ∀ c ux uy d, testCone 3 spInject2 2 3 c ux uy d = true := by
  decide +kernel

private theorem slice24 : ∀ c ux uy d, testCone 3 spInject2 2 4 c ux uy d = true := by
  decide +kernel

private theorem slice25 : ∀ c ux uy d, testCone 3 spInject2 2 5 c ux uy d = true := by
  decide +kernel

private theorem slice26 : ∀ c ux uy d, testCone 3 spInject2 2 6 c ux uy d = true := by
  decide +kernel

private theorem slice27 : ∀ c ux uy d, testCone 3 spInject2 2 7 c ux uy d = true := by
  decide +kernel

private theorem slice28 : ∀ c ux uy d, testCone 3 spInject2 2 8 c ux uy d = true := by
  decide +kernel

private theorem row2 : ∀ b c ux uy d, testCone 3 spInject2 2 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice20
  · exact slice21
  · exact slice22
  · exact slice23
  · exact slice24
  · exact slice25
  · exact slice26
  · exact slice27
  · exact slice28

private theorem slice30 : ∀ c ux uy d, testCone 3 spInject2 3 0 c ux uy d = true := by
  decide +kernel

private theorem slice31 : ∀ c ux uy d, testCone 3 spInject2 3 1 c ux uy d = true := by
  decide +kernel

private theorem slice32 : ∀ c ux uy d, testCone 3 spInject2 3 2 c ux uy d = true := by
  decide +kernel

private theorem slice33 : ∀ c ux uy d, testCone 3 spInject2 3 3 c ux uy d = true := by
  decide +kernel

private theorem slice34 : ∀ c ux uy d, testCone 3 spInject2 3 4 c ux uy d = true := by
  decide +kernel

private theorem slice35 : ∀ c ux uy d, testCone 3 spInject2 3 5 c ux uy d = true := by
  decide +kernel

private theorem slice36 : ∀ c ux uy d, testCone 3 spInject2 3 6 c ux uy d = true := by
  decide +kernel

private theorem slice37 : ∀ c ux uy d, testCone 3 spInject2 3 7 c ux uy d = true := by
  decide +kernel

private theorem slice38 : ∀ c ux uy d, testCone 3 spInject2 3 8 c ux uy d = true := by
  decide +kernel

private theorem row3 : ∀ b c ux uy d, testCone 3 spInject2 3 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice30
  · exact slice31
  · exact slice32
  · exact slice33
  · exact slice34
  · exact slice35
  · exact slice36
  · exact slice37
  · exact slice38

private theorem slice40 : ∀ c ux uy d, testCone 3 spInject2 4 0 c ux uy d = true := by
  decide +kernel

private theorem slice41 : ∀ c ux uy d, testCone 3 spInject2 4 1 c ux uy d = true := by
  decide +kernel

private theorem slice42 : ∀ c ux uy d, testCone 3 spInject2 4 2 c ux uy d = true := by
  decide +kernel

private theorem slice43 : ∀ c ux uy d, testCone 3 spInject2 4 3 c ux uy d = true := by
  decide +kernel

private theorem slice44 : ∀ c ux uy d, testCone 3 spInject2 4 4 c ux uy d = true := by
  decide +kernel

private theorem slice45 : ∀ c ux uy d, testCone 3 spInject2 4 5 c ux uy d = true := by
  decide +kernel

private theorem slice46 : ∀ c ux uy d, testCone 3 spInject2 4 6 c ux uy d = true := by
  decide +kernel

private theorem slice47 : ∀ c ux uy d, testCone 3 spInject2 4 7 c ux uy d = true := by
  decide +kernel

private theorem slice48 : ∀ c ux uy d, testCone 3 spInject2 4 8 c ux uy d = true := by
  decide +kernel

private theorem row4 : ∀ b c ux uy d, testCone 3 spInject2 4 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice40
  · exact slice41
  · exact slice42
  · exact slice43
  · exact slice44
  · exact slice45
  · exact slice46
  · exact slice47
  · exact slice48

private theorem slice50 : ∀ c ux uy d, testCone 3 spInject2 5 0 c ux uy d = true := by
  decide +kernel

private theorem slice51 : ∀ c ux uy d, testCone 3 spInject2 5 1 c ux uy d = true := by
  decide +kernel

private theorem slice52 : ∀ c ux uy d, testCone 3 spInject2 5 2 c ux uy d = true := by
  decide +kernel

private theorem slice53 : ∀ c ux uy d, testCone 3 spInject2 5 3 c ux uy d = true := by
  decide +kernel

private theorem slice54 : ∀ c ux uy d, testCone 3 spInject2 5 4 c ux uy d = true := by
  decide +kernel

private theorem slice55 : ∀ c ux uy d, testCone 3 spInject2 5 5 c ux uy d = true := by
  decide +kernel

private theorem slice56 : ∀ c ux uy d, testCone 3 spInject2 5 6 c ux uy d = true := by
  decide +kernel

private theorem slice57 : ∀ c ux uy d, testCone 3 spInject2 5 7 c ux uy d = true := by
  decide +kernel

private theorem slice58 : ∀ c ux uy d, testCone 3 spInject2 5 8 c ux uy d = true := by
  decide +kernel

private theorem row5 : ∀ b c ux uy d, testCone 3 spInject2 5 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice50
  · exact slice51
  · exact slice52
  · exact slice53
  · exact slice54
  · exact slice55
  · exact slice56
  · exact slice57
  · exact slice58

private theorem slice60 : ∀ c ux uy d, testCone 3 spInject2 6 0 c ux uy d = true := by
  decide +kernel

private theorem slice61 : ∀ c ux uy d, testCone 3 spInject2 6 1 c ux uy d = true := by
  decide +kernel

private theorem slice62 : ∀ c ux uy d, testCone 3 spInject2 6 2 c ux uy d = true := by
  decide +kernel

private theorem slice63 : ∀ c ux uy d, testCone 3 spInject2 6 3 c ux uy d = true := by
  decide +kernel

private theorem slice64 : ∀ c ux uy d, testCone 3 spInject2 6 4 c ux uy d = true := by
  decide +kernel

private theorem slice65 : ∀ c ux uy d, testCone 3 spInject2 6 5 c ux uy d = true := by
  decide +kernel

private theorem slice66 : ∀ c ux uy d, testCone 3 spInject2 6 6 c ux uy d = true := by
  decide +kernel

private theorem slice67 : ∀ c ux uy d, testCone 3 spInject2 6 7 c ux uy d = true := by
  decide +kernel

private theorem slice68 : ∀ c ux uy d, testCone 3 spInject2 6 8 c ux uy d = true := by
  decide +kernel

private theorem row6 : ∀ b c ux uy d, testCone 3 spInject2 6 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice60
  · exact slice61
  · exact slice62
  · exact slice63
  · exact slice64
  · exact slice65
  · exact slice66
  · exact slice67
  · exact slice68

private theorem slice70 : ∀ c ux uy d, testCone 3 spInject2 7 0 c ux uy d = true := by
  decide +kernel

private theorem slice71 : ∀ c ux uy d, testCone 3 spInject2 7 1 c ux uy d = true := by
  decide +kernel

private theorem slice72 : ∀ c ux uy d, testCone 3 spInject2 7 2 c ux uy d = true := by
  decide +kernel

private theorem slice73 : ∀ c ux uy d, testCone 3 spInject2 7 3 c ux uy d = true := by
  decide +kernel

private theorem slice74 : ∀ c ux uy d, testCone 3 spInject2 7 4 c ux uy d = true := by
  decide +kernel

private theorem slice75 : ∀ c ux uy d, testCone 3 spInject2 7 5 c ux uy d = true := by
  decide +kernel

private theorem slice76 : ∀ c ux uy d, testCone 3 spInject2 7 6 c ux uy d = true := by
  decide +kernel

private theorem slice77 : ∀ c ux uy d, testCone 3 spInject2 7 7 c ux uy d = true := by
  decide +kernel

private theorem slice78 : ∀ c ux uy d, testCone 3 spInject2 7 8 c ux uy d = true := by
  decide +kernel

private theorem row7 : ∀ b c ux uy d, testCone 3 spInject2 7 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice70
  · exact slice71
  · exact slice72
  · exact slice73
  · exact slice74
  · exact slice75
  · exact slice76
  · exact slice77
  · exact slice78

private theorem slice80 : ∀ c ux uy d, testCone 3 spInject2 8 0 c ux uy d = true := by
  decide +kernel

private theorem slice81 : ∀ c ux uy d, testCone 3 spInject2 8 1 c ux uy d = true := by
  decide +kernel

private theorem slice82 : ∀ c ux uy d, testCone 3 spInject2 8 2 c ux uy d = true := by
  decide +kernel

private theorem slice83 : ∀ c ux uy d, testCone 3 spInject2 8 3 c ux uy d = true := by
  decide +kernel

private theorem slice84 : ∀ c ux uy d, testCone 3 spInject2 8 4 c ux uy d = true := by
  decide +kernel

private theorem slice85 : ∀ c ux uy d, testCone 3 spInject2 8 5 c ux uy d = true := by
  decide +kernel

private theorem slice86 : ∀ c ux uy d, testCone 3 spInject2 8 6 c ux uy d = true := by
  decide +kernel

private theorem slice87 : ∀ c ux uy d, testCone 3 spInject2 8 7 c ux uy d = true := by
  decide +kernel

private theorem slice88 : ∀ c ux uy d, testCone 3 spInject2 8 8 c ux uy d = true := by
  decide +kernel

private theorem row8 : ∀ b c ux uy d, testCone 3 spInject2 8 b c ux uy d = true := by
  intro b
  fin_cases b
  · exact slice80
  · exact slice81
  · exact slice82
  · exact slice83
  · exact slice84
  · exact slice85
  · exact slice86
  · exact slice87
  · exact slice88

theorem verifiedInject2 (h x y : ℤ) (hh : 4 ≤ h) (hx : 0 ≤ x) (hx' : x < 2*h)
    (hy : 0 ≤ y) (hy' : y < 2*h) : pInject2 h x y = true := by
  apply of_cones 3 spInject2 _ eval_pInject2 _ h x y hh hx hx' hy hy'
  intro a
  fin_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8

end ClaudesCycles.Certificate
