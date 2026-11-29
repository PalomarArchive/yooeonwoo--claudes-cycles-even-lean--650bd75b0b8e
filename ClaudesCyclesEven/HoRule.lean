module

public import ClaudesCyclesEven.Orbit
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ClaudesCycles.Ho

/-- The six permutations, named by the coordinate bumped by colors 0, 1, 2. -/
inductive Shape where
  | xyz | xzy | yxz | yzx | zxy | zyx
deriving DecidableEq

open Shape

def Shape.dir : Shape → Fin 3 → Fin 3
  | xyz => ![0,1,2]
  | xzy => ![0,2,1]
  | yxz => ![1,0,2]
  | yzx => ![1,2,0]
  | zxy => ![2,0,1]
  | zyx => ![2,1,0]

theorem Shape.cover (p : Shape) (b : Fin 3) : ∃! c, p.dir c = b := by
  cases p <;> fin_cases b <;> unfold ExistsUnique <;> decide

/-- Ho Boon Suan's penultimate layer. The integer arguments are ordinary
representatives, and the side length is twice the half-width h. -/
def penultimate (h i j : ℤ) : Shape :=
  let m := 2*h
  if i = 0 then
    if j = m-2 then zyx else if j = m-1 then yxz else xyz
  else if i = 1 then
    if j = m-2 then zxy else if j = m-1 then zyx else xyz
  else if i ≤ h-3 then
    if j = m-1-i then yxz else if j = m-1 then zyx else xyz
  else if h+2 ≤ i then
    if j = m-1-i then yxz else if j = m-2 then zyx else xyz
  else if i = h-2 then
    if j ≤ h then xzy else if j = h+1 then yzx
    else if j = m-2 then (if h%2 = 0 then xyz else yxz)
    else if j = m-1 then (if h%2 = 0 then zxy else xzy)
    else xyz
  else if i = h-1 ∨ i = h then
    if j = m-1-i then yzx
    else if j = m-2 then (if h%2 = 0 then xzy else zxy)
    else if j = m-1 then (if h%2 = 0 then zxy else xzy)
    else xzy
  else
    if j ≤ h-3 then xyz else if j = h-2 then yxz
    else if j ≤ m-3 then xzy else if j = m-2 then (if h%2 = 0 then yzx else zyx)
    else xyz

def terminal (h i : ℤ) : Shape := if i = h-1 ∨ i = h then zyx else yzx

variable {m : ℕ} [NeZero m]

def level (v : Vertex m) : ZMod m := v 0 + v 1 + v 2

def shape (h : ℕ) (v : Vertex m) : Shape :=
  if level v = -2 then penultimate h (v 0).val (v 1).val
  else if level v = -1 then terminal h (v 0).val else xyz

def step (h : ℕ) (c : Fin 3) (v : Vertex m) : Vertex m :=
  bumpAt ((shape h v).dir c) v

theorem level_bump (b : Fin 3) (v : Vertex m) : level (bumpAt b v) = level v + 1 := by
  fin_cases b <;> simp [level, bumpAt] <;> ring

theorem level_step (h : ℕ) (c : Fin 3) (v : Vertex m) :
    level (step h c v) = level v + 1 := level_bump _ _

theorem covers (hm : 1 < m) (h : ℕ) (v : Vertex m) (b : Fin 3) :
    ∃! c, step h c v = bumpAt b v := by
  have : Fact (1 < m) := ⟨hm⟩
  obtain ⟨c, hc, unique⟩ := (shape h v).cover b
  refine ⟨c, by simp [step, hc], fun d hd => unique d ?_⟩
  by_contra ne
  have eq := congrFun hd b
  simp [step, bumpAt, Function.update_of_ne (Ne.symm ne)] at eq

end ClaudesCycles.Ho
