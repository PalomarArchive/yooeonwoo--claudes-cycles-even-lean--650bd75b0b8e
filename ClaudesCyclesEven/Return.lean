module

public import ClaudesCyclesEven.Coordinates

@[expose] public section

namespace ClaudesCycles.Ho
open Certificate

variable {m : ℕ} [NeZero m]

def nextX (c : Fin 3) : ℤ → ℤ → ℤ → ℤ := ![pNext00,pNext10,pNext20] c
def nextY (c : Fin 3) : ℤ → ℤ → ℤ → ℤ := ![pNext01,pNext11,pNext21] c
def firstI (h : ℤ) (c : Fin 3) (x y : ℤ) : ℤ :=
  ![pWrap (h+h) (-x-y-2), y, pWrap (h+h) (x+y)] c
def firstJ (h : ℤ) (c : Fin 3) (x y : ℤ) : ℤ :=
  ![x, pWrap (h+h) (-x-y-2), y] c

private theorem missing (h : ℕ) (hm : m = 2*h) (a b d : ZMod m) (sum : a+b+d = -2) :
    pWrap (h+h : ℤ) (-rep b-rep d-2) = rep a := by
  have mb : (m : ℤ) = h+h := by omega
  have bb := rep_bounds b
  have bd := rep_bounds d
  rw [← mb, wrap_rep _ (by omega) (by omega)]
  congr 1
  push_cast
  simp only [cast_rep]
  linear_combination -sum

private theorem ij (h : ℕ) (hm : m = 2*h) (c : Fin 3) (v : Vertex m) (s : level v = -2) :
    let x := rep (plane c v).1
    let y := rep (plane c v).2
    firstI h c x y = rep (v 0) ∧ firstJ h c x y = rep (v 1) := by
  unfold level at s
  fin_cases c
  · exact ⟨missing h hm _ _ _ s,rfl⟩
  · exact ⟨rfl,missing h hm (v 1) (v 2) (v 0) (by linear_combination s)⟩
  · change pWrap (h+h) (rep (v 0-v 1)+rep (v 1)) = _ ∧ _
    refine ⟨?_,rfl⟩
    have b := rep_bounds (v 0-v 1)
    have e := rep_bounds (v 1)
    rw [show (h+h : ℤ) = m by omega, wrap_rep _ (by omega) (by omega)]
    simp [cast_rep]

def inc (d i : Fin 3) : ℤ := if d = i then 1 else 0

private theorem bump_formula (d i : Fin 3) (v : Vertex m) :
    bumpAt d v i = v i + (inc d i : ℤ) := by
  by_cases p : d = i
  · subst d
    simp [bumpAt,inc]
  · simp [bumpAt, inc, p, Function.update_of_ne (Ne.symm p)]

private theorem center_test (h : ℕ) (hm : m = 2*h) (hh : 4 ≤ h) (i : ZMod m) (d : Fin 3) :
    (rep (i + (inc d 0 : ZMod m)) = (h : ℤ)-1 ∨ rep (i + (inc d 0 : ZMod m)) = h) ↔
    (rep i + inc d 0 = (h : ℤ)-1 ∨ rep i + inc d 0 = h) := by
  have b := rep_bounds i
  have e : inc d 0 = 0 ∨ inc d 0 = 1 := by by_cases e : d = 0 <;> simp [inc,e]
  have t := wrap_rep (m := m) (rep i+inc d 0) (by omega) (by omega)
  push_cast at t
  rw [cast_rep] at t
  rw [← t]
  simp only [pWrap,Bool.cond_decide]
  split_ifs <;> omega

def shift (c d e : Fin 3) : ℤ × ℤ :=
  let n (i : Fin 3) := inc d i + inc e i
  ![(n 1,n 2),(n 2,n 0),(n 0-n 1,n 1)] c

private theorem pair_step (c d e : Fin 3) (v : Vertex m) :
    let v' := bumpAt e (bumpAt d v)
    (plane c v').1 = (plane c v).1 + ((shift c d e).1 : ZMod m) ∧
    (plane c v').2 = (plane c v).2 + ((shift c d e).2 : ZMod m) := by
  fin_cases c <;> simp [plane, shift, bump_formula] <;> constructor <;> ring

private theorem shifted (h : ℕ) (hm : m = 2*h) (hh : 4 ≤ h) (u v : ZMod m) (a : ℤ)
    (e : v = u + (a : ZMod m)) (lo : -2 ≤ a) (hi : a ≤ 2) :
    pWrap (h+h : ℤ) (rep u+a) = rep v := by
  have b := rep_bounds u
  rw [show (h+h : ℤ) = m by omega, wrap_rep _ (by omega) (by omega)]
  simp [e]

private theorem shift_bounds (c d e : Fin 3) :
    -2 ≤ (shift c d e).1 ∧ (shift c d e).1 ≤ 2 ∧
    -2 ≤ (shift c d e).2 ∧ (shift c d e).2 ≤ 2 :=
  (by decide : ∀ c d e, -2 ≤ (shift c d e).1 ∧ (shift c d e).1 ≤ 2 ∧
    -2 ≤ (shift c d e).2 ∧ (shift c d e).2 ≤ 2) c d e

private theorem numeric_shift (H x y i j : ℤ) (c d e : Fin 3)
    (isI : firstI H c x y = i) (isJ : firstJ H c x y = j)
    (code : dirCode c H i j = (d.val : ℤ))
    (lastDir : e = (if i+inc d 0 = H-1 ∨ i+inc d 0 = H
      then Shape.zyx else Shape.yzx).dir c) :
    nextX c H x y = pWrap (H+H) (x+(shift c d e).1) ∧
    nextY c H x y = pWrap (H+H) (y+(shift c d e).2) := by
  fin_cases c <;> simp [firstI,firstJ,dirCode] at isI isJ code <;>
    subst i <;> subst j <;> fin_cases d <;>
    split at lastDir <;> subst e <;>
    simp_all [nextX,nextY,pNext00,pNext01,pNext10,pNext11,pNext20,pNext21,shift,inc,
      Shape.dir, Bool.cond_eq_ite]

/-- Compute the two nontrivial steps of a return, in the chart of each factor. -/
theorem return_coordinates (h : ℕ) (hm : m = 2*h) (hh : 4 ≤ h) (c : Fin 3) (v : Vertex m)
    (s : level v = -2) :
    let x := rep (plane c v).1
    let y := rep (plane c v).2
    let q := plane c (step h c (step h c v))
    nextX c h x y = rep q.1 ∧ nextY c h x y = rep q.2 := by
  let x := rep (plane c v).1
  let y := rep (plane c v).2
  let i := firstI h c x y
  let j := firstJ h c x y
  let d := (penultimate h i j).dir c
  let cen := i + inc d 0 = (h : ℤ)-1 ∨ i + inc d 0 = h
  let e := (if cen then Shape.zyx else Shape.yzx).dir c
  obtain ⟨ei,ej⟩ : i = rep (v 0) ∧ j = rep (v 1) := ij h hm c v s
  have st : step h c v = bumpAt d v := by simp [step,shape,s,d,ei,ej,rep]
  have lt : level (bumpAt d v) = -1 := by rw [level_bump,s]; ring
  have : Fact (1 < m) := ⟨by omega⟩
  have ne : (-1 : ZMod m) ≠ -2 := by
    intro w
    have eq : (1 : ZMod m) = 0 := by linear_combination w
    exact one_ne_zero eq
  have cs : (rep (bumpAt d v 0) = (h : ℤ)-1 ∨ rep (bumpAt d v 0) = h) ↔ cen := by
    rw [bump_formula,center_test h hm hh]
    simp [cen,ei]
  have acc : step h c (bumpAt d v) = bumpAt e (bumpAt d v) := by
    unfold step shape
    simp only [lt, ne, ite_false, ite_true]
    change bumpAt ((if rep (bumpAt d v 0) = (h : ℤ)-1 ∨ rep (bumpAt d v 0) = h
      then Shape.zyx else Shape.yzx).dir c) _ = _
    by_cases test : cen
    · simp [e, test, cs.mpr test]
    · simp [e, test, mt cs.mp test]
  obtain ⟨u1,u2⟩ := pair_step c d e v
  obtain ⟨l1,r1,l2,r2⟩ := shift_bounds c d e
  have q1 := shifted h hm hh _ _ _ u1 l1 r1
  have q2 := shifted h hm hh _ _ _ u2 l2 r2
  change nextX c h x y = _ ∧ nextY c h x y = _
  rw [st,acc,← q1,← q2]
  have code : dirCode c h i j = (d.val : ℤ) := dirCode_shape c h i j
  exact numeric_shift h x y i j c d e rfl rfl code rfl

end ClaudesCycles.Ho
