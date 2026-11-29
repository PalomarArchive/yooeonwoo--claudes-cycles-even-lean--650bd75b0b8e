module

public import ClaudesCyclesEven.Circuits
public import ClaudesCyclesEven.Fiber

@[expose] public section

namespace ClaudesCycles.Ho
open Certificate

variable {m : ℕ} [NeZero m]

def rep (a : ZMod m) : ℤ := a.val

theorem rep_bounds (a : ZMod m) : 0 ≤ rep a ∧ rep a < m := by
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr a.val_lt⟩

@[simp] theorem cast_rep (a : ZMod m) : ((rep a : ℤ) : ZMod m) = a := by simp [rep]

theorem rep_inj {a b : ZMod m} (e : rep a = rep b) : a = b := by
  simpa only [cast_rep] using congrArg (fun z : ℤ => (z : ZMod m)) e

theorem wrap_rep (n : ℤ) (lo : -(2*(m : ℤ)) ≤ n) (hi : n < 2*(m : ℤ)) :
    pWrap m n = rep (n : ZMod m) := by
  let M : ℤ := m
  have modzero : ((M : ℤ) : ZMod m) = 0 := by simp [M]
  have pos : 0 < M := by change (0 : ℤ) < (m : ℤ); exact_mod_cast NeZero.pos m
  have finish (z : ℤ) (a : 0 ≤ z) (b : z < M) (e : (z : ZMod m) = (n : ZMod m)) :
      z = rep (n : ZMod m) := by
    rw [← e]
    unfold rep
    rw [ZMod.val_intCast, Int.emod_eq_of_lt a b]
  change - (2*M) ≤ n at lo
  change n < 2*M at hi
  change pWrap M n = _
  simp only [pWrap, Bool.cond_decide]
  split <;> first | (apply finish <;> first | omega | push_cast; simp [modzero]) | skip
  all_goals split <;> first | (apply finish <;> first | omega | push_cast; simp [modzero]) | skip
  all_goals split <;> apply finish <;> first | omega | push_cast; simp [modzero]

theorem pDir_shape (h i j : ℤ) (c : Fin 3) :
    pDir h i j (Shape.xyz.dir c).val (Shape.xzy.dir c).val (Shape.yxz.dir c).val
      (Shape.yzx.dir c).val (Shape.zxy.dir c).val (Shape.zyx.dir c).val =
      (((penultimate h i j).dir c).val : ℤ) := by
  let f (s : Shape) : ℤ := (s.dir c).val
  change _ = f (penultimate h i j)
  simp only [pDir, penultimate, apply_ite f, two_mul, Bool.cond_eq_ite,
    decide_eq_true_eq, Bool.or_eq_true]
  rfl

def dirCode (c : Fin 3) : ℤ → ℤ → ℤ → ℤ := ![pD0,pD1,pD2] c

theorem dirCode_shape (c : Fin 3) (h i j : ℤ) :
    dirCode c h i j = (((penultimate h i j).dir c).val : ℤ) := by
  fin_cases c
  · exact pDir_shape h i j 0
  · exact pDir_shape h i j 1
  · exact pDir_shape h i j 2

theorem pred_rep (h : ℕ) (hm : m = 2*h) (a : ZMod m) :
    pPred h (rep a) = rep (a-1) := by
  have bound := rep_bounds a
  have pos := NeZero.pos m
  have b := wrap_rep (m := m) (rep a-1) (by omega) (by omega)
  push_cast at b
  rw [cast_rep] at b
  rw [← b]
  simp only [pPred,pWrap,Bool.cond_decide]
  split_ifs <;> omega

end ClaudesCycles.Ho
