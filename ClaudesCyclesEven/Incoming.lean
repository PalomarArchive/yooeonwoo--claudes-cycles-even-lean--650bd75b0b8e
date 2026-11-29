module

public import ClaudesCyclesEven.Coordinates

@[expose] public section

namespace ClaudesCycles.Ho
open Certificate

variable {m : ℕ} [NeZero m]

def unbump (b : Fin 3) (z : Vertex m) : Vertex m := Function.update z b (z b - 1)

theorem unbump_bump (b : Fin 3) (v : Vertex m) : unbump b (bumpAt b v) = v := by
  funext i
  by_cases e : i = b <;> simp [unbump, bumpAt, Function.update_apply, e]

omit [NeZero m] in
theorem level_unbump (b : Fin 3) (v : Vertex m) : level (unbump b v) = level v-1 := by
  fin_cases b <;> simp [level,unbump] <;> ring

def goodIncoming (c : Fin 3) : ℤ → ℤ → ℤ → Bool := ![pInject0,pInject1,pInject2] c

private theorem incoming_bound (h : ℤ) (c : Fin 3) (x y : ℤ)
    (ok : goodIncoming c h x y = true) :
    ¬ ((dirCode c h (pPred h x) y = 0 ∧ dirCode c h x (pPred h y) = 1) ∨
       (dirCode c h (pPred h x) y = 0 ∧ dirCode c h x y = 2) ∨
       (dirCode c h x (pPred h y) = 1 ∧ dirCode c h x y = 2)) := by
  fin_cases c <;> simp [goodIncoming, dirCode, pInject0, pInject1, pInject2, or_assoc] at ok ⊢ <;> tauto

theorem step_injective (h : ℕ) (hm : m = 2*h) (c : Fin 3)
    (cert : ∀ x y : ZMod m, goodIncoming c h (rep x) (rep y) = true) :
    Function.Injective (step (m := m) h c) := by
  intro u v same
  let z := step h c u
  let d := (shape h u).dir c
  let e := (shape h v).dir c
  have ud : unbump d z = u := unbump_bump _ _
  have ve : unbump e z = v := by
    change unbump e (step h c u) = v
    rw [same]
    exact unbump_bump _ _
  suffices d = e by rw [← ud, this, ve]
  have hd : (shape h (unbump d z)).dir c = d := by rw [ud]
  have he : (shape h (unbump e z)).dir c = e := by rw [ve]
  simp only [shape,level_unbump] at hd he
  by_cases pen : level z-1 = -2
  · simp only [pen, ite_true] at hd he
    have translate (q : Fin 3) (hq : (penultimate h ((unbump q z) 0).val
        ((unbump q z) 1).val).dir c = q) :
        dirCode c h (if q = 0 then pPred h (rep (z 0)) else rep (z 0))
          (if q = 1 then pPred h (rep (z 1)) else rep (z 1)) = (q.val : ℤ) := by
      rw [dirCode_shape, pred_rep h hm, pred_rep h hm]
      have val := congrArg (fun b : Fin 3 => (b.val : ℤ)) hq
      fin_cases q <;> simpa [unbump,rep] using val
    have hd' := translate d hd
    have he' := translate e he
    have no := incoming_bound _ _ _ _ (cert (z 0) (z 1))
    clear hd he translate
    revert hd' he'
    generalize d = a
    generalize e = b
    fin_cases a <;> fin_cases b <;> simp_all <;> tauto
  · simp only [pen, ite_false] at hd he
    by_cases last : level z-1 = -1
    · simp only [last,ite_true] at hd he
      have uniq (i : Fin 3) (hi : (terminal h ((unbump i z) 0).val).dir c = i) :
          (terminal h (z 0).val).dir c = i := by
        fin_cases i
        · fin_cases c <;> unfold terminal at hi ⊢ <;> split at hi <;> split <;>
            first | rfl | contradiction
        · simpa [unbump] using hi
        · simpa [unbump] using hi
      exact (uniq d hd).symm.trans (uniq e he)
    · simp only [last,ite_false] at hd he
      exact hd.symm.trans he

end ClaudesCycles.Ho
