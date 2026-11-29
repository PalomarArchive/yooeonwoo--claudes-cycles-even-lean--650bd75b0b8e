module

public import ClaudesCyclesEven.Return
public import ClaudesCyclesEven.Incoming

@[expose] public section

namespace ClaudesCycles.Ho
open Certificate

def goodReturn (c : Fin 3) : ℤ → ℤ → ℤ → Bool := ![pGood0,pGood1,pGood2] c

private theorem return_bound (h x y : ℤ) (c : Fin 3) (ok : goodReturn c h x y = true) :
    let X := nextX c h x y
    let Y := nextY c h x y
    (X = 0 ∧ Y = 0) ∨ earlier (key c h x y) (key c h X Y) := by
  fin_cases c <;> simpa [key, key0, key1, key2, earlier, goodReturn, nextX, nextY,
    pGood0, pGood1, pGood2, or_assoc] using ok

theorem construction {m : ℕ} [NeZero m] (h : ℕ) (hm : m = 2*h) (hh : 4 ≤ h)
    (incoming : ∀ c (x y : ℤ), 0 ≤ x → x < 2*(h : ℤ) → 0 ≤ y → y < 2*(h : ℤ) →
      goodIncoming c h x y = true)
    (good : ∀ c (x y : ℤ), 0 ≤ x → x < 2*(h : ℤ) → 0 ≤ y → y < 2*(h : ℤ) →
      goodReturn c h x y = true) : HasHamiltonianArcDecomposition m := by
  have bounds (x : ZMod m) : 0 ≤ rep x ∧ rep x < 2*(h : ℤ) := by
    have b := rep_bounds x
    omega
  apply decomposition_of_return h (by omega)
  · exact fun c => step_injective h hm c fun x y =>
      incoming c _ _ (bounds x).1 (bounds x).2 (bounds y).1 (bounds y).2
  · intro c v s
    let x := (plane c v).1
    let y := (plane c v).2
    obtain ⟨u,w⟩ := return_coordinates h hm hh c v s
    have ok := return_bound _ (rep x) (rep y) c
      (good c _ _ (bounds x).1 (bounds x).2 (bounds y).1 (bounds y).2)
    dsimp only at ok
    change nextX c h (rep x) (rep y) = _ at u
    change nextY c h (rep x) (rep y) = _ at w
    rw [u,w] at ok
    obtain ⟨a,b⟩ | inc := ok
    · left
      exact Prod.ext (rep_inj (b := 0) (by simpa [rep] using a))
        (rep_inj (b := 0) (by simpa [rep] using b))
    · exact Or.inr inc

end ClaudesCycles.Ho
