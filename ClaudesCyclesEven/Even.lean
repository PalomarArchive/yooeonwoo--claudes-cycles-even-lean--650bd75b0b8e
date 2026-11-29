module

public import ClaudesCyclesEven.Construction
public import ClaudesCyclesEven.CheckGood0
public import ClaudesCyclesEven.CheckGood1
public import ClaudesCyclesEven.CheckGood2
public import ClaudesCyclesEven.CheckInject0
public import ClaudesCyclesEven.CheckInject1
public import ClaudesCyclesEven.CheckInject2
public import ClaudesCyclesEven.Table4
public import ClaudesCyclesEven.Table6

@[expose] public section

namespace ClaudesCycles

open Certificate Ho in
private theorem large_even {m : ℕ} [NeZero m] (h : ℕ) (hm : m = 2*h) (hh : 4 ≤ h) :
    HasHamiltonianArcDecomposition m := by
  apply construction h hm hh
  · intro c x y hx hx' hy hy'
    have b : (4 : ℤ) ≤ h := by exact_mod_cast hh
    fin_cases c
    · exact verifiedInject0 _ _ _ b hx hx' hy hy'
    · exact verifiedInject1 _ _ _ b hx hx' hy hy'
    · exact verifiedInject2 _ _ _ b hx hx' hy hy'
  · intro c x y hx hx' hy hy'
    have b : (4 : ℤ) ≤ h := by exact_mod_cast hh
    fin_cases c
    · exact verifiedGood0 _ _ _ b hx hx' hy hy'
    · exact verifiedGood1 _ _ _ b hx hx' hy hy'
    · exact verifiedGood2 _ _ _ b hx hx' hy hy'

theorem cube_hamiltonian_arc_decomposition_even :
    ∀ᵉ (m : ℕ) (_ : NeZero m) (_ : Even m) (_ : 2 < m),
      HasHamiltonianArcDecomposition m := by
  intro m inst even gt
  obtain ⟨h, eq⟩ := even
  by_cases four : m = 4
  · subst four
    exact decomposition_4
  by_cases six : m = 6
  · subst six
    exact decomposition_6
  exact large_even h (by omega) (by omega)

end ClaudesCycles
