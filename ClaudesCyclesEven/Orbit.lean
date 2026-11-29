module

public import ClaudesCyclesEven.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ClaudesCycles

/-- A cyclic numbering for each color certifies the entire arc decomposition. -/
theorem decomposition_of_numbering {m n : ℕ} [NeZero m] (hm : 1 < m) (hn : 1 < n)
    (number : Fin 3 → Vertex m ≃ Fin n) (direction : Vertex m → Fin 3 → Fin 3)
    (partition : ∀ v b, ∃! c, direction v c = b)
    (advance : ∀ c v, number c (bumpAt (direction v c) v) = finRotate n (number c v)) :
    HasHamiltonianArcDecomposition m := by
  let rot := finRotate n
  let σ (c : Fin 3) := (number c).symm.permCongrHom rot
  have step (c) (v) : σ c v = bumpAt (direction v c) v := by
    apply (number c).injective
    simpa [σ, rot] using (advance c v).symm
  have moves (c) (v) : σ c v ≠ v := by
    have : Fact (1 < m) := ⟨hm⟩
    intro eq
    have h := congrFun ((step c v).symm.trans eq) (direction v c)
    simp [bumpAt] at h
  refine ⟨σ, fun c => ⟨fun v => ⟨_, (step c v).symm⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨a, ha, orbit⟩ := isCycle_finRotate_of_le hn
    refine ⟨(number c).symm a, moves _ _, fun y _ => ?_⟩
    have hrot : rot (number c y) ≠ number c y := by
      intro eq
      apply moves c y
      apply (number c).injective
      simpa [σ] using eq
    obtain ⟨k, hk⟩ := orbit hrot
    refine ⟨k, ?_⟩
    change (((number c).symm.permCongrHom rot) ^ k) _ = _
    rw [← map_zpow]
    simpa [rot] using congrArg (number c).symm hk
  · ext v
    simp [Equiv.Perm.mem_support, moves]
  · intro v b
    obtain ⟨c, hc, uniq⟩ := partition v b
    refine ⟨c, by simpa [hc] using step c v, fun d hd => uniq d ?_⟩
    by_contra ne
    have : Fact (1 < m) := ⟨hm⟩
    have h := congrFun ((step d v).symm.trans hd) b
    simp [bumpAt, Function.update_of_ne (Ne.symm ne)] at h

theorem vertex_cases {m : ℕ} (P : Vertex m → Prop)
    (cert : ∀ x y z, P ![x, y, z]) (v : Vertex m) : P v := by
  have eq : (![v 0, v 1, v 2] : Vertex m) = v := by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact cert _ _ _

end ClaudesCycles
