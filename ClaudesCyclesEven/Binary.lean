module

public import ClaudesCyclesEven.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ClaudesCycles

namespace BinaryCube

/-- Antipodal vertices receive the same index on opposite sides of the cube. -/
private def side : Bool → Fin 4 → Vertex 2
  | false => ![![0,0,0], ![0,1,1], ![1,0,1], ![1,1,0]]
  | true  => ![![1,1,1], ![1,0,0], ![0,1,0], ![0,0,1]]

/-- The nine possible perfect matchings from one side to the other. -/
private def matching : Fin 9 → Fin 4 → Fin 4 :=
  ![![1, 0, 3, 2], ![1, 2, 3, 0], ![1, 3, 0, 2], ![2, 0, 3, 1], ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 2, 0, 1], ![3, 2, 1, 0]]

/-- The ordered partitions of the twelve arcs leaving one side. -/
private def partition : Fin 24 → Fin 3 → Fin 9 :=
  ![![0, 4, 8], ![0, 5, 7], ![0, 7, 5], ![0, 8, 4], ![1, 4, 6], ![1, 6, 4], ![2, 3, 8], ![2, 8, 3], ![3, 2, 8], ![3, 8, 2], ![4, 0, 8], ![4, 1, 6], ![4, 6, 1], ![4, 8, 0], ![5, 0, 7], ![5, 7, 0], ![6, 1, 4], ![6, 4, 1], ![7, 0, 5], ![7, 5, 0], ![8, 0, 4], ![8, 2, 3], ![8, 3, 2], ![8, 4, 0]]

private theorem classify (f : Fin 4 → Fin 4) (inj : Function.Injective f)
    (moves : ∀ i, f i ≠ i) : ∃ p, ∀ i, matching p i = f i := by
  have cert : ∀ a b c d : Fin 4, let g : Fin 4 → Fin 4 := ![a,b,c,d]
      (∀ i j, g i = g j → i = j) → (∀ i, g i ≠ i) → ∃ p, ∀ i, matching p i = g i := by
    decide
  have h : (![f 0, f 1, f 2, f 3] : Fin 4 → Fin 4) = f := by
    funext i
    fin_cases i <;> rfl
  specialize cert (f 0) (f 1) (f 2) (f 3)
  dsimp only at cert
  rw [h] at cert
  exact cert (fun _ _ eq => inj eq) moves

private theorem sidePartition (σ : Fin 3 → Equiv.Perm (Vertex 2))
    (hc : ∀ c, IsDirectedHamiltonianCycle cubeAdj (σ c))
    (cover : ∀ v : Vertex 2, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)
    (t : Bool) : ∃ k, ∀ c i, σ c (side t i) = side (!t) (matching (partition k c) i) := by
  have neighbor : ∀ (s : Bool) (i : Fin 4) (b : Fin 3),
      ∃ j : Fin 4, j ≠ i ∧ bumpAt b (side s i) = side (!s) j := by decide
  have distinct : ∀ (s : Bool) (i j : Fin 4), side s i = side s j → i = j := by decide
  have localMap (c : Fin 3) : ∃ p, ∀ i, σ c (side t i) = side (!t) (matching p i) := by
    have h (i : Fin 4) : ∃ j, j ≠ i ∧ σ c (side t i) = side (!t) j := by
      obtain ⟨b, hb⟩ := (hc c).1 (side t i)
      obtain ⟨j, hji, hj⟩ := neighbor t i b
      exact ⟨j, hji, hb.symm.trans hj⟩
    choose f hn hf using h
    obtain ⟨p, hp⟩ := classify f (fun i j hij => distinct t i j <| (σ c).injective <|
      (hf i).trans <| (congrArg (side (!t)) hij).trans (hf j).symm) hn
    exact ⟨p, fun i => hp i ▸ hf i⟩
  choose p hp using localMap
  have uniq (i : Fin 4) (c d : Fin 3) (eq : matching (p c) i = matching (p d) i) : c = d := by
    have e := (hp c i).trans ((congrArg (side (!t)) eq).trans (hp d i).symm)
    obtain ⟨b, hb⟩ := (hc c).1 (side t i)
    exact (cover (side t i) b).unique hb.symm (e.symm.trans hb.symm)
  have cert : ∀ a b d : Fin 9,
      (∀ i, matching a i ≠ matching b i ∧ matching a i ≠ matching d i ∧ matching b i ≠ matching d i) →
      ∃ k, partition k 0 = a ∧ partition k 1 = b ∧ partition k 2 = d := by decide
  obtain ⟨k, h0, h1, h2⟩ := cert (p 0) (p 1) (p 2) fun i =>
    ⟨fun e => (by decide : (0 : Fin 3) ≠ 1) (uniq i 0 1 e),
     fun e => (by decide : (0 : Fin 3) ≠ 2) (uniq i 0 2 e),
     fun e => (by decide : (1 : Fin 3) ≠ 2) (uniq i 1 2 e)⟩
  refine ⟨k, fun c i => ?_⟩
  have eq : partition k c = p c := by
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
  rw [eq]
  exact hp c i

/-- Every pair of side partitions has a color with a closed walk of length four. -/
private theorem obstruction : ∀ l r : Fin 24, ∃ c : Fin 3, ∃ i : Fin 4,
    let round j := matching (partition r c) (matching (partition l c) j)
    round (round i) = i := by decide

end BinaryCube

open BinaryCube in
theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  rintro ⟨σ, hc, cover⟩
  obtain ⟨l, hl⟩ := sidePartition σ hc cover false
  obtain ⟨r, hr⟩ := sidePartition σ hc cover true
  obtain ⟨c, i, hi⟩ := obstruction l r
  have short : (σ c ^ 4) (side false i) = side false i := by
    simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    simp only [hl, Bool.not_false, hr, Bool.not_true]
    exact congrArg (side false) hi
  have moved : σ c (side false i) ≠ side false i := Equiv.Perm.mem_support.mp <| by
    rw [(hc c).2.2]
    exact Finset.mem_univ _
  have divides := orderOf_dvd_of_pow_eq_one (((hc c).2.1.pow_eq_one_iff' moved).mpr short)
  rw [(hc c).2.1.orderOf, (hc c).2.2, Finset.card_univ] at divides
  have size : Fintype.card (Vertex 2) = 8 := by simp [Vertex, Fintype.card_pi]
  rw [size] at divides
  exact (by decide : ¬8 ∣ 4) divides

end ClaudesCycles
