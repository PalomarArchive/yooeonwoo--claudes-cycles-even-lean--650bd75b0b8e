module

public import ClaudesCyclesEven.Ranks
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ClaudesCycles.Ho

variable {m : ℕ} [NeZero m]

/-- Coordinates that stay fixed while the color follows its bulk direction. -/
def plane (c : Fin 3) (v : Vertex m) : ZMod m × ZMod m :=
  ![(v 1, v 2), (v 2, v 0), (v 0-v 1, v 1)] c

theorem plane_bulk (c : Fin 3) (v : Vertex m) : plane c (bumpAt c v) = plane c v := by
  fin_cases c <;> simp [plane, bumpAt]

omit [NeZero m] in
theorem plane_origin (c : Fin 3) (v : Vertex m) (s : level v = 0)
    (p : plane c v = (0,0)) : v = 0 := by
  have x := congrArg Prod.fst p
  have y := congrArg Prod.snd p
  unfold level at s
  fin_cases c <;> simp [plane] at x y <;>
    funext i <;> fin_cases i <;> simp_all

def key (c : Fin 3) (h x y : ℤ) : Key := ![key0, key1, key2] c h x y

def fiberKey (h : ℕ) (c : Fin 3) (v : Vertex m) : Key :=
  key c h (plane c v).1.val (plane c v).2.val

private def precedes (a b : Key × ℕ) : Prop :=
  earlier a.1 b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private theorem precedes_trans {a b c : Key × ℕ} (ab : precedes a b) (bc : precedes b c) :
    precedes a c := by
  rcases ab with ab | ⟨ab,hab⟩ <;> rcases bc with bc | ⟨bc,hbc⟩
  · exact Or.inl (earlier_trans ab bc)
  · exact Or.inl (bc ▸ ab)
  · exact Or.inl (ab ▸ bc)
  · exact Or.inr ⟨ab.trans bc, lt_trans hab hbc⟩

private theorem reach_of_progress {V : Type*} [Fintype V] (σ : Equiv.Perm V)
    (base : V) (k : V → Key × ℕ)
    (progress : ∀ v, ¬ σ.SameCycle base v → precedes (k v) (k (σ v))) (v : V) :
    σ.SameCycle base v := by
  by_contra bad
  have badPow (n : ℕ) : ¬ σ.SameCycle base ((σ ^ n) v) := fun e => bad e.of_pow_right
  have forward (n : ℕ) : precedes (k v) (k ((σ ^ (n+1)) v)) := by
    induction n with
    | zero => simpa using progress v bad
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact precedes_trans ih (progress _ (badPow _))
  have pos := orderOf_pos σ
  have e := forward (orderOf σ - 1)
  rw [Nat.sub_add_cancel pos, pow_orderOf_eq_one, Equiv.Perm.one_apply] at e
  rcases e with h | ⟨_, h⟩
  · exact earlier_irrefl _ h
  · exact (lt_irrefl _) h

private theorem level_rises (hm : 1 < m) {s : ZMod m} (h : s ≠ -1) :
    s.val < (s+1).val := by
  have : Fact (1 < m) := ⟨hm⟩
  have lt := s.val_lt
  have nz : s+1 ≠ 0 := by intro eq; exact h (eq_neg_of_add_eq_zero_left eq)
  have bound : s.val+1 < m := by
    by_contra! large
    have eq : s.val+1 = m := by omega
    apply nz
    apply (ZMod.val_injective m)
    simp [ZMod.val_add, ZMod.val_one, eq]
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt bound]
  omega

/-- Reduction to the two exceptional layers. The final layer is assigned phase
zero of the next fiber excursion. This lets a strict increase on the return
map exclude every orbit disjoint from the origin. -/
theorem decomposition_of_return (h : ℕ) (hm : 2 < m)
    (inj : ∀ c, Function.Injective (step (m := m) h c))
    (returns : ∀ c (v : Vertex m), level v = -2 →
      let w := step h c (step h c v)
      plane c w = (0,0) ∨ earlier (fiberKey h c v) (fiberKey h c w)) :
    HasHamiltonianArcDecomposition m := by
  have hm' : 1 < m := by omega
  have : Fact (1 < m) := ⟨hm'⟩
  let σ (c : Fin 3) : Equiv.Perm (Vertex m) := Equiv.ofBijective (step (m := m) h c) (inj c).bijective_of_finite
  have eq (c) (v) : σ c v = step h c v := rfl
  have moved (c) (v) : σ c v ≠ v := by
    intro fixed
    have s := level_step h c v
    rw [← eq, fixed] at s
    simp at s
  refine ⟨σ, fun c => ⟨fun _ => ⟨_, rfl⟩, ?_, ?_⟩, fun v b => covers hm' h v b⟩
  · let f := step (m := m) h c
    let k (v : Vertex m) : Key × ℕ :=
      if level v = -1 then (fiberKey h c (f v), 0) else (fiberKey h c v, (level v).val+1)
    refine ⟨0, moved c 0, fun v _ => reach_of_progress (σ c) 0 k ?_ v⟩
    intro u bad
    have lev (z) : level (f z) = level z + 1 := level_step h c z
    change precedes (k u) (k (f u))
    by_cases s : level u = -2
    · have t : level (f u) = -1 := by rw [lev, s]; ring
      have n : level u ≠ -1 := by
        intro e
        have z : (1 : ZMod m) = 0 := by linear_combination s-e
        exact one_ne_zero z
      obtain hit | inc := returns c u s
      · exfalso
        apply bad
        have zero := plane_origin c (f (f u)) (by rw [lev, t]; simp) hit
        have same : (σ c).SameCycle 0 ((σ c) ((σ c) u)) := by
          change (σ c).SameCycle 0 (f (f u))
          rw [zero]
        exact same.of_apply_right.of_apply_right
      · simp only [k, n, t, ite_true, ite_false]
        exact Or.inl inc
    · by_cases last : level u = -1
      · have z : level (f u) = 0 := by rw [lev, last]; simp
        have n : level (f u) ≠ -1 := by simp [z]
        simp only [k, last, n, ite_true, ite_false]
        exact Or.inr ⟨rfl, Nat.zero_lt_succ _⟩
      · have n : level (f u) ≠ -1 := by
          intro e
          rw [lev] at e
          apply s
          linear_combination e
        have bulk : f u = bumpAt c u := by
          change bumpAt ((shape h u).dir c) u = bumpAt c u
          simp only [shape, s, last, ite_false]
          congr 1
          fin_cases c <;> rfl
        have p : plane c (f u) = plane c u := by rw [bulk, plane_bulk]
        simp only [k, last, n, ite_false]
        exact Or.inr ⟨by simp [fiberKey, p], by rw [lev]; exact Nat.succ_lt_succ (level_rises hm' last)⟩
  · ext v
    simp [Equiv.Perm.mem_support, moved]

end ClaudesCycles.Ho
