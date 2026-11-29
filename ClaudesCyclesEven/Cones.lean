module

public import ClaudesCyclesEven.Affine
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace ClaudesCycles.Certificate

/-- Small gaps are fixed. Each remaining gap has a representative and an
independent nonnegative multiple of six. -/
def gap (cutoff : ℕ) (k : Fin (cutoff+6)) (d : Fin 3) : Form :=
  { k := k.val
    a := if cutoff ≤ k ∧ d = 0 then 1 else 0
    b := if cutoff ≤ k ∧ d = 1 then 1 else 0
    c := if cutoff ≤ k ∧ d = 2 then 1 else 0 }

private def index (cutoff n : ℕ) : Fin (cutoff+6) :=
  ⟨if n < cutoff then n else cutoff+(n-cutoff)%6, by split <;> omega⟩

private def params (cutoff a b c : ℕ) : Point :=
  ((a-cutoff)/6,(b-cutoff)/6,(c-cutoff)/6)

private theorem gaps (k a b c : ℕ) :
    (gap k (index k a) 0).eval (params k a b c) = a ∧
    (gap k (index k b) 1).eval (params k a b c) = b ∧
    (gap k (index k c) 2).eval (params k a b c) = c := by
  dsimp [gap, index, params, Form.eval]
  constructor
  · split_ifs <;> simp_all <;> omega
  constructor <;> split_ifs <;> simp_all <;> omega

/-- Fold each coordinate into a half-width square, then cut along its
antidiagonal. The resulting triangle has three nonnegative gaps. -/
def chart (a b c : Form) (upperX upperY across : Bool) : Form × Form × Form :=
  let h := (a.add b).add c
  let x := if across then a.add b else a
  let y := if across then b.add c else c
  (h, if upperX then x.add h else x, if upperY then y.add h else y)

theorem covers (cutoff : ℕ) (h x y : ℤ) (_hh : 0 < h)
    (hx : 0 ≤ x) (hx' : x < 2*h) (hy : 0 ≤ y) (hy' : y < 2*h) :
    ∃ a b c : Fin (cutoff+6), ∃ ux uy diag : Bool, ∃ t : Point,
      let z := chart (gap cutoff a 0) (gap cutoff b 1) (gap cutoff c 2) ux uy diag
      z.1.eval t = h ∧ z.2.1.eval t = x ∧ z.2.2.eval t = y := by
  let ux := decide (h ≤ x)
  let uy := decide (h ≤ y)
  let u := if ux then x-h else x
  let v := if uy then y-h else y
  have hu : 0 ≤ u ∧ u ≤ h := by simp only [u,ux,decide_eq_true_eq]; split <;> omega
  have hv : 0 ≤ v ∧ v ≤ h := by simp only [v,uy,decide_eq_true_eq]; split <;> omega
  have ex : (if ux then u+h else u) = x := by dsimp [u]; split <;> simp_all
  have ey : (if uy then v+h else v) = y := by dsimp [v]; split <;> simp_all
  suffices ∃ A B C : ℕ, ∃ diag : Bool, (A : ℤ)+B+C = h ∧
      (if diag then (A : ℤ)+B else A) = u ∧ (if diag then (B : ℤ)+C else C) = v by
    obtain ⟨A,B,C,d,eh,eu,ev⟩ := this
    obtain ⟨a,b,c⟩ := gaps cutoff A B C
    refine ⟨index cutoff A,index cutoff B,index cutoff C,ux,uy,d,params cutoff A B C,?_⟩
    cases hux : ux <;> cases huy : uy <;> cases d <;>
      simp_all [chart, eval_add]
  by_cases ord : u+v ≤ h
  · refine ⟨u.toNat,(h-u-v).toNat,v.toNat,false,?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · refine ⟨(h-v).toNat,(u+v-h).toNat,(h-u).toNat,true,?_⟩
    simp only [↓reduceIte]
    omega

/-- A point outside the square imposes no return-map obligation. -/
def guard (h x y : Num) (p : Flag) : Flag :=
  either (lt h (lit 4)) (either (le (add h h) x) (either (le (add h h) y) p))

def testCone (cutoff : ℕ) (p : Num → Num → Num → Flag) (a b c : Fin (cutoff+6))
    (ux uy diag : Bool) : Bool :=
  let z := chart (gap cutoff a 0) (gap cutoff b 1) (gap cutoff c 2) ux uy diag
  let H := num z.1
  let X := num z.2.1
  let Y := num z.2.2
  (guard H X Y (p H X Y)).known == some true

theorem of_cones (cutoff : ℕ) (p : Num → Num → Num → Flag) (q : ℤ → ℤ → ℤ → Bool)
    (eval : ∀ a b c t, (p a b c).test t = q (a.value t) (b.value t) (c.value t))
    (cert : ∀ a b c ux uy diag, testCone cutoff p a b c ux uy diag = true)
    (h x y : ℤ) (hh : 4 ≤ h) (hx : 0 ≤ x) (hx' : x < 2*h) (hy : 0 ≤ y) (hy' : y < 2*h) :
    q h x y = true := by
  obtain ⟨a,b,c,ux,uy,d,t,eh,ex,ey⟩ := covers cutoff h x y (by omega) hx hx' hy hy'
  let z := chart (gap cutoff a 0) (gap cutoff b 1) (gap cutoff c 2) ux uy d
  have ok := cert a b c ux uy d
  simp only [testCone, beq_iff_eq] at ok
  have val := (guard (num z.1) (num z.2.1) (num z.2.2) _).sound t true ok
  simp only [guard, either_test, le_test, lt_test, lit_value, add_value, eval, num] at val
  change z.1.eval t = h at eh
  change z.2.1.eval t = x at ex
  change z.2.2.eval t = y at ey
  change (decide (z.1.eval t < 4) || (decide (z.1.eval t + z.1.eval t ≤ z.2.1.eval t) ||
    (decide (z.1.eval t + z.1.eval t ≤ z.2.2.eval t) || q (z.1.eval t) (z.2.1.eval t) (z.2.2.eval t)))) = true at val
  rw [eh,ex,ey] at val
  simpa [show ¬h < 4 by omega, show ¬h+h ≤ x by omega, show ¬h+h ≤ y by omega] using val

end ClaudesCycles.Certificate
