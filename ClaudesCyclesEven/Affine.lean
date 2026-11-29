module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace ClaudesCycles.Certificate

/-- An affine function of three nonnegative parameters, with variable
coefficients divisible by six so that residues modulo two and three are fixed. -/
structure Form where
  k : ℤ
  a : ℤ := 0
  b : ℤ := 0
  c : ℤ := 0
deriving DecidableEq, Inhabited

abbrev Point := ℕ × ℕ × ℕ

def Form.eval (f : Form) (t : Point) : ℤ := f.k + 6*(f.a*t.1+f.b*t.2.1+f.c*t.2.2)
def Form.const (k : ℤ) : Form := { k }
def Form.add (u v : Form) : Form := ⟨u.k+v.k,u.a+v.a,u.b+v.b,u.c+v.c⟩
def Form.neg (u : Form) : Form := ⟨-u.k,-u.a,-u.b,-u.c⟩
def Form.sub (u v : Form) := u.add v.neg

theorem eval_const (k : ℤ) (t) : (Form.const k).eval t = k := by simp [Form.const, Form.eval]
theorem eval_add (a b : Form) (t) : (a.add b).eval t = a.eval t + b.eval t := by
  unfold Form.add Form.eval
  ring
theorem eval_neg (a : Form) (t) : a.neg.eval t = -a.eval t := by
  unfold Form.neg Form.eval
  ring
theorem eval_sub (a b : Form) (t) : (a.sub b).eval t = a.eval t - b.eval t := by
  simp [Form.sub, eval_add, eval_neg, sub_eq_add_neg]

def Form.nonneg (f : Form) : Bool := decide (0 ≤ f.k ∧ 0 ≤ f.a ∧ 0 ≤ f.b ∧ 0 ≤ f.c)

theorem Form.nonneg_eval {f : Form} (h : f.nonneg = true) (t : Point) : 0 ≤ f.eval t := by
  obtain ⟨hk, ha, hb, hc⟩ := of_decide_eq_true h
  unfold Form.eval
  positivity

/-- An integer assertion with its truth value at every point of a cone. -/
structure Flag where
  test : Point → Bool
  known : Option Bool
  sound : ∀ t b, known = some b → test t = b

/-- An integer quantity with an optional affine expression valid on the cone. -/
structure Num where
  value : Point → ℤ
  form : Option Form
  sound : ∀ t f, form = some f → value t = f.eval t

def num (f : Form) : Num := ⟨f.eval, some f, fun _ _ e => congrArg (fun g => Form.eval g _) (Option.some.inj e)⟩

def lit (z : ℤ) : Num := ⟨fun _ => z, some (.const z), by
  intro t f e
  cases e
  exact (eval_const _ _).symm⟩

def add (u v : Num) : Num where
  value t := u.value t + v.value t
  form := do return (← u.form).add (← v.form)
  sound := by
    intro t f e
    cases a : u.form with
    | none => simp [a] at e
    | some g =>
      cases b : v.form with
      | none => simp [a,b] at e
      | some j =>
        simp [a,b] at e
        simp [← e, eval_add, u.sound t _ a, v.sound t _ b]

def neg (u : Num) : Num where
  value t := -u.value t
  form := u.form.map Form.neg
  sound := by
    intro t f e
    cases a : u.form with
    | none => simp [a] at e
    | some g =>
      simp [a] at e
      simp [← e, eval_neg, u.sound t _ a]

def sub (u v : Num) : Num := add u (neg v)

def rem (d : ℤ) (hd : d ∣ 6) (u : Num) : Num where
  value t := u.value t % d
  form := u.form.map (fun f => .const (f.k % d))
  sound := by
    intro t f e
    cases a : u.form with
    | none => simp [a] at e
    | some g =>
      simp [a] at e
      rw [← e, eval_const, u.sound _ _ a, Form.eval]
      obtain ⟨k, hk⟩ := hd
      rw [hk, mul_assoc, Int.add_mul_emod_self_left]

def constFlag (b : Bool) : Flag := ⟨fun _ => b, some b, fun _ _ e => Option.some.inj e⟩

def geZero (u : Num) : Flag where
  test t := decide (0 ≤ u.value t)
  known := do
    let f ← u.form
    if f.nonneg then return true
    if (f.neg.add (.const (-1))).nonneg then return false
    none
  sound := by
    intro t b e
    cases a : u.form with
    | none => simp [a] at e
    | some f =>
      rw [a] at e
      change (if f.nonneg then some true else if (f.neg.add (.const (-1))).nonneg then some false else none) = some b at e
      split at e
      · cases e
        simp [u.sound t _ a, Form.nonneg_eval ‹_› t]
      · split at e
        · cases e
          have h := Form.nonneg_eval (f := f.neg.add (.const (-1))) ‹_› t
          rw [eval_add, eval_neg, eval_const] at h
          simp [u.sound t _ a, show ¬0 ≤ f.eval t by omega]
        · contradiction

def flip (p : Flag) : Flag where
  test t := !(p.test t)
  known := p.known.map not
  sound := by
    intro t b e
    cases a : p.known with
    | none => simp [a] at e
    | some d => simpa [a, p.sound t _ a] using e

/-- Three-valued conjunction can certify false even when only its second
argument has a known truth value. -/
def both (p q : Flag) : Flag where
  test t := p.test t && q.test t
  known := match p.known with
    | some false => some false
    | some true => q.known
    | none => if q.known = some false then some false else none
  sound := by
    intro t b e
    cases a : p.known with
    | none =>
      simp only [a] at e
      split at e
      · cases e
        simp [q.sound t false ‹_›]
      · contradiction
    | some d =>
      cases d <;> simp_all [p.sound t _ a, q.sound]

def either (p q : Flag) : Flag := flip (both (flip p) (flip q))
def le (u v : Num) := geZero (sub v u)
def lt (u v : Num) := flip (le v u)
def eqN (u v : Num) := both (le u v) (le v u)

def pick (p : Flag) (u v : Num) : Num where
  value t := bif p.test t then u.value t else v.value t
  form := match p.known with
    | some true => u.form
    | some false => v.form
    | none => if u.form = v.form then u.form else none
  sound := by
    intro t f e
    cases a : p.known with
    | none =>
      simp only [a] at e
      split at e
      · rename_i h
        simp [u.sound t _ e, v.sound t _ (h ▸ e)]
      · contradiction
    | some d =>
      cases d <;> simp_all [p.sound t _ a, u.sound, v.sound]


def pickFlag (p u v : Flag) := either (both p u) (both (flip p) v)

@[simp] theorem lit_value (z : ℤ) (t) : (lit z).value t = z := rfl
@[simp] theorem add_value (a b : Num) (t) : (add a b).value t = a.value t + b.value t := rfl
@[simp] theorem sub_value (a b : Num) (t) : (sub a b).value t = a.value t - b.value t := rfl
@[simp] theorem neg_value (a : Num) (t) : (neg a).value t = -a.value t := rfl
@[simp] theorem rem_value (d : ℤ) (hd) (a : Num) (t) : (rem d hd a).value t = a.value t % d := rfl
@[simp] theorem pick_value (p : Flag) (u v : Num) (t) :
    (pick p u v).value t = (bif p.test t then u.value t else v.value t) := rfl
@[simp] theorem both_test (p q : Flag) (t) : (both p q).test t = (p.test t && q.test t) := rfl
@[simp] theorem flip_test (p : Flag) (t) : (flip p).test t = !p.test t := rfl
@[simp] theorem either_test (p q : Flag) (t) : (either p q).test t = (p.test t || q.test t) := by
  change (!(!p.test t && !q.test t)) = _
  cases p.test t <;> cases q.test t <;> rfl
@[simp] theorem const_test (b : Bool) (t) : (constFlag b).test t = b := rfl
@[simp] theorem pick_test (p u v : Flag) (t) :
    (pickFlag p u v).test t = (bif p.test t then u.test t else v.test t) := by
  simp only [pickFlag, either_test, both_test, flip_test]
  cases p.test t <;> simp
@[simp] theorem le_test (a b : Num) (t) : (le a b).test t = decide (a.value t ≤ b.value t) := by
  change decide (0 ≤ b.value t - a.value t) = _
  simp
@[simp] theorem lt_test (a b : Num) (t) : (lt a b).test t = decide (a.value t < b.value t) := by
  by_cases e : a.value t < b.value t <;> simp [lt, e, show (b.value t ≤ a.value t) ↔ ¬ (a.value t < b.value t) by omega]
@[simp] theorem eq_test (a b : Num) (t) : (eqN a b).test t = decide (a.value t = b.value t) := by
  by_cases e : a.value t = b.value t
  · simp [eqN,e]
  · rcases lt_or_gt_of_ne e with h | h
    · simp [eqN,e,h.not_ge]
    · simp [eqN,e,h.not_ge]

end ClaudesCycles.Certificate
