module

public import ClaudesCyclesEven.Affine

@[expose] public section

set_option linter.unusedSimpArgs false

namespace ClaudesCycles.Certificate

def pWrap (vm vz : ℤ) : ℤ :=
  (bif (decide (vz < (-vm))) then (vz + (vm+vm)) else (bif (decide (vz < (0 : ℤ))) then (vz + vm) else (bif (decide (vm ≤ vz)) then (vz - vm) else vz)))

def spWrap (vm vz : Num) : Num :=
  (pick (lt vz (neg vm)) (add vz (add vm vm)) (pick (lt vz (lit 0)) (add vz vm) (pick (le vm vz) (sub vz vm) vz)))

@[simp] theorem eval_pWrap (vm vz : Num) (t : Point) :
    (spWrap vm vz).value t = pWrap (vm.value t) (vz.value t) := by
  simp only [spWrap, pWrap, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pSec0 (vh vx : ℤ) : ℤ :=
  (bif (decide ((vh%(2 : ℤ)) = (0 : ℤ))) then vx else (bif (decide (vx = vh)) then ((vh+vh) - (2 : ℤ)) else (bif ((decide (vh < vx)) && (decide (vx < ((vh+vh) - (1 : ℤ))))) then (vx - (1 : ℤ)) else vx)))

def spSec0 (vh vx : Num) : Num :=
  (pick (eqN (rem 2 (by decide) vh) (lit 0)) vx (pick (eqN vx vh) (sub (add vh vh) (lit 2)) (pick (both (lt vh vx) (lt vx (sub (add vh vh) (lit 1)))) (sub vx (lit 1)) vx)))

@[simp] theorem eval_pSec0 (vh vx : Num) (t : Point) :
    (spSec0 vh vx).value t = pSec0 (vh.value t) (vx.value t) := by
  simp only [spSec0, pSec0, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pSec2 (vh vx : ℤ) : ℤ :=
  (bif (decide ((vh%(2 : ℤ)) = (1 : ℤ))) then vx else (bif (decide (vx = (vh - (1 : ℤ)))) then vh else (bif (decide (vx = vh)) then (vh - (1 : ℤ)) else vx)))

def spSec2 (vh vx : Num) : Num :=
  (pick (eqN (rem 2 (by decide) vh) (lit 1)) vx (pick (eqN vx (sub vh (lit 1))) vh (pick (eqN vx vh) (sub vh (lit 1)) vx)))

@[simp] theorem eval_pSec2 (vh vx : Num) (t : Point) :
    (spSec2 vh vx).value t = pSec2 (vh.value t) (vx.value t) := by
  simp only [spSec2, pSec2, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pLabel0 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vev := (decide ((vh%(2 : ℤ)) = (0 : ℤ)))
  let va := (vh - vy)
  let vearly := (bif (decide (vx = va)) then (0 : ℤ) else (bif ((decide (va < vx)) && (decide (vx < (vm - (1 : ℤ))))) then (1 : ℤ) else (2 : ℤ)))
  let vs1 := (bif (decide (vx = (1 : ℤ))) then (0 : ℤ) else (bif ((decide (vx = (vm - (1 : ℤ)))) || ((!vev) && (decide (vx = (0 : ℤ))))) then (2 : ℤ) else (1 : ℤ)))
  let vs2 := (bif vev then (bif (decide (vx = (0 : ℤ))) then (1 : ℤ) else (0 : ℤ)) else (bif (decide (vx = (0 : ℤ))) then (2 : ℤ) else (bif (decide (vx = (vm - (1 : ℤ)))) then (1 : ℤ) else (0 : ℤ))))
  let vs3 := (bif vev then (bif (decide (vx = (vm - (1 : ℤ)))) then (2 : ℤ) else (1 : ℤ)) else (bif (decide (vx = (vm - (1 : ℤ)))) then (1 : ℤ) else (2 : ℤ)))
  let vs4 := (bif (decide (vx = (vm - (1 : ℤ)))) then (1 : ℤ) else (0 : ℤ))
  let vmid := (bif (decide (vy = (vh - (1 : ℤ)))) then vs1 else (bif (decide (vy = vh)) then vs2 else (bif (decide (vy = (vh + (1 : ℤ)))) then vs3 else vs4)))
  let vbot := (bif (decide ((vx%(2 : ℤ)) = (1 : ℤ))) then (0 : ℤ) else (bif (decide (vx ≤ vh)) then (bif vev then (1 : ℤ) else (2 : ℤ)) else (bif vev then (2 : ℤ) else (1 : ℤ))))
  let vla := ((vm + vh) - vy)
  let vls := (bif (decide (vx < vla)) then (0 : ℤ) else (bif (decide (vx = vla)) then (1 : ℤ) else (2 : ℤ)))
  let vk := ((((vls + vm) - (1 : ℤ)) - vy)%(3 : ℤ))
  let vlate := (bif vev then (bif (decide (vk = (0 : ℤ))) then (1 : ℤ) else (bif (decide (vk = (1 : ℤ))) then (0 : ℤ) else (2 : ℤ))) else (bif (decide (vk = (0 : ℤ))) then (2 : ℤ) else (bif (decide (vk = (1 : ℤ))) then (1 : ℤ) else (0 : ℤ))))
  let vlab := (bif (decide (vy ≤ (vh - (2 : ℤ)))) then ((vearly - (vy - (1 : ℤ)))%(3 : ℤ)) else (bif ((decide (vy ≤ (vh + (1 : ℤ)))) || ((!vev) && (decide (vy = (vh + (2 : ℤ)))))) then ((vmid - (vh - (2 : ℤ)))%(3 : ℤ)) else (bif (decide (vy = (vm - (1 : ℤ)))) then vbot else vlate)))
  let vstart := (bif (decide (vlab = (0 : ℤ))) then (vh - (1 : ℤ)) else (bif (decide (vlab = (1 : ℤ))) then vh else (vm - (2 : ℤ))))
  (pSec0 vh (bif (decide (vy = (0 : ℤ))) then vx else vstart))

def spLabel0 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vev := (eqN (rem 2 (by decide) vh) (lit 0))
  let va := (sub vh vy)
  let vearly := (pick (eqN vx va) (lit 0) (pick (both (lt va vx) (lt vx (sub vm (lit 1)))) (lit 1) (lit 2)))
  let vs1 := (pick (eqN vx (lit 1)) (lit 0) (pick (either (eqN vx (sub vm (lit 1))) (both (flip vev) (eqN vx (lit 0)))) (lit 2) (lit 1)))
  let vs2 := (pick vev (pick (eqN vx (lit 0)) (lit 1) (lit 0)) (pick (eqN vx (lit 0)) (lit 2) (pick (eqN vx (sub vm (lit 1))) (lit 1) (lit 0))))
  let vs3 := (pick vev (pick (eqN vx (sub vm (lit 1))) (lit 2) (lit 1)) (pick (eqN vx (sub vm (lit 1))) (lit 1) (lit 2)))
  let vs4 := (pick (eqN vx (sub vm (lit 1))) (lit 1) (lit 0))
  let vmid := (pick (eqN vy (sub vh (lit 1))) vs1 (pick (eqN vy vh) vs2 (pick (eqN vy (add vh (lit 1))) vs3 vs4)))
  let vbot := (pick (eqN (rem 2 (by decide) vx) (lit 1)) (lit 0) (pick (le vx vh) (pick vev (lit 1) (lit 2)) (pick vev (lit 2) (lit 1))))
  let vla := (sub (add vm vh) vy)
  let vls := (pick (lt vx vla) (lit 0) (pick (eqN vx vla) (lit 1) (lit 2)))
  let vk := (rem 3 (by decide) (sub (sub (add vls vm) (lit 1)) vy))
  let vlate := (pick vev (pick (eqN vk (lit 0)) (lit 1) (pick (eqN vk (lit 1)) (lit 0) (lit 2))) (pick (eqN vk (lit 0)) (lit 2) (pick (eqN vk (lit 1)) (lit 1) (lit 0))))
  let vlab := (pick (le vy (sub vh (lit 2))) (rem 3 (by decide) (sub vearly (sub vy (lit 1)))) (pick (either (le vy (add vh (lit 1))) (both (flip vev) (eqN vy (add vh (lit 2))))) (rem 3 (by decide) (sub vmid (sub vh (lit 2)))) (pick (eqN vy (sub vm (lit 1))) vbot vlate)))
  let vstart := (pick (eqN vlab (lit 0)) (sub vh (lit 1)) (pick (eqN vlab (lit 1)) vh (sub vm (lit 2))))
  (spSec0 vh (pick (eqN vy (lit 0)) vx vstart))

@[simp] theorem eval_pLabel0 (vh vx vy : Num) (t : Point) :
    (spLabel0 vh vx vy).value t = pLabel0 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spLabel0, pLabel0, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pSec0] <;> rfl

def pOffset0 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  (bif (decide (vy = (0 : ℤ))) then (0 : ℤ) else (bif (decide (vy ≤ (vh - (2 : ℤ)))) then (bif (decide (vx = (vm - (1 : ℤ)))) then (-(1 : ℤ)) else vx) else (bif (decide (vy = (vh - (1 : ℤ)))) then (bif (decide (vx = (0 : ℤ))) then vm else vx) else (bif ((decide ((vh%(2 : ℤ)) = (1 : ℤ))) && (decide (vy = (vh + (2 : ℤ))))) then (bif (decide (vx = (vm - (2 : ℤ)))) then (-(1 : ℤ)) else vx) else (bif (decide (vy = (vm - (1 : ℤ)))) then (bif ((decide ((vx%(2 : ℤ)) = (1 : ℤ))) && (decide (vx ≤ vh))) then (vx + vm) else vx) else vx)))))

def spOffset0 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  (pick (eqN vy (lit 0)) (lit 0) (pick (le vy (sub vh (lit 2))) (pick (eqN vx (sub vm (lit 1))) (neg (lit 1)) vx) (pick (eqN vy (sub vh (lit 1))) (pick (eqN vx (lit 0)) vm vx) (pick (both (eqN (rem 2 (by decide) vh) (lit 1)) (eqN vy (add vh (lit 2)))) (pick (eqN vx (sub vm (lit 2))) (neg (lit 1)) vx) (pick (eqN vy (sub vm (lit 1))) (pick (both (eqN (rem 2 (by decide) vx) (lit 1)) (le vx vh)) (add vx vm) vx) vx)))))

@[simp] theorem eval_pOffset0 (vh vx vy : Num) (t : Point) :
    (spOffset0 vh vx vy).value t = pOffset0 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spOffset0, pOffset0, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pOffset1 (vh vx vy : ℤ) : ℤ :=
  let ve := (vh%(2 : ℤ))
  let vw := (bif (decide (vy = (vh - (2 : ℤ)))) then ((decide ((vx%(2 : ℤ)) = (1 : ℤ))) && (decide (vx ≤ ((vh + (1 : ℤ)) + ve)))) else (bif (decide (vy = (vh - (1 : ℤ)))) then (decide (vx < ((vh + (1 : ℤ)) + ve))) else (bif (decide (vy = vh)) then (decide (vx < (vh + ve))) else (bif (decide (vy = (vh + (1 : ℤ)))) then ((decide ((vx%(2 : ℤ)) = (1 : ℤ))) || (decide (vx < (vh + ve)))) else false))))
  (bif vw then (vx + (vh+vh)) else vx)

def spOffset1 (vh vx vy : Num) : Num :=
  let ve := (rem 2 (by decide) vh)
  let vw := (pickFlag (eqN vy (sub vh (lit 2))) (both (eqN (rem 2 (by decide) vx) (lit 1)) (le vx (add (add vh (lit 1)) ve))) (pickFlag (eqN vy (sub vh (lit 1))) (lt vx (add (add vh (lit 1)) ve)) (pickFlag (eqN vy vh) (lt vx (add vh ve)) (pickFlag (eqN vy (add vh (lit 1))) (either (eqN (rem 2 (by decide) vx) (lit 1)) (lt vx (add vh ve))) (constFlag false)))))
  (pick vw (add vx (add vh vh)) vx)

@[simp] theorem eval_pOffset1 (vh vx vy : Num) (t : Point) :
    (spOffset1 vh vx vy).value t = pOffset1 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spOffset1, pOffset1, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pLabel2 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vev := (decide ((vh%(2 : ℤ)) = (0 : ℤ)))
  let va := ((vh - (2 : ℤ)) - vy)
  let vearly := (bif (decide (vx = (va + (1 : ℤ)))) then (0 : ℤ) else (bif (decide (vx = (va + (2 : ℤ)))) then (1 : ℤ) else (2 : ℤ)))
  let vs1 := (bif (decide (vx = (0 : ℤ))) then (0 : ℤ) else (bif (decide (vx = (2 : ℤ))) then (2 : ℤ) else (1 : ℤ)))
  let vs2 := (bif (decide (vx = (0 : ℤ))) then (0 : ℤ) else (bif ((decide (vx = (1 : ℤ))) || (decide (vx = (vm - (1 : ℤ))))) then (1 : ℤ) else (2 : ℤ)))
  let vs3 := (bif (decide (vx = (0 : ℤ))) then (0 : ℤ) else (bif (decide (vx = (vm - (2 : ℤ)))) then (2 : ℤ) else (1 : ℤ)))
  let vmid := (bif (decide (vy = (vh - (1 : ℤ)))) then vs1 else (bif (decide (vy = vh)) then vs2 else vs3))
  let vshort := ((decide ((vx%(2 : ℤ)) = (1 : ℤ))) && ((decide ((vh + (2 : ℤ)) < vx)) || (decide (vx ≤ (3 : ℤ)))))
  let vbot1 := (bif (decide (vx = (vh + (2 : ℤ)))) then (0 : ℤ) else (bif vshort then (bif vev then (2 : ℤ) else (1 : ℤ)) else (bif vev then (1 : ℤ) else (2 : ℤ))))
  let vbot2 := (bif (decide (vx = (vh + (1 : ℤ)))) then (bif vev then (1 : ℤ) else (2 : ℤ)) else (bif ((decide ((vx%(2 : ℤ)) = (1 : ℤ))) && ((decide ((3 : ℤ) ≤ vx)) && (decide (vx ≤ vh)))) then (bif vev then (2 : ℤ) else (1 : ℤ)) else (0 : ℤ)))
  let vla := (((vm + vh) - (1 : ℤ)) - vy)
  let vls := (bif (decide (vx = (vla + (1 : ℤ)))) then (0 : ℤ) else (bif (decide (vx = (vla + (2 : ℤ)))) then (1 : ℤ) else (2 : ℤ)))
  let vk := ((((vls + vm) - (2 : ℤ)) - vy)%(3 : ℤ))
  let vlate := (bif (decide (vk = (0 : ℤ))) then (0 : ℤ) else (bif (decide (vk = (1 : ℤ))) then (2 : ℤ) else (1 : ℤ)))
  let vlab := (bif (decide (vy ≤ (vh - (2 : ℤ)))) then ((vearly - (vy - (1 : ℤ)))%(3 : ℤ)) else (bif (decide (vy ≤ (vh + (1 : ℤ)))) then ((vmid - (vh - (2 : ℤ)))%(3 : ℤ)) else (bif (decide (vy = (vm - (2 : ℤ)))) then vbot1 else (bif (decide (vy = (vm - (1 : ℤ)))) then vbot2 else vlate))))
  (pSec2 vh (bif (decide (vy = (0 : ℤ))) then vx else ((vh - (2 : ℤ)) + vlab)))

def spLabel2 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vev := (eqN (rem 2 (by decide) vh) (lit 0))
  let va := (sub (sub vh (lit 2)) vy)
  let vearly := (pick (eqN vx (add va (lit 1))) (lit 0) (pick (eqN vx (add va (lit 2))) (lit 1) (lit 2)))
  let vs1 := (pick (eqN vx (lit 0)) (lit 0) (pick (eqN vx (lit 2)) (lit 2) (lit 1)))
  let vs2 := (pick (eqN vx (lit 0)) (lit 0) (pick (either (eqN vx (lit 1)) (eqN vx (sub vm (lit 1)))) (lit 1) (lit 2)))
  let vs3 := (pick (eqN vx (lit 0)) (lit 0) (pick (eqN vx (sub vm (lit 2))) (lit 2) (lit 1)))
  let vmid := (pick (eqN vy (sub vh (lit 1))) vs1 (pick (eqN vy vh) vs2 vs3))
  let vshort := (both (eqN (rem 2 (by decide) vx) (lit 1)) (either (lt (add vh (lit 2)) vx) (le vx (lit 3))))
  let vbot1 := (pick (eqN vx (add vh (lit 2))) (lit 0) (pick vshort (pick vev (lit 2) (lit 1)) (pick vev (lit 1) (lit 2))))
  let vbot2 := (pick (eqN vx (add vh (lit 1))) (pick vev (lit 1) (lit 2)) (pick (both (eqN (rem 2 (by decide) vx) (lit 1)) (both (le (lit 3) vx) (le vx vh))) (pick vev (lit 2) (lit 1)) (lit 0)))
  let vla := (sub (sub (add vm vh) (lit 1)) vy)
  let vls := (pick (eqN vx (add vla (lit 1))) (lit 0) (pick (eqN vx (add vla (lit 2))) (lit 1) (lit 2)))
  let vk := (rem 3 (by decide) (sub (sub (add vls vm) (lit 2)) vy))
  let vlate := (pick (eqN vk (lit 0)) (lit 0) (pick (eqN vk (lit 1)) (lit 2) (lit 1)))
  let vlab := (pick (le vy (sub vh (lit 2))) (rem 3 (by decide) (sub vearly (sub vy (lit 1)))) (pick (le vy (add vh (lit 1))) (rem 3 (by decide) (sub vmid (sub vh (lit 2)))) (pick (eqN vy (sub vm (lit 2))) vbot1 (pick (eqN vy (sub vm (lit 1))) vbot2 vlate))))
  (spSec2 vh (pick (eqN vy (lit 0)) vx (add (sub vh (lit 2)) vlab)))

@[simp] theorem eval_pLabel2 (vh vx vy : Num) (t : Point) :
    (spLabel2 vh vx vy).value t = pLabel2 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spLabel2, pLabel2, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pSec2] <;> rfl

def pOffset2 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  (bif (decide (vy = (0 : ℤ))) then (0 : ℤ) else (bif (decide (vy ≤ (vh - (2 : ℤ)))) then (bif (decide (vx < ((vh + (1 : ℤ)) - vy))) then (vx + vm) else vx) else (bif (decide (vy = vh)) then (bif (decide (vx = (vm - (1 : ℤ)))) then (-(1 : ℤ)) else vx) else (bif (decide (vy ≤ (vh + (1 : ℤ)))) then vx else (bif (decide ((vm - (2 : ℤ)) ≤ vy)) then (bif (decide (vx < (vh + (2 : ℤ)))) then (vx + vm) else vx) else (bif (decide (vx < (((vm + vh) + (2 : ℤ)) - vy))) then (vx + vm) else vx))))))

def spOffset2 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  (pick (eqN vy (lit 0)) (lit 0) (pick (le vy (sub vh (lit 2))) (pick (lt vx (sub (add vh (lit 1)) vy)) (add vx vm) vx) (pick (eqN vy vh) (pick (eqN vx (sub vm (lit 1))) (neg (lit 1)) vx) (pick (le vy (add vh (lit 1))) vx (pick (le (sub vm (lit 2)) vy) (pick (lt vx (add vh (lit 2))) (add vx vm) vx) (pick (lt vx (sub (add (add vm vh) (lit 2)) vy)) (add vx vm) vx))))))

@[simp] theorem eval_pOffset2 (vh vx vy : Num) (t : Point) :
    (spOffset2 vh vx vy).value t = pOffset2 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spOffset2, pOffset2, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pDir (vh vi vj vd012 vd021 vd102 vd120 vd201 vd210 : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vev := (decide ((vh%(2 : ℤ)) = (0 : ℤ)))
  let vrow0 := (bif (decide (vj = (vm - (2 : ℤ)))) then vd210 else (bif (decide (vj = (vm - (1 : ℤ)))) then vd102 else vd012))
  let vrow1 := (bif (decide (vj = (vm - (2 : ℤ)))) then vd201 else (bif (decide (vj = (vm - (1 : ℤ)))) then vd210 else vd012))
  let vearly := (bif (decide (vj = ((vm - (1 : ℤ)) - vi))) then vd102 else (bif (decide (vj = (vm - (1 : ℤ)))) then vd210 else vd012))
  let vlate := (bif (decide (vj = ((vm - (1 : ℤ)) - vi))) then vd102 else (bif (decide (vj = (vm - (2 : ℤ)))) then vd210 else vd012))
  let vl := (bif (decide (vj ≤ vh)) then vd021 else (bif (decide (vj = (vh + (1 : ℤ)))) then vd120 else (bif (decide (vj = (vm - (2 : ℤ)))) then (bif vev then vd012 else vd102) else (bif (decide (vj = (vm - (1 : ℤ)))) then (bif vev then vd201 else vd021) else vd012))))
  let vmid := (bif (decide (vj = ((vm - (1 : ℤ)) - vi))) then vd120 else (bif (decide (vj = (vm - (2 : ℤ)))) then (bif vev then vd021 else vd201) else (bif (decide (vj = (vm - (1 : ℤ)))) then (bif vev then vd201 else vd021) else vd021)))
  let vr := (bif (decide (vj ≤ (vh - (3 : ℤ)))) then vd012 else (bif (decide (vj = (vh - (2 : ℤ)))) then vd102 else (bif (decide (vj ≤ (vm - (3 : ℤ)))) then vd021 else (bif (decide (vj = (vm - (2 : ℤ)))) then (bif vev then vd120 else vd210) else vd012))))
  (bif (decide (vi = (0 : ℤ))) then vrow0 else (bif (decide (vi = (1 : ℤ))) then vrow1 else (bif (decide (vi ≤ (vh - (3 : ℤ)))) then vearly else (bif (decide ((vh + (2 : ℤ)) ≤ vi)) then vlate else (bif (decide (vi = (vh - (2 : ℤ)))) then vl else (bif ((decide (vi = (vh - (1 : ℤ)))) || (decide (vi = vh))) then vmid else vr))))))

def spDir (vh vi vj vd012 vd021 vd102 vd120 vd201 vd210 : Num) : Num :=
  let vm := (add vh vh)
  let vev := (eqN (rem 2 (by decide) vh) (lit 0))
  let vrow0 := (pick (eqN vj (sub vm (lit 2))) vd210 (pick (eqN vj (sub vm (lit 1))) vd102 vd012))
  let vrow1 := (pick (eqN vj (sub vm (lit 2))) vd201 (pick (eqN vj (sub vm (lit 1))) vd210 vd012))
  let vearly := (pick (eqN vj (sub (sub vm (lit 1)) vi)) vd102 (pick (eqN vj (sub vm (lit 1))) vd210 vd012))
  let vlate := (pick (eqN vj (sub (sub vm (lit 1)) vi)) vd102 (pick (eqN vj (sub vm (lit 2))) vd210 vd012))
  let vl := (pick (le vj vh) vd021 (pick (eqN vj (add vh (lit 1))) vd120 (pick (eqN vj (sub vm (lit 2))) (pick vev vd012 vd102) (pick (eqN vj (sub vm (lit 1))) (pick vev vd201 vd021) vd012))))
  let vmid := (pick (eqN vj (sub (sub vm (lit 1)) vi)) vd120 (pick (eqN vj (sub vm (lit 2))) (pick vev vd021 vd201) (pick (eqN vj (sub vm (lit 1))) (pick vev vd201 vd021) vd021)))
  let vr := (pick (le vj (sub vh (lit 3))) vd012 (pick (eqN vj (sub vh (lit 2))) vd102 (pick (le vj (sub vm (lit 3))) vd021 (pick (eqN vj (sub vm (lit 2))) (pick vev vd120 vd210) vd012))))
  (pick (eqN vi (lit 0)) vrow0 (pick (eqN vi (lit 1)) vrow1 (pick (le vi (sub vh (lit 3))) vearly (pick (le (add vh (lit 2)) vi) vlate (pick (eqN vi (sub vh (lit 2))) vl (pick (either (eqN vi (sub vh (lit 1))) (eqN vi vh)) vmid vr))))))

@[simp] theorem eval_pDir (vh vi vj vd012 vd021 vd102 vd120 vd201 vd210 : Num) (t : Point) :
    (spDir vh vi vj vd012 vd021 vd102 vd120 vd201 vd210).value t = pDir (vh.value t) (vi.value t) (vj.value t) (vd012.value t) (vd021.value t) (vd102.value t) (vd120.value t) (vd201.value t) (vd210.value t) := by
  simp only [spDir, pDir, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pPred (vh vx : ℤ) : ℤ :=
  (bif (decide (vx = (0 : ℤ))) then ((vh+vh) - (1 : ℤ)) else (vx - (1 : ℤ)))

def spPred (vh vx : Num) : Num :=
  (pick (eqN vx (lit 0)) (sub (add vh vh) (lit 1)) (sub vx (lit 1)))

@[simp] theorem eval_pPred (vh vx : Num) (t : Point) :
    (spPred vh vx).value t = pPred (vh.value t) (vx.value t) := by
  simp only [spPred, pPred, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test] <;> rfl

def pD0 (vh vi vj : ℤ) : ℤ :=
  (pDir vh vi vj (0 : ℤ) (0 : ℤ) (1 : ℤ) (1 : ℤ) (2 : ℤ) (2 : ℤ))

def spD0 (vh vi vj : Num) : Num :=
  (spDir vh vi vj (lit 0) (lit 0) (lit 1) (lit 1) (lit 2) (lit 2))

@[simp] theorem eval_pD0 (vh vi vj : Num) (t : Point) :
    (spD0 vh vi vj).value t = pD0 (vh.value t) (vi.value t) (vj.value t) := by
  simp only [spD0, pD0, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pDir] <;> rfl

def pNext00 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vi := (pWrap vm (((-vx) - vy) - (2 : ℤ)))
  let vj := vx
  let vd := (pD0 vh vi vj)
  let vu := (vi + (bif (decide (vd = (0 : ℤ))) then (1 : ℤ) else (0 : ℤ)))
  let vcenter := ((decide (vu = (vh - (1 : ℤ)))) || (decide (vu = vh)))
  let vdelta := ((bif (decide (vd = (1 : ℤ))) then (1 : ℤ) else (0 : ℤ)) + (bif vcenter then (0 : ℤ) else (1 : ℤ)))
  (pWrap vm (vx + vdelta))

def spNext00 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vi := (spWrap vm (sub (sub (neg vx) vy) (lit 2)))
  let vj := vx
  let vd := (spD0 vh vi vj)
  let vu := (add vi (pick (eqN vd (lit 0)) (lit 1) (lit 0)))
  let vcenter := (either (eqN vu (sub vh (lit 1))) (eqN vu vh))
  let vdelta := (add (pick (eqN vd (lit 1)) (lit 1) (lit 0)) (pick vcenter (lit 0) (lit 1)))
  (spWrap vm (add vx vdelta))

@[simp] theorem eval_pNext00 (vh vx vy : Num) (t : Point) :
    (spNext00 vh vx vy).value t = pNext00 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spNext00, pNext00, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pWrap, eval_pD0] <;> rfl

def pNext01 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vi := (pWrap vm (((-vx) - vy) - (2 : ℤ)))
  let vj := vx
  let vd := (pD0 vh vi vj)
  let vu := (vi + (bif (decide (vd = (0 : ℤ))) then (1 : ℤ) else (0 : ℤ)))
  let vcenter := ((decide (vu = (vh - (1 : ℤ)))) || (decide (vu = vh)))
  let vdelta := ((bif (decide (vd = (2 : ℤ))) then (1 : ℤ) else (0 : ℤ)) + (bif vcenter then (1 : ℤ) else (0 : ℤ)))
  (pWrap vm (vy + vdelta))

def spNext01 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vi := (spWrap vm (sub (sub (neg vx) vy) (lit 2)))
  let vj := vx
  let vd := (spD0 vh vi vj)
  let vu := (add vi (pick (eqN vd (lit 0)) (lit 1) (lit 0)))
  let vcenter := (either (eqN vu (sub vh (lit 1))) (eqN vu vh))
  let vdelta := (add (pick (eqN vd (lit 2)) (lit 1) (lit 0)) (pick vcenter (lit 1) (lit 0)))
  (spWrap vm (add vy vdelta))

@[simp] theorem eval_pNext01 (vh vx vy : Num) (t : Point) :
    (spNext01 vh vx vy).value t = pNext01 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spNext01, pNext01, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pWrap, eval_pD0] <;> rfl

def pGood0 (vh vx vy : ℤ) : Bool :=
  let vu := (pNext00 vh vx vy)
  let vv := (pNext01 vh vx vy)
  let va := (pLabel0 vh vx vy)
  let vb := (pLabel0 vh vu vv)
  (((decide (vu = (0 : ℤ))) && (decide (vv = (0 : ℤ)))) || ((decide (va < vb)) || ((decide (va = vb)) && ((decide (vy < vv)) || ((decide (vy = vv)) && (decide ((pOffset0 vh vx vy) < (pOffset0 vh vu vv))))))))

def spGood0 (vh vx vy : Num) : Flag :=
  let vu := (spNext00 vh vx vy)
  let vv := (spNext01 vh vx vy)
  let va := (spLabel0 vh vx vy)
  let vb := (spLabel0 vh vu vv)
  (either (both (eqN vu (lit 0)) (eqN vv (lit 0))) (either (lt va vb) (both (eqN va vb) (either (lt vy vv) (both (eqN vy vv) (lt (spOffset0 vh vx vy) (spOffset0 vh vu vv)))))))

@[simp] theorem eval_pGood0 (vh vx vy : Num) (t : Point) :
    (spGood0 vh vx vy).test t = pGood0 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spGood0, pGood0, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pLabel0, eval_pOffset0, eval_pNext00, eval_pNext01] <;> rfl

def pInject0 (vh vx vy : ℤ) : Bool :=
  let va := (decide ((pD0 vh (pPred vh vx) vy) = (0 : ℤ)))
  let vb := (decide ((pD0 vh vx (pPred vh vy)) = (1 : ℤ)))
  let vc := (decide ((pD0 vh vx vy) = (2 : ℤ)))
  (!((va && vb) || ((va && vc) || (vb && vc))))

def spInject0 (vh vx vy : Num) : Flag :=
  let va := (eqN (spD0 vh (spPred vh vx) vy) (lit 0))
  let vb := (eqN (spD0 vh vx (spPred vh vy)) (lit 1))
  let vc := (eqN (spD0 vh vx vy) (lit 2))
  (flip (either (both va vb) (either (both va vc) (both vb vc))))

@[simp] theorem eval_pInject0 (vh vx vy : Num) (t : Point) :
    (spInject0 vh vx vy).test t = pInject0 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spInject0, pInject0, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pPred, eval_pD0] <;> rfl

def pD1 (vh vi vj : ℤ) : ℤ :=
  (pDir vh vi vj (1 : ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (0 : ℤ) (1 : ℤ))

def spD1 (vh vi vj : Num) : Num :=
  (spDir vh vi vj (lit 1) (lit 2) (lit 0) (lit 2) (lit 0) (lit 1))

@[simp] theorem eval_pD1 (vh vi vj : Num) (t : Point) :
    (spD1 vh vi vj).value t = pD1 (vh.value t) (vi.value t) (vj.value t) := by
  simp only [spD1, pD1, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pDir] <;> rfl

def pNext10 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vi := vy
  let vj := (pWrap vm (((-vx) - vy) - (2 : ℤ)))
  let vd := (pD1 vh vi vj)
  let vu := (vi + (bif (decide (vd = (0 : ℤ))) then (1 : ℤ) else (0 : ℤ)))
  let vcenter := ((decide (vu = (vh - (1 : ℤ)))) || (decide (vu = vh)))
  let vdelta := ((bif (decide (vd = (2 : ℤ))) then (1 : ℤ) else (0 : ℤ)) + (bif vcenter then (0 : ℤ) else (1 : ℤ)))
  (pWrap vm (vx + vdelta))

def spNext10 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vi := vy
  let vj := (spWrap vm (sub (sub (neg vx) vy) (lit 2)))
  let vd := (spD1 vh vi vj)
  let vu := (add vi (pick (eqN vd (lit 0)) (lit 1) (lit 0)))
  let vcenter := (either (eqN vu (sub vh (lit 1))) (eqN vu vh))
  let vdelta := (add (pick (eqN vd (lit 2)) (lit 1) (lit 0)) (pick vcenter (lit 0) (lit 1)))
  (spWrap vm (add vx vdelta))

@[simp] theorem eval_pNext10 (vh vx vy : Num) (t : Point) :
    (spNext10 vh vx vy).value t = pNext10 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spNext10, pNext10, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pWrap, eval_pD1] <;> rfl

def pNext11 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vi := vy
  let vj := (pWrap vm (((-vx) - vy) - (2 : ℤ)))
  let vd := (pD1 vh vi vj)
  let vdelta := (bif (decide (vd = (0 : ℤ))) then (1 : ℤ) else (0 : ℤ))
  (pWrap vm (vy + vdelta))

def spNext11 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vi := vy
  let vj := (spWrap vm (sub (sub (neg vx) vy) (lit 2)))
  let vd := (spD1 vh vi vj)
  let vdelta := (pick (eqN vd (lit 0)) (lit 1) (lit 0))
  (spWrap vm (add vy vdelta))

@[simp] theorem eval_pNext11 (vh vx vy : Num) (t : Point) :
    (spNext11 vh vx vy).value t = pNext11 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spNext11, pNext11, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pWrap, eval_pD1] <;> rfl

def pGood1 (vh vx vy : ℤ) : Bool :=
  let vu := (pNext10 vh vx vy)
  let vv := (pNext11 vh vx vy)
  let va := (0 : ℤ)
  let vb := (0 : ℤ)
  (((decide (vu = (0 : ℤ))) && (decide (vv = (0 : ℤ)))) || ((decide (va < vb)) || ((decide (va = vb)) && ((decide (vy < vv)) || ((decide (vy = vv)) && (decide ((pOffset1 vh vx vy) < (pOffset1 vh vu vv))))))))

def spGood1 (vh vx vy : Num) : Flag :=
  let vu := (spNext10 vh vx vy)
  let vv := (spNext11 vh vx vy)
  let va := (lit 0)
  let vb := (lit 0)
  (either (both (eqN vu (lit 0)) (eqN vv (lit 0))) (either (lt va vb) (both (eqN va vb) (either (lt vy vv) (both (eqN vy vv) (lt (spOffset1 vh vx vy) (spOffset1 vh vu vv)))))))

@[simp] theorem eval_pGood1 (vh vx vy : Num) (t : Point) :
    (spGood1 vh vx vy).test t = pGood1 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spGood1, pGood1, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pOffset1, eval_pNext10, eval_pNext11] <;> rfl

def pInject1 (vh vx vy : ℤ) : Bool :=
  let va := (decide ((pD1 vh (pPred vh vx) vy) = (0 : ℤ)))
  let vb := (decide ((pD1 vh vx (pPred vh vy)) = (1 : ℤ)))
  let vc := (decide ((pD1 vh vx vy) = (2 : ℤ)))
  (!((va && vb) || ((va && vc) || (vb && vc))))

def spInject1 (vh vx vy : Num) : Flag :=
  let va := (eqN (spD1 vh (spPred vh vx) vy) (lit 0))
  let vb := (eqN (spD1 vh vx (spPred vh vy)) (lit 1))
  let vc := (eqN (spD1 vh vx vy) (lit 2))
  (flip (either (both va vb) (either (both va vc) (both vb vc))))

@[simp] theorem eval_pInject1 (vh vx vy : Num) (t : Point) :
    (spInject1 vh vx vy).test t = pInject1 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spInject1, pInject1, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pPred, eval_pD1] <;> rfl

def pD2 (vh vi vj : ℤ) : ℤ :=
  (pDir vh vi vj (2 : ℤ) (1 : ℤ) (2 : ℤ) (0 : ℤ) (1 : ℤ) (0 : ℤ))

def spD2 (vh vi vj : Num) : Num :=
  (spDir vh vi vj (lit 2) (lit 1) (lit 2) (lit 0) (lit 1) (lit 0))

@[simp] theorem eval_pD2 (vh vi vj : Num) (t : Point) :
    (spD2 vh vi vj).value t = pD2 (vh.value t) (vi.value t) (vj.value t) := by
  simp only [spD2, pD2, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pDir] <;> rfl

def pNext20 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vi := (pWrap vm (vx + vy))
  let vj := vy
  let vd := (pD2 vh vi vj)
  let vdelta := (bif (decide (vd = (0 : ℤ))) then (2 : ℤ) else (bif (decide (vd = (1 : ℤ))) then (0 : ℤ) else (1 : ℤ)))
  (pWrap vm (vx + vdelta))

def spNext20 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vi := (spWrap vm (add vx vy))
  let vj := vy
  let vd := (spD2 vh vi vj)
  let vdelta := (pick (eqN vd (lit 0)) (lit 2) (pick (eqN vd (lit 1)) (lit 0) (lit 1)))
  (spWrap vm (add vx vdelta))

@[simp] theorem eval_pNext20 (vh vx vy : Num) (t : Point) :
    (spNext20 vh vx vy).value t = pNext20 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spNext20, pNext20, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pWrap, eval_pD2] <;> rfl

def pNext21 (vh vx vy : ℤ) : ℤ :=
  let vm := (vh+vh)
  let vi := (pWrap vm (vx + vy))
  let vj := vy
  let vd := (pD2 vh vi vj)
  let vdelta := (bif (decide (vd = (1 : ℤ))) then (1 : ℤ) else (0 : ℤ))
  (pWrap vm (vy + vdelta))

def spNext21 (vh vx vy : Num) : Num :=
  let vm := (add vh vh)
  let vi := (spWrap vm (add vx vy))
  let vj := vy
  let vd := (spD2 vh vi vj)
  let vdelta := (pick (eqN vd (lit 1)) (lit 1) (lit 0))
  (spWrap vm (add vy vdelta))

@[simp] theorem eval_pNext21 (vh vx vy : Num) (t : Point) :
    (spNext21 vh vx vy).value t = pNext21 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spNext21, pNext21, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pWrap, eval_pD2] <;> rfl

def pGood2 (vh vx vy : ℤ) : Bool :=
  let vu := (pNext20 vh vx vy)
  let vv := (pNext21 vh vx vy)
  let va := (pLabel2 vh vx vy)
  let vb := (pLabel2 vh vu vv)
  (((decide (vu = (0 : ℤ))) && (decide (vv = (0 : ℤ)))) || ((decide (va < vb)) || ((decide (va = vb)) && ((decide (vy < vv)) || ((decide (vy = vv)) && (decide ((pOffset2 vh vx vy) < (pOffset2 vh vu vv))))))))

def spGood2 (vh vx vy : Num) : Flag :=
  let vu := (spNext20 vh vx vy)
  let vv := (spNext21 vh vx vy)
  let va := (spLabel2 vh vx vy)
  let vb := (spLabel2 vh vu vv)
  (either (both (eqN vu (lit 0)) (eqN vv (lit 0))) (either (lt va vb) (both (eqN va vb) (either (lt vy vv) (both (eqN vy vv) (lt (spOffset2 vh vx vy) (spOffset2 vh vu vv)))))))

@[simp] theorem eval_pGood2 (vh vx vy : Num) (t : Point) :
    (spGood2 vh vx vy).test t = pGood2 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spGood2, pGood2, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pLabel2, eval_pOffset2, eval_pNext20, eval_pNext21] <;> rfl

def pInject2 (vh vx vy : ℤ) : Bool :=
  let va := (decide ((pD2 vh (pPred vh vx) vy) = (0 : ℤ)))
  let vb := (decide ((pD2 vh vx (pPred vh vy)) = (1 : ℤ)))
  let vc := (decide ((pD2 vh vx vy) = (2 : ℤ)))
  (!((va && vb) || ((va && vc) || (vb && vc))))

def spInject2 (vh vx vy : Num) : Flag :=
  let va := (eqN (spD2 vh (spPred vh vx) vy) (lit 0))
  let vb := (eqN (spD2 vh vx (spPred vh vy)) (lit 1))
  let vc := (eqN (spD2 vh vx vy) (lit 2))
  (flip (either (both va vb) (either (both va vc) (both vb vc))))

@[simp] theorem eval_pInject2 (vh vx vy : Num) (t : Point) :
    (spInject2 vh vx vy).test t = pInject2 (vh.value t) (vx.value t) (vy.value t) := by
  simp only [spInject2, pInject2, lit_value, add_value, sub_value, neg_value, rem_value, pick_value, both_test, flip_test, either_test, const_test, pick_test, le_test, lt_test, eq_test, eval_pPred, eval_pD2] <;> rfl

end ClaudesCycles.Certificate
