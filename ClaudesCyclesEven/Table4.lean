module

public import ClaudesCyclesEven.Orbit

@[expose] public section

namespace ClaudesCycles

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Tables4

/- The finite data below are orbit indices of the explicit construction in
   even_solution.py. Both inverse laws and every arc are checked in Lean. -/
private def linear (v : Vertex 4) : ℕ :=
  ((v 0).val * 4 + (v 1).val) * 4 + (v 2).val

private def decode (i : ℕ) : Vertex 4 := ![↑(i / 16), ↑(i / 4), ↑i]

private def shape : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

private def shapes : Array (Fin 6) := #[
    0, 1, 2, 4, 1, 1, 4, 0, 1, 4, 0, 1, 5, 2, 3, 3, 1, 5, 4, 0, 0, 4, 0, 1, 5, 2, 3, 0, 0, 1, 4, 4, 5,
    4, 0, 1, 5, 2, 3, 0, 0, 1, 2, 4, 1, 0, 4, 0, 5, 2, 3, 4, 0, 1, 3, 4, 1, 0, 4, 0, 0, 4, 0, 1]

private def direction (v : Vertex 4) := shape (shapes[linear v]!)

private def index0 : Array (Fin 64) := #[
    0, 45, 22, 63, 29, 54, 23, 24, 14, 35, 36, 9, 43, 44, 21, 62, 1, 46, 47, 48, 30, 55, 56, 25, 15, 16,
    37, 10, 40, 17, 38, 39, 2, 3, 4, 49, 31, 32, 57, 26, 12, 33, 58, 11, 41, 18, 59, 60, 51, 52, 5, 50,
    28, 53, 6, 27, 13, 34, 7, 8, 42, 19, 20, 61]

private def index1 : Array (Fin 64) := #[
    0, 17, 18, 39, 1, 2, 3, 52, 54, 55, 60, 53, 63, 32, 61, 62, 45, 46, 19, 40, 42, 47, 4, 41, 43, 56,
    5, 6, 44, 33, 34, 7, 10, 15, 20, 9, 11, 48, 21, 22, 12, 57, 58, 23, 13, 14, 35, 8, 27, 16, 37, 38,
    28, 49, 50, 51, 29, 30, 59, 24, 26, 31, 36, 25]

private def index2 : Array (Fin 64) := #[
    0, 1, 34, 35, 37, 2, 47, 36, 38, 3, 48, 49, 39, 4, 5, 50, 53, 42, 7, 52, 54, 55, 8, 9, 11, 56, 57,
    10, 40, 41, 6, 51, 62, 43, 16, 17, 19, 44, 45, 18, 12, 13, 58, 59, 61, 14, 15, 60, 63, 32, 33, 26,
    20, 21, 46, 27, 29, 22, 23, 28, 30, 31, 24, 25]

private def vertex0 : Array (Fin 64) := #[
    0, 16, 32, 33, 34, 50, 54, 58, 59, 11, 27, 43, 40, 56, 8, 24, 25, 29, 45, 61, 62, 14, 2, 6, 7, 23,
    39, 55, 52, 4, 20, 36, 37, 41, 57, 9, 10, 26, 30, 31, 28, 44, 60, 12, 13, 1, 17, 18, 19, 35, 51, 48,
    49, 53, 5, 21, 22, 38, 42, 46, 47, 63, 15, 3]

private def vertex1 : Array (Fin 64) := #[
    0, 4, 5, 6, 22, 26, 27, 31, 47, 35, 32, 36, 40, 44, 45, 33, 49, 1, 2, 18, 34, 38, 39, 43, 59, 63,
    60, 48, 52, 56, 57, 61, 13, 29, 30, 46, 62, 50, 51, 3, 19, 23, 20, 24, 28, 16, 17, 21, 37, 53, 54,
    55, 7, 11, 8, 9, 25, 41, 42, 58, 10, 14, 15, 12]

private def vertex2 : Array (Fin 64) := #[
    0, 1, 5, 9, 13, 14, 30, 18, 22, 23, 27, 24, 40, 41, 45, 46, 34, 35, 39, 36, 52, 53, 57, 58, 62, 63,
    51, 55, 59, 56, 60, 61, 49, 50, 2, 3, 7, 4, 8, 12, 28, 29, 17, 33, 37, 38, 54, 6, 10, 11, 15, 31,
    19, 16, 20, 21, 25, 26, 42, 43, 47, 44, 32, 48]

private def position (c : Fin 3) (v : Vertex 4) : Fin 64 :=
  (![index0, index1, index2] c)[linear v]!

private def entry (c : Fin 3) (t : Fin 64) : Vertex 4 :=
  decode ((![vertex0, vertex1, vertex2] c)[t.val]!).val

private theorem left : ∀ c v, entry c (position c v) = v := by
  have cert : ∀ (c : Fin 3) (x y z : ZMod 4), entry c (position c ![x,y,z]) = ![x,y,z] := by
    decide
  exact fun c => vertex_cases _ (cert c)

private def numbering (c : Fin 3) : Vertex 4 ≃ Fin 64 where
  toFun := position c
  invFun := entry c
  left_inv := left c
  right_inv := (by decide : ∀ (d : Fin 3) (t : Fin 64), position d (entry d t) = t) c

end Tables4

open Tables4 in
theorem decomposition_4 : HasHamiltonianArcDecomposition 4 := by
  apply decomposition_of_numbering (by decide) (by decide) numbering direction
  · have cert : ∀ (k : Fin 6) (b : Fin 3), ∃! c : Fin 3, shape k c = b := by
      unfold ExistsUnique
      decide
    exact fun v b => cert _ b
  · have cert : ∀ (c : Fin 3) (x y z : ZMod 4),
        let v : Vertex 4 := ![x,y,z]
        position c (bumpAt (direction v c) v) = finRotate 64 (position c v) := by decide
    exact fun c => vertex_cases _ (cert c)

end ClaudesCycles
