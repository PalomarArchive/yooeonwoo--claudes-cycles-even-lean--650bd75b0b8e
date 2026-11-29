# Claude's Cycles — Even Side Lengths and Binary Obstruction (Lean 4)

Complete, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of the even
cases and `m = 2` impossibility of Donald E. Knuth's *Claude's Cycles* (2026), matching the
definitions and theorem signatures of `google-deepmind/formal-conjectures`
(`FormalConjectures/Paper/ClaudesCycles.lean`) verbatim.

## Verified Results (`0 sorry`, `[propext, Classical.choice, Quot.sound]`, no `native_decide`)

- `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` — Aubert–Schneider (1982): the directed 3-torus on `(ZMod 2)³` has no decomposition into three directed Hamiltonian cycles.
- `ClaudesCycles.cube_hamiltonian_arc_decomposition_even` — Every even `m > 2` admits a decomposition of the `3m³` arcs of `(ZMod m)³` into three edge-disjoint directed Hamiltonian cycles (explicit cyclic numberings for `m = 4, 6`; Ho Boon Suan's closed-form construction verified via fiber return maps on parametric cones for all even `m ≥ 8`).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the Codex agent (`gpt-6.2-astra`) drafted the Lean 4 proof modules and packaging from the cited papers and the pinned `FormalConjectures` specification.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited verbatim statement/definition fidelity against `FormalConjectures/Paper/ClaudesCycles.lean` (`f606af160664c5a10952e9a957b100a1cd45bbeb`), Mathlib-only originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification with `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, con-ron). No independent domain-expert human referee has reviewed the proof.

## Author & License
Eonwoo Yoo (`yooeonwoo`), Apache-2.0.
