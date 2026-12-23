# Finite arithmetic progression masks

Contributed by @allezgavin under Apache-2.0. OpenAI GPT-6 assisted with the Lean 4.36.0 implementation in Codex.

This is an independent formalization of the elementary shift and intersection identity for sets of natural numbers. The only dependency is Mathlib. No external proof text or data was used.

The argument `r` counts gaps. The bit at `x` in `starts s d r` is set exactly when all `r + 1` positions from `x` through `x + r * d` in steps of `d` belong to the mask. For positive `r`, a mask below `2 ^ n` requires checking only steps up to `(n - 1) / r`. The example applies this bound to the set of numbers with at most three ternary digits, each zero or one.
