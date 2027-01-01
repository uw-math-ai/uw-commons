module

public import UWCommons.KleeMinty.FrontierAdapter

/-!
# Stable equations for the pinned Frontier simplex module

Samuel Schlesinger's Cslib Frontier development is licensed under Apache 2.0.
At revision `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`, Frontier's public
dictionary lemmas state coefficients and basis membership in terms of
encoding definitions whose bodies are unexposed. Geometric dictionary modules
unfold those definitions privately, while `FrontierAdapter` exposes only the
stable type-facing imports. Downstream modules import `FrontierEncoding` for
that boundary. Reduced-cost calculations stay with the geometric dictionary
module that consumes them.

`Chvatal.vertexDictionary` and `Chvatal.initialDictionary` are UW Commons
names defined in `ChvatalDictionary` with normal public imports. The former
abbreviates Frontier's `KleeMinty.dict`. The latter applies Frontier's
`slackDictionary` to its public Klee–Minty matrix, bounds, and objective.
-/

public section
