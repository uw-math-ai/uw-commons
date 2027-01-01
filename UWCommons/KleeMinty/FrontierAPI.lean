module

public import UWCommons.KleeMinty.FrontierAdapter
public import UWCommons.KleeMinty.FrontierImplementation

/-!
# Stable equations for the pinned Frontier simplex module

Samuel Schlesinger's Cslib Frontier development is licensed under Apache 2.0.
At revision `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`, Frontier's public
dictionary lemmas state coefficients and basis membership in terms of
encoding definitions whose bodies are unexposed. Geometric dictionary modules
unfold those definitions privately, while `FrontierAdapter` exposes only the
stable type-facing imports. Downstream modules import `FrontierAPI` for
that boundary. Reduced-cost calculations stay with the geometric dictionary
module that consumes them.

`Chvatal.indexedDictionary` and `Chvatal.initialDictionary` are UW Commons
names defined in `ChvatalDictionary`. Public trajectory results use
`normalizedVisit`, `dictionaryPoint`, and the wrapper operations from
`FrontierAdapter`, while the Frontier encoding is consumed inside the
implementation layer.
-/

public section
