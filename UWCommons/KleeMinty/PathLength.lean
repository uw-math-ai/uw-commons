module

public import UWCommons.KleeMinty.ConvexGeometry.PathLength

/-!
Compatibility import for path-length bounds, including the original Klee–Minty namespace aliases.
The implementations and new imports belong under `UWCommons.KleeMinty.ConvexGeometry`.
-/

public section

namespace UWCommons.KleeMinty.PathLength

export UWCommons.ConvexGeometry.PathLength (path_length_lt_card path_length_lt_ncard)

end UWCommons.KleeMinty.PathLength
