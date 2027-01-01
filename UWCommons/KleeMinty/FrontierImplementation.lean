module

/-!
# Implementation shim for the pinned Frontier Klee--Minty encoding

This module marks the private implementation boundary for Frontier's opaque
encoding. Geometric dictionary modules import Frontier's implementation
privately when they need to prove equations. `FrontierAdapter` exposes the
stable type-facing API used downstream.
-/
