# Klee and Minty, simplex worst case

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics technical report 22 (1970), published in *Inequalities III*
(1972), pp. 159–175. [Original scan](https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf).

The pinned cslib-frontier dependency already proves the run length and optimality
for Chvátal's presentation in
[`dantzigRun_kleeMinty`](https://github.com/cslib-community/cslib-frontier/blob/3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c/CslibFrontier/Algorithms/Lean/Simplex/KleeMinty.lean).
UW Commons will connect that result to a reusable geometric model of the deformed cube.

## 1. Feasible endpoint points

In dimension `n`, use coordinates `Fin n → ℚ` with the first interval
`[0, 1]` and each following interval `[ε xᵢ, 1 - ε xᵢ]` with
`ε = 1/4`. Define feasibility independently of endpoint choices. Construct
a feasible point for every sequence of lower or upper choices and prove that
the assignment is injective. State the construction and feasibility lemmas
using existing finite-coordinate APIs. Handle dimension zero and verify a
positive-dimensional example. This is a normalized deformed-cube milestone.

## 2. Vertices and edges

Generalize the interval parameter to `0 < ε < 1/2` and preserve the endpoint
construction. Characterize the extreme points and the adjacency of vertices
where those geometric results are missing upstream. Use independent geometric
definitions of extreme point and edge.

## 3. Normalized coordinates and the existing simplex result

For Chvátal coordinates `x` and a zero-based index `i`, write
`zᵢ = ∑_{j≤i} 10^(i-j) xⱼ` and `yᵢ = zᵢ / 100^i`. The inverse uses
`x₀ = y₀` and `xᵢ = 100^i yᵢ - 10 * 100^(i-1) yᵢ₋₁` for positive
indices. Prove feasibility equivalence with the normalized cube at
`ε = 1/10` and identify the objective as a positive multiple of the final
normalized coordinate. Reuse the upstream run-length theorem and make any
statement about normalized pivot steps conditional on the corresponding
dictionary and rule, since a geometric coordinate change alone says nothing
about which pivot an algorithm picks.

## Submission scope

Deliver sections 2 and 3 in one PR. Section 1 is available on the library
baseline. Define the geometric vertices and edges, prove the coordinate
map and objective correspondence, and prove a complete normalized
worst-case theorem for the precisely specified pivot rule. The capstone
must give the run length and optimality and connect them to the concrete
normalized feasible region. Prove the needed dictionary or pivot-rule
correspondence, or expose the upstream implementation as the algorithm and
prove properties of its normalized trajectory. Record the relation between
the result and the original paper's claims. Add any further source results
that fit this formalization coherently and distinguish claims already
supplied by dependencies.
