# Klee and Minty, simplex worst case

Victor Klee and George J. Minty, *How Good Is the Simplex Algorithm?*,
UW Mathematics technical report 22 (1970), published in *Inequalities III*
(1972), pp. 159–175. [Original scan](https://sophie.huiberts.me/files/Klee-Minty-How-Good-Is-the-Simplex-Algorithm-1970.pdf).

## 1. Feasible endpoint points

In dimension `n`, use coordinates `Fin n → ℚ` with the first interval
`[0, 1]` and each following interval `[ε xᵢ, 1 - ε xᵢ]` with
`ε = 1/4`. Define feasibility independently of endpoint choices. Construct
a feasible point for every sequence of lower or upper choices and prove that
the assignment is injective. State the construction and feasibility lemmas
using existing finite-coordinate APIs. Handle dimension zero and verify a
positive-dimensional example. This is a normalized deformed-cube milestone.

## 2. Vertices and edges

Characterize all extreme points and prove that two vertices share an edge
exactly when their endpoint choices differ in one coordinate. Use a geometric
definition of extreme point and edge, with a clear account of how the chosen
rational or real model connects to the linear inequalities.

## 3. Pivot rule and exponential trajectory

Write down the dictionary and reduced costs for the selected Klee–Minty
example and verify the change of variables to the chosen presentation.
Specify the entering and leaving rules and their tie conditions. Prove the
actual pivot trajectory starting at the designated initial basis, its length
`2^n - 1`, and termination at an optimum. An improving path alone does
not establish the behavior of a pivot rule.
