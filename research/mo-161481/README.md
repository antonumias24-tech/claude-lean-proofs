Not a complete answer, but the close-packing dual is **not** optimal, and here is a better (and very symmetric) candidate.

**Solid angles.** For a tetrahedron with edge vectors a, b, c from a vertex, the solid angle there is
Ω = 2·atan2(|a·(b×c)|, |a||b||c| + (a·b)|c| + (a·c)|b| + (b·c)|a|) (Van Oosterom–Strackee).

**The tetra-octa honeycomb (dual of close packing) gives min Ω ≈ 0.3398 sr.** The regular tetrahedra have Ω = arccos(23/27) ≈ 0.5513 at every vertex, but each octahedron must be cut into tetrahedra, and the four tetrahedra obtained by cutting along a diagonal, e.g. conv{(0,0,±1),(1,0,0),(0,1,0)}, have a vertex with Ω ≈ 0.3398 sr. (The 5-tetrahedra dissection of the cube gives the same 0.3398.)

**The body-centred cubic lattice does better: min Ω = π/6 ≈ 0.5236 sr exactly.** The Delaunay triangulation of the BCC lattice is the honeycomb of congruent tetragonal disphenoids (Sommerville's tetrahedron No. 1), e.g. conv{(0,0,0),(2,0,0),(1,1,1),(1,1,−1)}, with dihedral angles 60° (four edges) and 90° (two edges). All four vertices are equivalent, each lattice point lies in 24 tetrahedra, and the solid angles around a point add up to 4π, so every solid angle equals 4π/24 = π/6. This is about 54% better than the close-packing dual, and within 5% of the absolute upper bound arccos(23/27) ≈ 0.5513 (no tetrahedron, tiling or not, seems to have a larger minimum solid angle than the regular one; I only checked this numerically).

**Numerical search.** Optimising the minimum solid angle over Delaunay triangulations of periodic point sets (lattices and lattices with 2 or 3 points per cell, random restarts plus local optimisation) never beat π/6; small perturbations of the BCC configuration always lower the minimum, so BCC looks like a local maximum. Kuhn/Freudenthal cube dissections and orthoschemes give only π/12, and Hill-type rhombohedral dissections at most ≈ 0.5228.

So the answer to the question lies in [π/6, arccos(23/27)] ≈ [0.5236, 0.5513], with the BCC disphenoid honeycomb as the natural conjecture for the optimum. I do not know a proof of optimality; a local argument would have to rule out vertices of degree < 24 with all solid angles above π/6 while still tiling.

*(Computations done with the help of AI assistants; scripts available on request.)*


Lean statement of the asker's conjecture: `statement.lean`, sent to Left to Solve as https://github.com/lefttosolve2/open-math-agents/pull/43920 (waiting for review). Scripts: `claude_check.py`, `verify_bcc.py` (needs numpy, scipy). Detailed computations (in French): `computations_fr.md`.
