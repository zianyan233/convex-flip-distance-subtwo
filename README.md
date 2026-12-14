# A Strictly Better-Than-Two Approximation for Convex Triangulation Flip Distance

[Manuscript](paper/main.pdf) · [TeX](paper/main.tex) · [Lean](lean/) · [Reference implementation](verification/dorfer_reference.py)

The manuscript gives a deterministic polynomial-time algorithm for a pair of triangulations of any strictly convex polygon. It outputs a valid flip sequence of length at most (2-1/200000000000) times optimal. There is no maximum-degree restriction. It does not solve the exact decision problem or concern nonconvex polygons.

**Problem source:** Joseph Dorfer, *Flip Distance Between Triangulations of Convex Polygons is NP-complete*, FOCS 2026, [§2, v2 p. 5](https://arxiv.org/pdf/2602.22874v2#page=5). This manuscript is not published at the source venue.

```sh
python3 -B verification/verify_dorfer_reference.py
cd lean
lake update
lake exe cache get
lake build
lake env lean -j1 -DwarningAsError=true Audit.lean
```

The Python verifier exhaustively compares small instances to BFS and checks larger actual flip paths without exact search. The production algorithm does not use BFS. The Lean core checks crossing and order lemmas and arithmetic from assumed route inequalities, not triangulation decomposition, the protected walk, or full algorithm correctness. The latter are mathematical proofs in the manuscript. AI tools assisted this research; no external peer review is claimed.
