# Graffiti.pc Conjecture 377: a proof, verified in Lean 4

**Conjecture 377** (*Written on the Wall II*, E. DeLaViña, 18 February 2009). If T is a tree on n > 2 vertices, then

γ_t(T) ≥ (number of isolates of ⟨M⟩) + upper median(T),

where γ_t is the total domination number, M is the set of maximum-degree vertices, and the upper median is that of the degree sequence (definition 68 of the list). The upper median is at least the lower median, so the result holds under any median convention.

This repository gives an independent proof of the conjecture (see *Prior work* for an earlier submission):

- `paper/WOWII377_proof.pdf`: a 4-page write-up of the proof (LaTeX source alongside). On paper it also proves a slightly stronger statement and characterises when the bound |I| + 1 is attained.
- `WOWII377.lean`: a complete Lean 4 formalisation of the conjectured inequality. It is 884 lines of core Lean (no Mathlib), has no `sorry`, and uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `verification/`: checks that the Lean definitions mean what they should, plus a search over small trees.

**Status:** Fully machine-checked in Lean 4 (no `sorry`, standard axioms only), but not yet reviewed by a mathematician. Shared as a student project, so I may not be able to respond to issues. Corrections are still welcome.

## Prior work

**Earlier submission.** On 30 November 2026, Dr DeLaViña let me know that Koyar Afrasyab had already submitted an AI-assisted proof of Conjecture 377 to her on 25 November 2026, before this work. That proof has priority; it had not yet been reviewed at the time of her reply. The proof in this repository was found independently: as of 29 November 2026, searches of the literature, arXiv, the Formal Conjectures project and public repositories had found no proof or counterexample. Many neighbouring conjectures on total domination in trees were settled in October–November 2026, largely by J. J. Gebendorfer. His proof of the closest one, Conjecture 376, gives only γ_t ≥ |I| + 1 when there is a single distance-sum minimizer, so it does not imply 377. DeLaViña, Larson, Pepper and Waller (2009) proved the related bound γ_t ≥ (components of ⟨M⟩) + 1.

## The Lean statement

```lean
theorem wowii377 (n : Nat) (par : Nat → Nat) (hn : 3 ≤ n) (hp : ∀ v, 0 < v → par v < v)
    (D : Nat → Prop) [DecidablePred D] (hD : IsTDS n par D) :
    C n (IsI n par) + upperMedian n par ≤ C n D
```

How to read it:

- **Trees.** The vertex set is {0, …, n−1}, and each vertex v ≥ 1 is joined to `par v < v`. Every finite tree can be numbered this way (for example in breadth-first order from a root), so the statement covers all trees.
- **`C n P`** is the number of vertices v < n satisfying `P`.
- **`IsTDS n par D`** says D is a total dominating set: every vertex has a neighbour in D. Since the theorem holds for every such D, it bounds γ_t.
- **`IsI n par v`** says v has maximum degree and no neighbour of maximum degree, i.e. v is an isolated vertex of ⟨M⟩.
- **`upperMedian n par`** is the least d such that at least ⌊n/2⌋ + 1 vertices have degree ≤ d. This is d_(⌊n/2⌋+1) for the sorted degree sequence d_1 ≤ … ≤ d_n.

## Proof idea

Write I for the isolates of ⟨M⟩, fix a total dominating set D, and let X = I \ D.

1. **Upper median.** The upper median is 1 or 2, because a tree's degrees sum to 2n − 2. It is 1 exactly when more than half the vertices are leaves.
2. **Main count (Δ ≥ 3).** Removing X leaves at least 2|X| + 1 components. Each one contains a vertex of D outside I, so |D| ≥ |I| + |X| + 1, which gives |I| + 2 whenever X is nonempty.
3. **The exceptional case.** If X is empty and D has only one vertex z outside I, every isolate is adjacent to z and every vertex outside D is a leaf (otherwise the tree would have a cycle of length 3, 4 or 5). Counting edges then shows that more than half the vertices are leaves, so the upper median is 1.
4. **Δ ≤ 2.** If there is an isolate, the tree is the path on 3 vertices.

So γ_t(T) ≥ |I| + 2 for every tree outside an *exceptional family*: trees in which I is nonempty and there is a vertex z such that every vertex of I is adjacent to z and every vertex outside I ∪ {z} is a leaf. Every tree in that family has upper median 1. The paper gives the details and shows that the bound is attained. (The Lean file proves the conjectured inequality; the characterisation of the exceptional family is proved on paper only.)

## Checking it

```sh
lake build                                   # builds WOWII377.lean (Lean 4.33.1)
lake env lean Check.lean                     # prints the theorem and its axioms
lake env lean verification/Eval.lean | grep -E '^[0-9]+ \[' > rows.txt
python3 verification/compare_definitions.py rows.txt   # needs networkx
python3 verification/search_trees.py 12
```

- `verification/Eval.lean` evaluates the Lean definitions of |I|, the upper median and γ_t (by brute force) on all 5,912 parent-array trees with 3 to 8 vertices.
- `compare_definitions.py` recomputes the same three numbers independently with NetworkX and checks they agree.
- `search_trees.py N` checks the conjecture and the stronger bound on all trees with up to N vertices. The paper reports N = 17.

The GitHub Actions workflow runs all of these on every push.

## Credits

The proof, write-up and Lean formalisation were produced by Claude (Anthropic) in sessions directed by Navith Perera. The conjecture was generated by the program Graffiti.pc, developed by Ermelinda DeLaViña.

## License

MIT (see `LICENSE`).
