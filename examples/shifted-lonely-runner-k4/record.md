# Record of attempts

Append-only. One entry per attempt, grouped by the direction it served. Failed
attempts are the most valuable entries: write down *why* they failed so that no
later prover repeats them.

<!-- Entry format:

## R<round>-<prover> — <direction>
- Attempt: attempts/R1-A.md
- Method: one or two sentences
- Outcome: accepted | rejected | partial
- Killed by: the specific objection (verifier verdict, `qed falsify` counterexample, `qed audit` check + error category)
- Salvaged: lemmas promoted to the ledger, if any
-->

## R1 — Exact phase checks

- Tested 2,240 small speed and shift configurations using rational endpoints. The search found no counterexample to the locked radius.
- A stronger radius of 21/100 fails at speeds (1,2,3,4) with zero shifts. The ledger records the counterexample.
- A finite phase grid preserves every pairwise interval comparison with integral endpoints. Lean uses this fact with checked box partitions for (1,2,3,4), (1,3,4,6), (1,3,4,7), and (2,3,5,7).

## R2 — Two-parameter coverage

- Integer elimination and Bézout identities give a surjective planar quotient with the prescribed real kernel.
- The quarter cube covers this quotient modulo the integer lattice. The proof uses horizontal cross sections, determinant selection, and direct treatment of zero generators and the determinant triple (1,2,3).
- Rounding the second time parameter transfers a quarter-radius cover back to the original trajectory. A transverse integer vector with error at most 1/10 gives the required radius of 3/10 around the centers of the good arcs.

## R3 — The single-prime reduction

- The modulus-107 checker handles every normalized noncolliding class with 5,521 checked certificate rows and 50 verified slices. Its exceptional residue orbits are those of the four fixed tuples above.
- A zero residue or signed collision lets the argument use the checked three-runner phase tables. Two zero residues give an approximate period by pigeonholing the other two coordinates.
- In the remaining signed orbits, multiplying by the inverse scalar gives an approximate period. If the approximating integer vector is proportional to the primitive speeds, Bézout forces the scalar to be integral and the speeds rescale to the template. The zero and duplicate entries in collision templates contradict the hypotheses.
- The proof body in Research/Main.lean uses this argument after dividing the speeds by their common gcd. The original lock file was preserved.
