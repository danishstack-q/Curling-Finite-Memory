# Curling sequences forget their start

Take a seed of `n` positive integers and keep appending the curling number of the
current word. If a `1` never appears, then at most `3n² + n` of the appended terms
need the seed. The Curling Number Conjecture itself remains open.

- `paper/curling.pdf`: statement and proof
- `lean/`: Lean 4.36.0, core library only
- `rocq/`: Rocq 9.1.0, standard library only

In both developments the theorem is `countReachBacks`. The Rocq version is a port
of the Lean proof, not an independently developed proof.

## Checking the proofs

Lean:

    cd lean
    for m in Base Windows Blocks Main; do LEAN_PATH=. lean -o $m.olean $m.lean; done

Rocq:

    cd rocq
    for m in Base Windows Blocks Squares Cubes Main; do rocq compile -Q . Curling $m.v; done

The Lean proof depends on `propext`, `Classical.choice` and `Quot.sound`.
The Rocq proof depends on no axioms.

## Disclosure

The proofs and the text were developed with the assistance of AI systems
(Claude, Anthropic; Codex, OpenAI). The main results were checked with the Lean 4
and Rocq proof assistants. The argument has not been peer reviewed.
