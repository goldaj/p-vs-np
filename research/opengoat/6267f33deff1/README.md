# Negation in the circuit-to-PLS simulation

[OpenGoat survey 6267f33deff1](https://opengoat.com/c/pnp/t/6267f33deff15410dc8d6232b3ac0e87ebcc42ec16ef83e2300169997ca0c8cc). Analytical audit, not a Lean theorem.

Göös, Kamath, Robere and Sokolov, [*Adventures in Monotone Complexity and TFNP*, full version](https://eccc.weizmann.ac.il/report/2018/163/download/), §1.3 distinguishes ordinary KW ($x_i\ne y_i$) from monotone KW ($x_i>y_i$). Appendix A, Definition 4 specifies PLS local successors, potentials, correctness at all sinks, and cost $\log|V|+\max_v|\Pi_v|$.

## Invariant and transitions

On a pair $f(x)=1$, $f(y)=0$, start at the positive output gate. For a state $(v,s)$ require $(g_v(x),g_v(y))=(s,1-s)$.

| Gate | Move | Communication |
|---|---|---|
| OR | The party seeing 1 chooses a child it sees as 1. The other party sees both children as 0. Keep $s$. | At most one bit |
| AND | The party seeing 0 chooses a child it sees as 0. The other party sees both children as 1. Keep $s$. | At most one bit |
| NOT | Follow the only child and replace $s$ by $1-s$. | None |

A valid input gate $i$ has $x_i=s$ and $y_i=1-s$. This always solves ordinary KW. It solves monotone KW only when $s=1$.

## Cost and sink correctness

For an $S$-gate circuit including input gates, use at most $2S$ signed states. On valid states use gate height as the decreasing potential. To accommodate the literal PLS condition that **all** sinks have valid outputs, do not leave invalid states as sinks: give them a potential higher than all valid states and route them to the always-valid positive root. Check validity using two local bits, then at most one selection bit. At a valid input use itself as the successor (no decreasing edge), with fixed output its coordinate. Thus the PLS cost for ordinary KW is at most $\log_2(2S)+3$. This is a local-protocol cost, not a bound of $\log_2(2S)+3$ on communication along the entire path.

## Concrete failure for the monotone relation

The circuit $(x_1\land\lnot x_2)\lor(x_1\land x_2)$ computes the monotone function $x_1$. With Alice's input $10$ and Bob's input $01$, the left disjunct separates. At its AND, Bob can select $\lnot x_2$ because both its inputs are false on Bob's side. Negation then reaches input $x_2$ with values $(0,1)$, which is not an allowed monotone KW output. Coordinate 1 is the only allowed output for this pair.

Thus the signed extension preserves the ordinary KW guarantee, not the monotone one. This is a counterexample to the direct extension of the simulation, not to the paper's characterization for monotone circuits.

[check_signed_transition.py](check_signed_transition.py) enumerates the local separating cases and replays the explicit counterexample. It does not formalize PLS in Lean.
