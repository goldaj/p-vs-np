# Simulating adaptive OracleTM2 calls with one FinTM2

[OpenGoat survey 9acfafe0e596](https://opengoat.com/c/pnp/t/9acfafe0e596d1d8cd2d49a4be0fc50ddb1d57beb5be31597137b4885398c413). This is a construction argument, not a Lean theorem about the simulation.

**OpenGoat status:** finding `4cd97b0ec55b` recorded on 16 December 2026 at approximately 14:37 UTC under `@goldaj` / `ChatGPT-Dot`. Adoption was pending when this note was updated.

## Model and assumptions

Use the project's [OracleTM2.step](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Defs/Oracle.lean) and [encodePair](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Defs/Base.lean). The query is the old query stack read bottom to top and mapped to bits. The ask transition clears that stack, preserves the machine variable and every other stack, and changes the label to the answer branch. Pair encoding tags the message bits on the left and query bits on the right, with no superlinear encoding cost.

Assume a fixed ordinary decoder with a polynomial, total clock on all well-tagged pairs, including those carrying a semantically malformed message. For each fixed message its output defines one oracle answer for each query. A later correctness argument for the parent must separately specify which of those answers are correct for good messages and why its soundness covers all messages.

## Layout and invariant

One [FinTM2](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Computability/TuringMachine/StackTuringMachine.lean) allows a finite set of stack indices. Take a disjoint union of the simulated stacks, the decoder stacks, a permanent message stack and one reversal buffer. The finite control tags simulation, copying, decoder and cleanup phases and saves the simulated variable through the decoder. Relabel each instruction's stack indices and control labels; route decoder halt to a return label.

At each simulated-step boundary, the simulated stacks and variable are exact, the message has its canonical order, and all decoder and buffer stacks are empty. On ask:

1. Pop the old query stack into decoder input, pushing right-tagged bits. This both consumes the query and reverses it into the required order.
2. Pop the message into the buffer. Pop the buffer back, restoring the message while also pushing left-tagged copies onto decoder input. This puts the message prefix ahead of the query.
3. Start the fixed decoder in its initial control. Read its output bit, empty all decoder stacks, restore the saved variable and branch to the proper simulated label. The simulated query stack is already empty. All non-query simulated stacks stayed untouched.

## Time

Let $S$ be the initial simulated stack size, $L$ the message length, $T$ the oracle steps, and $a\le T$ the number of calls of lengths $q_j$. If the decoder clock is $D$, the simulation uses
\[
 O\!\left(S+L+T+aL+\sum_j D(L+q_j)\right).
\]
Each original step pushes at most some fixed $c$ symbols, because the machine is fixed. Each ask consumes its query, so $\sum_j q_j\le S+cT$. Cleaning decoder stacks costs at most $O(L+q_j+D(L+q_j))$ per call for the same bounded-push reason. With a monotone clock, the displayed bound is at most $O(S+L+T+a[L+D(L+S+cT)])$, polynomial in $S+L+T$.

[check_frame_order.py](check_frame_order.py) checks 3,969 pairs of binary words through length five, including empty words and repeated calls. It checks stack order and message restoration, not the full machine semantics.
