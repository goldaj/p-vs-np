# Row-dependent readouts: k ≤ 8 with separated blocks

**Status:** written proof, not Lean-checked; not yet submitted. Assumptions: three consecutive monochromatic blocks, one row-dependent scalar functional f_i with f_i(b)=1, and each required subset score is checked in every readout of its rows (2^-s when pure, zero for mixed pairs/triples). The transfer from each row state to the common output is invertible, or identity; for invertible transfers conjugate M_ij by P_j and P_i^-1. This gives a finite bound, not an exact least k.

Use a_i=b+c_i and p_ij=b+c_i+c_j+M_ij c_i. Write L_jk=I+M_jk. Direct expansion of the triple path sum gives
```
triple(i,j,k) = p_ik + L_jk(p_ij-a_i).
```
Distinct normalized functionals are linearly independent. Thus a mixed pair between distinct readouts is the zero vector, any mixed triple with distinct readouts is the zero vector, and a pure subset with distinct readouts has vector 2^-s b.

**Ordered distinct-readout certificate.** Select any u in A and t in C. From any three distinct readouts on B choose j's readout to differ from both f_u and f_t, and the other of the last two rows' readout to differ from f_u. Order matters: the row called j is the middle one; if its readout is excluded, select another triple or use the argument below for the available order. For the valid ordered choice i<j<v, p_ij=p_iv=b/4 and the pure triple gives L_jv(a_i-b/4)=b/8, whereas (u,j,v) gives L_jv a_u=0. Set L=L_jt. Since f_j differs from both f_u and f_t, p_uj=p_jt=0, L c_j=-a_t, and the mixed triples (u,j,t),(i,j,t) imply L a_u=p_ut and L(a_i-b/4)=p_it. Both right sides lie in ker(f_t), regardless of whether they vanish as vectors. Thus the nonzero functional f_t L (evaluate it at c_j) kills both a_u and a_i-b/4. The former is nonzero, so the latter must be proportional to it. This contradicts the pure versus mixed equalities for L_jv.

**Three equal readouts on block B is impossible.** Let i<j<v be those rows and f_B the shared value; select u in A with f_A=f_u.
- If there is a t in C with f_t=f_A or f_t=f_B, the five-row proof in [COLOUR_READOUTS.md](COLOUR_READOUTS.md) applies using just these five rows. It does not need equality elsewhere in A or C.
- Otherwise every readout in C differs from f_A and f_B. Since these five rows include a t with readout independent of both unless f_A=f_B, the five-row proof first excludes f_A=f_B, then forces f_B(a_u)=0. Take a pair r<s in C. The mixed triples (u,r,s) and (j,r,s) give L_rs a_u=L_rs a_j=0. The vectors a_u and a_j are independent (f_B(a_u)=0, f_B(a_j)=1/2), but f_s(L_rs c_r)=f_s(p_rs-a_s)=1/4-1/2=-1/4: contradiction. The two rows of C need not share a readout.

Five distinct readouts supply an ordered triple after excluding f_u and f_t, so the positional condition is automatic in that case. Every B block of size at least nine either has five distinct functionals or has three equal ones. Therefore no rational solution exists for k≥9 in this model. The same proof holds over any characteristic-zero field. Common readout witnesses in [COMMON_READOUT.md](COMMON_READOUT.md) show k=1,2 are possible; k=3–8 remains to be resolved for arbitrary row-dependent readouts.
