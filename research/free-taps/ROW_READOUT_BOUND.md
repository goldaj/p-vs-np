# Row-dependent readouts: k ≤ 8 with separated blocks

**Status:** written proof, not Lean-checked; not yet submitted. Assumptions: three consecutive monochromatic blocks, one row-dependent scalar functional f_i with f_i(b)=1, and each required subset score is checked in every readout of its rows (2^-s when pure, zero for mixed pairs/triples). The transfer from each row state to the common output is invertible, or identity; for invertible transfers conjugate M_ij by P_j and P_i^-1. This gives a finite bound, not an exact least k.

Use a_i=b+c_i and p_ij=b+c_i+c_j+M_ij c_i. Write L_jk=I+M_jk. Direct expansion of the triple path sum gives
```
triple(i,j,k) = p_ik + L_jk(p_ij-a_i).
```
Distinct normalized functionals are linearly independent. Thus a mixed pair between distinct readouts is the zero vector, any mixed triple with distinct readouts is the zero vector, and a pure subset with distinct readouts has vector 2^-s b.

**At least five distinct readouts on block B is impossible.** Select any u in A and t in C. Choose i<j<v in B with three distinct readouts, avoiding f_u and f_t; five distinct readouts suffice even when the exclusions differ. The mixed triples (u,j,v) and (u,j,t) imply respectively L_jv a_u=0 and L_jt a_u=0. The pure triple (i,j,v) gives L_jv(a_i-b/4)=b/8. The mixed triple (i,j,t) gives L_jt(a_i-b/4)=0. The vector a_u is nonzero as f_u(a_u)=1/2. Also L_jt is nonzero since L_jt c_j=p_jt-a_t=-a_t. Its kernel is therefore span(a_u), forcing L_jv(a_i-b/4)=0, a contradiction.

**Three equal readouts on block B is impossible.** Let i<j<v be those rows and f_B the shared value; select u in A with f_A=f_u.
- If there is a t in C with f_t=f_A or f_t=f_B, the five-row proof in [COLOUR_READOUTS.md](COLOUR_READOUTS.md) applies using just these five rows. It does not need equality elsewhere in A or C.
- Otherwise every readout in C differs from f_A and f_B. Since these five rows include a t with readout independent of both unless f_A=f_B, the five-row proof first excludes f_A=f_B, then forces f_B(a_u)=0. Take a pair r<s in C. The mixed triples (u,r,s) and (j,r,s) give L_rs a_u=L_rs a_j=0. The vectors a_u and a_j are independent (f_B(a_u)=0, f_B(a_j)=1/2), but f_s(L_rs c_r)=f_s(p_rs-a_s)=1/4-1/2=-1/4: contradiction. The two rows of C need not share a readout.

Every B block of size at least nine either has five distinct functionals or has three equal ones. Therefore no rational solution exists for k≥9 in this model. The same proof holds over any characteristic-zero field. Common readout witnesses in [COMMON_READOUT.md](COMMON_READOUT.md) show k=1,2 are possible; k=3–8 remains to be resolved for arbitrary row-dependent readouts.
