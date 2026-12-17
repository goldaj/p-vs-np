# Separated width two with one normalized functional per colour

**Scope and status.** Written argument only; not Lean-checked or submitted. A specialization of the free taps problem: fix the order A block, B block, C block; one functional f_X per colour, each normalized by f_X(b)=1; pure subsets evaluated by their own functional and mixed pairs/triples killed by every functional of a represented colour. Assume all transfers from the row to the output are invertible, so they can be absorbed as P_j M_ij P_i^-1; otherwise use identity transfers explicitly. Inputs remain arbitrary. In this specialization every equality pattern is impossible for k≥3. By the common-readout witnesses, k=1 and k=2 are feasible if the functions are allowed to coincide. Row-dependent functionals are **not resolved** here.

Write a_i=b+c_i, w_ij=M_ij c_i and p_ij=b+c_i+c_j+w_ij. Let L_jk=I+M_jk. If two normalized functionals differ they are linearly independent in width two. Thus mixed pairs and triples meeting two distinct functionals vanish as vectors. The following two identities make the scope precise:

1. For i<j<k with p_ij=p_ik=0, the triple vector is -L_jk a_i, regardless of p_jk. Indeed the pair-sum expansion is p_ij+p_ik+p_jk-2b-c_i-c_j-c_k+M_jk w_ij, and w_ij=-a_i-c_j.
2. With i,j of one colour and t of a different colour, if the functionals differ the mixed triple vector is L_jt w_ij-a_t. Consequently L_jt w_ij=a_t, whereas L_jt c_j=-a_t. If the functionals coincide, the same equations only hold after applying their common functional (expand its scalar score). In either case w_ij=-c_j/2 is incompatible with this triple.

Choose u<i<j<v<t with u in A, i,j,v in B, t in C. If f_A≠f_B, then L_jv kills a_u by identity 1. Pure B pairs and the pure triple give f_B(L_jv c_j)=-1/4 and f_B(L_jv w_ij)=1/8; f_B L_jv is nonzero and its kernel is exactly span(a_u). The vector w_ij+c_j/2 lies in this kernel and in ker(f_B). Identity 2 for i,j,t makes it nonzero, proving f_B(a_u)=0. The choice of u was arbitrary in A.

- **All distinct.** For a pure pair j',k' in C, L_j'k' kills all preceding a_u from A and B by identity 1. The two directions are independent, since f_B(a_A)=0 while f_B(a_B)=1/2. This would give L_j'k'=0, inconsistent with f_C(L_j'k' c_j')=-1/4.
- **f_A=f_B and f_C arbitrary.** As in the common-readout argument applied to u,i,j,v, the pure triple yields f_B M_jv(w_ij+c_j/2)=0 and the mixed triple yields f_B M_jv(w_uj)=1/4 with w_uj in ker(f_B); hence w_ij=-c_j/2. This contradicts identity 2 on i,j,t for either relation to f_C.
- **f_B=f_C≠f_A.** The pair j,t satisfies f_B(M_jt c_j)=0. The mixed triple u,j,t and identity 1 give L_jt a_u=0. As f_B(a_u)=0, f_B M_jt annihilates both a_u and c_j. They are independent (a_u≠0 and f_B(c_j)=-1/2), so f_B M_jt is zero. But the mixed triple i,j,t under f_B requires f_B(M_jt w_ij)=1/4.

- **f_A=f_C≠f_B.** For the mixed triple i,j,t, identity 2 gives L_jt(w_ij+c_j/2)=a_t/2. By pure-pair calibration w_ij+c_j/2 belongs to ker(f_B), which is spanned by a_u because f_B(a_u)=0 and a_u≠0. Meanwhile the mixed triple u,j,t vanishes as a vector. Its pair expansion, with p_uj=0, gives p_ut-L_jt a_u=0 (p_jt cancels against M_jt c_j). Therefore L_jt a_u=p_ut belongs to ker(f_A). This makes a_t/2 belong to ker(f_A), contrary to f_A(a_t)=f_C(a_t)=1/2.

These eliminate all equality patterns for colour-constant readouts, not the general model. In particular identity 1 is inapplicable if one of p_ij or p_ik has only been shown zero in a scalar readout.
