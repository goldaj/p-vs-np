# Fixed-point Frobenius constraints and exact ranks through q=49

Follow the [normalized-covector moments](LOCAL_CONSTRAINTS.md) for ellipses through a fixed point. An indicator row has entries in the prime field. Raising a vanishing scalar sum to the characteristic power therefore gives another null vector. In an extension field this can produce constraints outside the low-degree polynomial space.

Let q=p², p odd prime, D=(q−1)/2, h=(p−1)/2 and L=D(D+1)/2−1. The previous low-degree null space gives L distinct monomials of positive total degree <D. Frobenius rotates the two base-p digits in each coordinate exponent, working modulo q−1 on positive exponents and retaining exponent zero exactly at zero. For overlap of the two monomial sets, let s₀ and s₁ be low/high digit sums across x,y. Both exponents' total degrees are <D iff s₀,s₁≤h and not both h, excluding both zero. Indeed exceeding h in either position forces the rotated or ordinary total to exceed h(p+1)−1, while all smaller pairs except (h,h) fit. There are s+1 decompositions of a digit sum s≤h. Thus the overlap is
`K = [ (h+1)(h+2)/2 ]² − (h+1)² − 1`.
The 2L−K monomials in the union are independent on the nonzero covectors: individual exponents are <q−1, so evaluating first in x for all y≠0 and then in y proves injectivity. This gives fixed-point rank at most q²−1−2L+K, asymptotically (49/64) q²+O(q^(3/2)). It is not a classification of the unrestricted null space for all fields.

## Exact lower witnesses

After translating the fixed point to the origin, the covector exterior set of every ellipse through it is obtained from the normalized example by an invertible linear change: affine equivalence of pointed ellipses follows from equivalence of anisotropic binary forms and transitivity of their norm-one rotations. Create witness rows by applying such changes to the explicit exterior set from the preceding note. Finite-field elimination can stop at an analytical upper bound; reaching it proves the exact rank without enumerating all ellipses.

| q | columns q²−1 | upper bound | witness rank |
|---:|---:|---:|---:|
| 3 | 8 | 8 | 8 |
| 5 | 24 | 22 | 22 |
| 7 | 48 | 43 | 43 |
| 9 | 80 | 66 | 66 |
| 11 | 120 | 106 | 106 |
| 13 | 168 | 148 | 148 |
| 17 | 288 | 253 | 253 |
| 25 | 624 | 496 | 496 |
| 49 | 2400 | 1885 | 1885 |

The larger deterministic seeded runs q=25 and 49 reached the bound after 498 and 1886 invertible choices, respectively, including dependent rows. Reproduce in a C++17 compiler: for example `./check 5 extension`, `./check 7 extension`, `./check 17`. The table-storage limit of this reproducer is q≤64. A lower output does **not** certify a lower exact rank; only reaching the proof bound does. No use of a cryptographic curve or protection, Lean certification, OpenGoat submission, or global matrix-rank claim.

```cpp
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
int main(int argc,char** argv){
 int p=argc>1?std::stoi(argv[1]):5;
 bool extension=argc>2;const int q=extension?p*p:p, n=q*q-1;
 int a[64][64],m[64][64],neg[64],inv[64]{};
 std::vector<int> square(q);
 int nons=2;
 for (int x=1;x<p;x++)square[(x*x)%p]=1;
 while(square[nons])nons++;
 std::fill(square.begin(),square.end(),0);
 for(int i=0;i<q;i++){
  neg[i]=(p-i%p)%p+p*((p-i/p)%p);
  for(int j=0;j<q;j++){
   a[i][j]=(i%p+j%p)%p+p*((i/p+j/p)%p);
   m[i][j]=(i%p*(j%p)+nons*(i/p)*(j/p))%p
        +p*((i%p*(j/p)+(i/p)*(j%p))%p);
   if(m[i][j]==1)inv[i]=j;
  }
  if(i)square[m[i][i]]=1;
 }
 int d=2;while(square[d])d++;
 std::vector<std::pair<int,int>> E;
 for(int x=0;x<q;x++)for(int y=0;y<q;y++)
  if((x||y)&&square[a[a[m[2][x]][1]][m[m[y][y]][inv[d]]]])E.emplace_back(x,y);
 assert((int)E.size()==q*(q-1)/2-1);
 const int D=(q-1)/2, L=D*(D+1)/2-1,h=(p-1)/2;
 const int K=((h+1)*(h+2)/2)*((h+1)*(h+2)/2)-(h+1)*(h+1)-1;
 const int upper=n-(extension?2*L-K:L);
 std::vector<std::vector<uint8_t>> B(n);
 int rank=0,it=0,attempt=0;
 std::mt19937 gen(42811);
 while(rank<upper && attempt<8000){
  attempt++;
  int w=gen()%q,x=gen()%q,y=gen()%q,z=gen()%q;
  if(!a[m[w][z]][neg[m[x][y]]])continue;
  std::vector<uint8_t> v(n);
  for(auto [b,c]:E)v[(a[m[w][b]][m[x][c]])*q+a[m[y][b]][m[z][c]]-1]=1;
  ++it;
  for(int i=0;i<n;i++)if(v[i]){
   if(B[i].empty()){
    const int* tab=m[inv[v[i]]];for(int j=i;j<n;j++)v[j]=tab[v[j]];
    ++rank;B[i]=std::move(v);break;
   }
   const auto& row=B[i];const int* tab=m[neg[v[i]]];
   for(int j=i;j<n;j++)v[j]=a[v[j]][tab[row[j]]];
  }
 }
 std::cout<<q<<" rank="<<rank<<" upper="<<upper<<" valid_attempts="<<it<<std::endl;
}

```
