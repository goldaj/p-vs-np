// An exhaustive finite check for the 100 remaining cells of AG(2,5).
// The table, the two removed rectangles and the seven slots are fixed.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <map>
#include <vector>
using namespace std;

using Mask = uint32_t;
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask rows = bit(25)-1, cols = bit(30)-1;
const Mask incidence[25] = {
 34636833,35719234,37884036,42213640,50872848,69345793,71581730,
 76022852,83921032,68227344,138938625,142643714,151068708,
 135413832,136578192,276906113,285345026,269748740,271061032,
 272670800,553914433,538452098,539017476,541132296,545392688
};
Mask lines[30];
int pop(Mask m) { return __builtin_popcount(m); }
bool zero(int i, int j) { return !(incidence[i] & bit(j)); }
Mask columns(Mask r) {
    Mask c=cols;
    for (;r;r&=r-1) c &= ~incidence[__builtin_ctz(r)];
    return c;
}
Mask points(Mask c) {
    Mask r=rows;
    for (;c;c&=c-1) r &= ~lines[__builtin_ctz(c)];
    return r;
}
struct Cell { int i,j; };
struct Box { Mask r,c; };
bool contains(Box b, Cell z) { return (b.r & bit(z.i)) && (b.c & bit(z.j)); }
const Box first = {bit(0)|bit(1)|bit(5)|bit(6)|bit(13)|bit(23),
                   bit(2)|bit(4)|bit(7)|bit(8)|bit(12)|bit(19)|bit(23)|bit(24)|bit(28)};
const Box second = {663584,columns(663584)};
vector<Cell> cross;
int degree_[208];
using Set = bitset<208>;
Set compat[208], possible[7], rowCells[25], colCells[30];
Set forcedRows[7], forcedCols[7], forbidden[7];
Box held[7];
int best, least;
array<Mask,7> witness;
uint64_t nodes, leaves;
struct Peak { int area; Mask mask; };
map<pair<Mask,Mask>,Peak> maxima;

// Largest rectangle containing the required rows and columns. For each
// row extension the optimum uses every common column, or dually for columns.
Peak extension(Box b) {
    auto key = make_pair(b.r,b.c);
    auto it=maxima.find(key);
    if(it!=maxima.end()) return it->second;
    Mask fr=points(b.c)&~b.r, fc=columns(b.r)&~b.c;
    bool useRows=pop(fr)<=pop(fc);
    Mask free=useRows?fr:fc;
    Peak peak = {-1,0};
    for(Mask a=free;;a=(a-1)&free) {
        Mask side=a|(useRows?b.r:b.c);
        // Close both sides. Closure can only enlarge the rectangle.
        Mask r=useRows ? points(columns(side)) : points(side);
        Mask c=columns(r);
        assert((b.r & r)==b.r && (b.c & c)==b.c);
        int score=pop(r)*pop(c);
        if(score>peak.area) peak={score,r};
        if(a==0) break;
    }
    maxima[key]=peak;
    return peak;
}

// The current forced cells in slot k require the whole product held[k].
// possible[k] records all cells compatible with every forced cell there.
// Only the first unused slot needs a branch, by permutation of the slots.
void check(Set need, int used) {
    ++nodes;
    if(need.none()) {
        ++leaves;
        // Each separate maximum is allowed to ignore branch-specific
        // exclusions. The extensions still cover the cross, and the
        // original covering problem permits arbitrary overlaps.
        least=min(least,used);
        int area=0;
        array<Mask,7> candidate;
        for(int k=0;k<7;k++) {
            Peak pk=extension(held[k]);
            area+=pk.area;
            candidate[k]=pk.mask;
        }
        if(area>best) { best=area; witness=candidate; }
        return;
    }
    // Count compatible occupied slots cellwise. The three bit planes
    // represent counts 0 through 7 in parallel. Use the smallest count.
    Set one,two,four;
    for(int k=0;k<used;k++) {
        Set carry=one & possible[k];
        four ^= two & carry;
        two ^= carry;
        one ^= possible[k];
    }
    Set next=need;
    for(const Set *plane : {&four,&two,&one})
        if((next & ~*plane).any()) next &= ~*plane;
    if(used==7 && (next & (one|two|four)).none())return;
    int a=-1;
#ifdef __GLIBCXX__
    for(size_t h=next._Find_first();h<cross.size();h=next._Find_next(h))
#else
    for(size_t h=0;h<cross.size();h++) if(next[h])
#endif
        if(a<0 || degree_[h]>degree_[a]) a=int(h);
    assert(a>=0);
    Cell p=cross[a];
    need.reset(a);
    // Assign the first slot covering p. In later branches p must stay
    // out of each earlier slot. Unused slots still have full symmetry.
    for(int k=0;k<min(used+1,7);k++) if(possible[k][a]) {
        Box old=held[k];Set P=possible[k];
        held[k].r |= bit(p.i);held[k].c |= bit(p.j);
        possible[k] &= compat[a];
        // Every completion contains this Cartesian product.
        Set r=forcedRows[k], c=forcedCols[k];
        forcedRows[k]|=rowCells[p.i];
        forcedCols[k]|=colCells[p.j];
        Set covered=forcedRows[k] & forcedCols[k];
        if((covered & forbidden[k]).none()) check(need & ~covered,max(used,k+1));
        forcedRows[k]=r;forcedCols[k]=c;
        possible[k]=P;held[k]=old;
        forbidden[k].set(a);
    }
    for(int k=0;k<min(used+1,7);k++) forbidden[k].reset(a);
}
int main(int argc,char **argv) {
    for(int j=0;j<30;j++)for(int i=0;i<25;i++)if(!zero(i,j))lines[j]|=bit(i);
    assert(columns(first.r)==first.c);
    assert(argc==1 || argc==3);
    int seen=0;
    puts("row,col,cross,min_at_most_7,max_area,box1,box2,box3,box4,box5,box6,box7,nodes,leaves");
    for(int r=7;r<=12;r++)for(int c=0;c<30;c++) {
        if(!zero(r,c)||!zero(r,7)||!zero(11,c))continue;
        if(argc==3 && (r!=atoi(argv[1]) || c!=atoi(argv[2])))continue;
        ++seen;
        cross.clear();maxima.clear();best=-1;least=8;witness.fill(0);nodes=leaves=0;
        for(int i=0;i<25;i++)for(int j=0;j<30;j++) {
            Cell z={i,j};
            if(zero(i,j)&&!contains(first,z)&&!contains(second,z)&&(!zero(i,c)||!zero(r,j)))
                cross.push_back(z);
        }
        int n=(int)cross.size();assert(n<=208);
        Set all;
        for(auto& ss:rowCells) ss.reset();
        for(auto& ss:colCells) ss.reset();
        for(int a=0;a<n;a++) {
            all.set(a);compat[a].reset();
            rowCells[cross[a].i].set(a);colCells[cross[a].j].set(a);
            for(int b=0;b<n;b++)
                if(zero(cross[a].i,cross[b].j)&&zero(cross[b].i,cross[a].j))compat[a].set(b);
            degree_[a]=n-int(compat[a].count());
        }
        for(int k=0;k<7;k++){possible[k]=all;held[k]={0,0};}
        check(all,0);
        if(best>=0) {
            int sum=0;
            for(Mask m:witness) {
                assert(m==points(columns(m)));
                sum+=pop(m)*pop(columns(m));
            }
            assert(sum==best);
            for(Cell z:cross) {
                bool ok=false;
                for(Mask m:witness) if(contains({m,columns(m)},z))ok=true;
                assert(ok);
            }
        }
        printf("%d,%d,%d,%d,%d",r,c,n,least==8 ? -1 : least,best);
        for(Mask m:witness) printf(",%u",unsigned(m));
        printf(",%llu,%llu\n",(unsigned long long)nodes,(unsigned long long)leaves);
        fflush(stdout);
    }
    if(argc==1) assert(seen==100);
}
