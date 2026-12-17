# Two dense Cartesian probe axes over F8

For two axes with two distinct nonbinary probe values each, write r,s for the ratios of the second to first generator weight. The four generator entries, up to scale, are (1,s,r,rs) in cube order (00,01,10,11). The target (a,b) has weights ((1+a)(1+b),(1+a)b,a(1+b),ab). This specializes the [binary-rank test](CARTESIAN_AND_BINARY_RANK.md).

- If r=1 or s=1, no target is valid. Two generator entries differing only in that axis are equal, and the sum of their target weights is the target factor on the other axis. At least one choice makes it nonzero.
- For r,s≠1, the span of 1,r,s,rs over F2 has dimension 3. If 1,r,s are dependent, then s=r or s=r+1, and rs has a nonzero r² term outside span(1,r), since F8 has no subfield of order four. Hence there is exactly one nonzero binary dependence.
- If r=s≠1 the dependence equates corners 01 and 10; the condition is a=b, with eight targets. If rs=1 it equates 00 and 11; the condition is a+b=1, also with eight targets. The two cases cannot overlap because in characteristic two a nontrivial element cannot square to 1.
- Otherwise there is no pair dependence and no one-point dependence. The four-point sum is (1+r)(1+s), which is nonzero. Thus the dependence has weight exactly three. The three target weights sum to zero iff the omitted corner's weight equals 1, since all target weights sum to 1. This is a product of an affine function of a and one of b equaling 1, with exactly seven target pairs.

For instance use F8=F2[z]/(z³+z+1) with binary coefficient encodings 2=z and 4=z². Probe pairs (2,4) and (3,7) have ratios r=2,s=3. Since 1+s+r=0, the omitted corner is 11, and the valid targets are precisely a b=1. This exhibits a dense Cartesian grid valid for some targets over F8, contrasting with the F4 obstruction. This is an algebraic classification for two dense axes only, not a Lean theorem, site verdict, or result about general non-Cartesian probes.
