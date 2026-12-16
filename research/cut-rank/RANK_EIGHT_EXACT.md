# Rank eight: 42 edges is exact

For binary matrices of crossing rank eight over F₂, each row and column of weight at most three and no all-one 2-by-2 block, the exact maximum number of ones is 42.

**Upper bound.** The previous [charging bound](https://github.com/goldaj/p-vs-np/commit/44adb0bef18925c4a7b91af7bb4b18e8e021d0cf) gives at most floor(117·8/22) = 42.

**Witness.** Index rows and columns by the seven nonzero triples over F₂; set F(a,x)=1+a·x. Each row or column has three ones. Distinct rows meet exactly once, so F is C4-free. The rows span affine linear functions restricted to the seven points: the rows at e₁,e₂,e₁+e₂ sum to the constant one, and then the coordinate functions lie in the span. These four evaluations are independent, since a linear functional constant on the seven nonzero points must vanish. Thus F has rank four and 21 ones. The block diagonal matrix F⊕F has rank eight and 42 ones.

The [previous exact maxima](https://github.com/goldaj/p-vs-np/commit/25d85fd265a907d8bf87b71ccf0bc64f236d7708) for ranks one through seven were 3, 6, 12, 21, 24, 30 and 33. At rank nine, a disjoint 3-star added to F⊕F gives 45; the existing upper bound gives 47. A hypothetical rank-nine example above 45 must be connected (sum the exact bounds over any partition of rank nine) and have no leaf (pivoting on its single incident edge removes exactly one rank and at most three edges). The rank-nine maximum is not resolved here.

This is an analytic fixed-matrix result. It was not checked in Lean or submitted as an OpenGoat result; it makes no claim about expansions across unrestricted varying cuts.
