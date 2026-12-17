#!/usr/bin/env python3
"""Exhaustive truth-table checks for the grey-component characterization (m <= 4)."""
import argparse
import json
from itertools import product

def is_monotone(f,m):
    return all(not (f>>x & 1) or all((f>>(x | 1<<i)) & 1
        for i in range(m)) for x in range(1<<m))

def grey_components(grey,m):
    left={x for x in range(1<<m) if (grey>>x)&1}
    ans=[]
    while left:
        frontier=[left.pop()]
        mask=0
        while frontier:
            x=frontier.pop()
            mask|=1<<x
            for i in range(m):
                z=x^(1<<i)
                if z in left:
                    frontier.append(z)
                    left.remove(z)
        ans.append(mask)
    return ans

def check(m):
    n=2**m; full=(1<<n)-1
    monotone=[i for i in range(1<<n) if is_monotone(i,m)]
    monos=set(monotone)
    examined=maxc=matched=0
    for a,b in product(monotone,repeat=2):
        if a & ~b:
            continue
        masks=grey_components(b^a,m)
        maxc=max(maxc,len(masks))
        found=set()
        for u in monotone:
            f=a | (b & (full ^ u))
            if f in monos:
                assert all((c & f) in (0,c) for c in masks)
                found.add(f)
        assert len(found)==2**len(masks)
        examined+=1
        matched+=len(found)
    return {"m":m,"monotone_functions":len(monotone),"comparable_pairs":examined,
            "verified_output_choices":matched,"max_components":maxc}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max-m",type=int,choices=[1,2,3,4],default=4)
    print(json.dumps([check(m) for m in range(1,p.parse_args().max_m+1)], indent=2))
