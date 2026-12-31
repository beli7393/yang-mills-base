#!/usr/bin/env python3
"""WC-DS test on the smallest non-trivial T5 cube (side n=2, open cube).

Uses only the one-link bound t = tanh(12*beta_W):
  R_{e,e'} = t if links e,e' inside V share a plaquette, else 0.
  B_{e,j} = t if e in V and boundary link j share a plaquette, else 0.
This is a bound calculation, not a proof of WC-DS.
"""
from collections import defaultdict
from math import tanh
from itertools import product

D = 4
n = 2
sites_V = set(product((0, 1), repeat=D))
dirs = range(D)

def add(x, mu, sign=1):
    y = list(x)
    y[mu] += sign
    return tuple(y)

def vlinks():
    out = set()
    for x in sites_V:
        for mu in dirs:
            y = add(x, mu)
            if y in sites_V:
                out.add((x, mu))
    return out

V = vlinks()

def plaquettes_near_V():
    """All unit plaquettes with at least one link in V."""
    out = set()
    for x in product(range(-1, 2), repeat=D):
        for mu in dirs:
            for nu in range(mu + 1, D):
                links = (
                    (x, mu),
                    (add(x, mu), nu),
                    (x, nu),
                    (add(x, nu), mu),
                )
                if any(l in V for l in links):
                    out.add((x, mu, nu))
    return out

def plaq_links(pl):
    x, mu, nu = pl
    return ((x, mu), (add(x, mu), nu), (x, nu), (add(x, nu), mu))

P = plaquettes_near_V()

# interior adjacency by shared plaquette
adj = {e: set() for e in V}
boundary_links = set()
pairs = 0
for pl in P:
    ls = plaq_links(pl)
    ins = [l for l in ls if l in V]
    outs = [l for l in ls if l not in V]
    for e in ins:
        for e2 in ins:
            if e != e2:
                adj[e].add(e2)
        for j in outs:
            boundary_links.add(j)
            pairs += 1

# class c = (x mod 2, direction)
def cls(link):
    x, mu = link
    return (tuple(v % 2 for v in x), mu)

# boundary links per class and incidence pairs (e,j) per class
bl_by_class = defaultdict(set)
pairs_by_class = defaultdict(int)
for pl in P:
    ls = plaq_links(pl)
    ins = [l for l in ls if l in V]
    outs = [l for l in ls if l not in V]
    for e in ins:
        for j in outs:
            c = cls(j)
            bl_by_class[c].add(j)
            pairs_by_class[c] += 1

degrees = sorted({len(adj[e]) for e in V})
p_max = max(pairs_by_class.values())
bl_max = max(len(v) for v in bl_by_class.values())
N2 = (n // 2) ** D  # = 1

print("WC-DS small-cube test (side n=2, V={0,1}^4, open cube)")
print(f"lattice dimension d={D}; sites in V={len(sites_V)}; interior links={len(V)}")
print(f"four-dimensional links: {4*(2**4)} residue classes mod 2Z^4")
print(f"interior-link classes used by V: {len({cls(e) for e in V})} of 64")
print(f"interior graph: degree set={degrees}; every link has 3 interior plaquettes")
print(f"boundary links touching a V plaquette: {len(boundary_links)}")
print(f"boundary classes hit by these links: {len(bl_by_class)} of 64")
print(f"max boundary links in one class: {bl_max}")
print(f"boundary incidence pairs (e,j): {pairs}; max pairs in one class p_max={p_max}")
print(f"N_n=(n/2)^4={N2}")
print()
print("beta_W  tanh(12*beta_W)  r=9*t        margin(1-r)   max_class_direct  direct/N_2")
for beta in (2, 4, 8, 16):
    t = tanh(12 * beta)
    r = 9 * t
    margin = 1 - r
    direct = p_max * t
    # Avoid printing -0.0 or rounding t for large beta; 6 decimals is enough.
    print(f"{beta:6d}  {t:.6f}          {r:.6f}     {margin:+.6f}      "
          f"{direct:.6f}          {direct / N2:.6f}")
print()
print("Read: r = lambda_max(R) = 9*t > 1 at every beta_W >= 2.")
print("The WC-DS factor 1/(1-r) is negative/undefined there, so the WC-DS")
print("boundary cap fails before the class sum can be checked.")
print("The direct class sum p_max*t already exceeds alpha*N_2=alpha<1.")
