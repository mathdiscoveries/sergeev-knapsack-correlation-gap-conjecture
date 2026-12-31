# Sharp simultaneous testing and the fractional knapsack correlation gap

[Ivan Sergeev, Conjecture 4.2, p. 24](https://arxiv.org/pdf/2404.00041#page=24)

> **Conjecture 4.2.** For any instance \(I=(a,v)\) (with items of arbitrary size) and any point \(x\in P(a)\), we have
> \[
> \mathrm{CG}(a,v,x)\ge\frac{1-e^{-2}}{2}.
> \]

## Statement

Let \(c=(1-\exp(-2))/2\), where \(\exp\) is the natural exponential.
Use base-two logarithms. In each model let \(n\ge1\) be an integer,
with item set \([n]=\{1,\ldots,n\}\). All vector entries are real,
inequalities are coordinatewise and a dot denotes the sum of coordinate
products. Empty sums are zero. In the two testing models take independent
bits \(X_i\) with \(\Pr(X_i=1)=p_i\). A deterministic adaptive tree is a
rooted binary tree. Given the earlier outcomes it either stops at a leaf
or tests an index absent from the current path, revealing its bit and
following the child for that outcome. Stopping at the root is allowed.
A distribution draws such a tree independently of the bits. Testing
probabilities include both random sources. All maxima below concern
values, with any maximizer allowed in ties.

**1. Knapsack testing.** For all \(a,p\in(0,1]^n\) and \(x\in[0,1]^n\)
with \(\sum_i a_i p_i x_i\le1\), start every path with capacity one.
A test of \(i\) requires remaining capacity at least \(a_i\) before the
outcome is known and consumes \(a_iX_i\). Impose this on every path
and no further bound on the number of nodes. There exists one distribution
on these trees with
\[
                   \Pr(i\text{ tested})\ge c x_i\qquad(i\in[n]).
\]
No larger universal constant is possible, even with all sizes equal,
all success probabilities equal and every \(x_i=1\).

**2. Offline knapsack.** For all \(a\in[0,1]^n\), \(v\in[0,\infty)^n\)
and \(z\in P(a)=\{u\in[0,1]^n:a\cdot u\le1\}\), let \(R\subseteq[n]\)
include items independently with probabilities \(z_i\). Put
\[
 V(R)=\max\left\{\sum_{i\in B}v_i:B\subseteq R,\ 
                         \sum_{i\in B}a_i\le1\right\}.
\]
The empty set is allowed, also when \(R=\varnothing\). Define
\(\mathrm{CG}(a,v,z)=\mathbb E V(R)/(v\cdot z)\) for \(v\cdot z>0\)
and one otherwise. Then
\[
                   \mathbb E V(R)\ge c\,v\cdot z.
\]
The constant is best possible even with unit values, a common positive
size and a common positive inclusion probability. In particular for every
strictly positive value vector the correlation gap is at least \(c\)
at every point \(z\) (the \(x\) of the conjecture).

**3. Split budget.** Let \(S\ge1\) be an integer and \(p\in(0,1)^n\).
An \(S\)-split tree has at most \(S\) internal nodes in the entire
tree and no capacity constraint. Write \(L=\log_2(S+1)\) and
\(h(t)=-t\log_2 t-(1-t)\log_2(1-t)\) for \(0<t<1\).
For every \(w\in\mathbb R^n\), let \(f=\sum_i w_iX_i\). Leaves predict
conditional means. For a deterministic tree \(T\) with reached leaf
\(J_T\), its explained variance is
\(\mathcal E(T)=\operatorname{Var}(f)-\mathbb E[\operatorname{Var}(f\mid J_T)]\).
The entropy linear program has feasible set and optimum
\[
 \mathcal P_S(p)=\{x\in[0,1]^n:\ \sum_i x_i\le S,\ 
                       \sum_i h(p_i)x_i\le L\},\qquad
 P^*_S(p,w)=\max_{x\in\mathcal P_S(p)}
                     \sum_i w_i^2p_i(1-p_i)x_i.
\]
Let \(c_S\) be the infimum over all such \(n,p,w\) with positive
optimum of \(\max_T\mathcal E(T)/P^*_S(p,w)\), maximizing over
deterministic \(S\)-split trees.

There is an absolute integer \(S_0\ge1\) such that for every \(S\ge S_0\),
every \(n,p\) as above and every \(x\in\mathcal P_S(p)\), one distribution
on \(S\)-split trees satisfies simultaneously
\[
 \Pr(i\text{ tested})\ge
 x_i\left(1-\frac{32\log_2 L}{L}\right)\left(c-\frac2{L^2}\right)
 \ge x_i\left(c-\frac{16\log_2 L}{L}\right)\qquad(i\in[n]).
\]
As \(S\) tends to infinity through integers,
\[
             |c_S-c|=O\left(\frac{\log_2\log_2 S}{\log_2 S}\right)
\]
with an absolute implicit constant and threshold.
