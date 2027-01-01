# A common testing guarantee for all items

We prove the three assertions in order, using a slightly more flexible
accounting of costs for the last one. The construction has a single
initial chain. Its first success, or a private clock, sends the procedure
to a block of tests of smaller items. The chain alone suffices for the
largest items. We certify the contribution of the blocks by a finite
cover of a two-dimensional load triangle.

Write \([t]_+=\max(t,0)\). For \(t\ge0\) define
\[
 k(t)=\int_0^1 e^{-tv}\,dv,\qquad
 \mu(t)=\int_0^1(1+tv)e^{-tv}\,dv=2k(t)-e^{-t},\qquad
 c=k(2)=(1-e^{-2})/2 .
\]
Both functions equal one at zero and are nonincreasing by their integrands.
For \(t>0\), \(k(t)=(1-e^{-t})/t\). We use \(\ln\) for natural
logarithms and \(\log_2\) for information in bits. All implied constants
in the asymptotic estimates below are absolute.

## 1. Three tools for constructing blocks

**Lemma 1 (hidden data).** Suppose a finite procedure with independent
private randomness examines each item at most once. Data vectors of
different items are independent. If the procedure accesses an item's
data only upon examination, the event of examining it is independent
of its data. This includes a private enablement bit of mean \(e_i\)
sampled independently for each item and hidden until examination. If
exactly the enabled examinations are real tests, their probabilities
are \(e_i\) times the respective examination probabilities.

Indeed, fix everything except the data of \(i\), treating any hidden
enablement as part of those data. All actions through the choice to
examine \(i\), or through termination without it, are then fixed.
This proves the assertion. In particular we may examine a virtual bit
\(E_iX_i\) by returning zero without testing when \(E_i=0\).
For the applications each enabled examination uses only the tested
bit and the seed. Pre-sample private choices for all possible histories,
then contract disabled calls to their prescribed continuations. Each
seed gives a deterministic tree on the actual bits. There are finitely
many such trees because the depth is at most \(n\). All continuous
times below have measurable order comparisons. Break finite ties by
a fixed order of event types and then by index, and ignore infinite
times. Null histories can always be stopped.

**Lemma 2 (one or two successes).** On a finite set \(J\) let independent
bits \(Y_i\) have means \(p_i>0\) with \(\sum_J p_i\le\lambda\).
There is a random ordered subset, chosen independently of the bits,
which when examined until exhaustion or the \(j\)-th success gives
every item examination probability exactly \(k(\lambda)\) for \(j=1\)
or exactly \(\mu(\lambda)\) for \(j=2\).

To prove this, use coordinates for the probabilities of both examination
and success. For any mixture of orders the vector \(z\) of these
coordinates satisfies
\[
 z_i\ge0,\qquad \sum_{i\in I}z_i\le
 f(I)=\mathbb E\min\bigl(j,\sum_{i\in I}Y_i\bigr)
 \quad(I\subseteq J),
\]
by counting successes on each realization. Conversely, for any linear
objective discard indices of nonpositive coefficient and order the
rest by decreasing coefficient, breaking ties by index. Each prefix
has exactly its truncated count of successes, so its inequality is
tight. The objective on the retained indices is a nonnegative sum
of prefix sums with weights the successive coefficient drops down
to zero. Thus this order attains an upper bound for the objective on
the displayed region. The region lies in the convex hull of order
vectors. Indeed, for an outside point \(z\), a nearest hull point \(v\)
exists by compactness. Differentiating the squared distance to \(z\)
along segments from \(v\) to any hull point \(u\) gives
\((z-v)\cdot(u-v)\le0\), contradicting the objective bound for
coefficient vector \(z-v\).

For \(\phi(h)=\min(j,h)\), splitting a bit of mean \(b+b'\le1\)
into independent bits of means \(b,b'\) changes the conditional
expectation given the other count \(h\) by
\(bb'(\phi(h+2)-2\phi(h+1)+\phi(h))\le0\).
Split every bit of \(I\) into \(M>1\) equal parts by repeated splitting.
For \(t=\sum_I p_i\), the zero-count probability
\(\prod_I(1-p_i/M)^M\) tends to \(e^{-t}\), using
\(\ln(1-u)=-u+O(u^2)\) near zero. The one-count probability is
the zero-count probability times \(\sum_I p_i/(1-p_i/M)\), hence
tends to \(te^{-t}\). This includes original probabilities one.
The original truncated expectations are therefore at least
\(1-e^{-t}=tk(t)\) or \(2-(2+t)e^{-t}=t\mu(t)\).
Monotonicity gives all inequalities for \(z_i=p_i k(\lambda)\)
or \(p_i\mu(\lambda)\), respectively. Divide by \(p_i\) using
Lemma 1. The empty order handles an empty set.

**Lemma 3 (unequal loads).** Each of a finite set of independent costs
lies in \([0,a_i]\), has mean at most \(d_i>0\), and is revealed
at examination. Suppose \(\sum_i d_i\le s\). For \(r,a\ge0\) set
\[
 G(s,r,a)=
 \begin{cases}
 \displaystyle\int_0^1\left[1-\frac{1-e^{-st/r}}{1-a/r}\right]_+dt
       & a<r,\\
 0 & a\ge r .
 \end{cases}                                                     \tag{1}
\]
In capacity \(r\) starting empty, one feasible procedure examines each
\(i\) with probability at least \(G(s,r,a_i)\).

A second version starts with independent initial consumption in \([0,r]\)
of mean at most \(U\). For \(0<R\le r\) and all \(a_i\le r-R\),
one procedure examines only at consumption at most \(R\), giving
every probability at least \([1-U/R]_+ k(s/R)\). If \(U\le R\)
the final expected consumption is at most \(R-(R-U)e^{-s/R}\).

For the first version stop if \(r=0\), otherwise put \(R=r\).
For the second stop if \(U\ge R\), which also works at equality.
Take fresh independent priorities with densities
\[
             f_i(t)=e^{-d_i t/R}/k(d_i/R),\qquad 0\le t\le1 .
\]
In increasing priority order, place adjacent intervals of lengths \(d_i\)
starting at zero. For item \(i\) with interval starting at \(b\) put
\[
 Q_i=e^{-b/R}k(d_i/R)
      =\frac1{d_i}\int_b^{b+d_i}e^{-u/R}\,du.
\]
Fix the order. At the turn of \(i\) require enough capacity for \(a_i\)
in the first version and consumption at most \(R\) in the second.
Let \(P_i\) be the probability of meeting this requirement for the given
order, averaging over the initial state, previous costs and coins. This
number is determined recursively from laws. When allowed, examine with
fresh probability \(\min(1,\alpha Q_i/P_i)\), skipping if \(P_i=0\),
where \(\alpha=1\) or \(1-U/R\) respectively. Thus the examination
probability given the order is \(\min(P_i,\alpha Q_i)\), and its
expected cost contribution is at most \(\alpha d_i Q_i\) by Lemma 1.
Summing up to \(b\) bounds added mean consumption by
\(\alpha R(1-e^{-b/R})\).

In the first version for \(a_i<R\) failure to fit requires consumption
above \(R-a_i\). Markov's inequality gives
\(P_i\ge\Phi_i(e^{-b/R})\), where
\(\Phi_i(x)=[(x-a_i/R)/(1-a_i/R)]_+\).
As \(0\le\Phi_i(x)\le x\) on \([0,1]\), the examination probability
is at least \(k(d_i/R)\Phi_i(e^{-b/R})\). Larger sizes have bound zero.

To average over orders, condition on the priority of \(i\) being \(t\).
Each other item \(j\) precedes it independently with probability
\((1-e^{-d_jt/R})/(1-e^{-d_j/R})\), by integrating its density.
Thus each factor in the conditional expectation of \(e^{-b/R}\)
is \(1-(1-e^{-d_j/R})\Pr(T_j<t)=e^{-d_jt/R}\).
Writing \(D_*=\sum_j d_j\), the product is \(e^{-(D_*-d_i)t/R}\).
The conditional mean of the maximum of two affine functions dominates
their maximum at the mean. Applying this to \(\Phi_i\) and integrating
against \(f_i\) cancels the normalizing factor, giving at least
\[
 \int_0^1\left[\frac{e^{-D_*t/R}-(a_i/R)e^{-d_it/R}}{1-a_i/R}\right]_+dt
 \ \ge\ G(s,R,a_i).
\]
The last inequality uses \(D_*\le s\) and \(e^{-d_it/R}\le1\).

In the second version the mean at \(b\) is at most
\(U+\alpha R(1-e^{-b/R})=R-(R-U)e^{-b/R}\), also giving the
final bound at \(D_*\le s\). Markov's inequality gives
\(P_i\ge\alpha e^{-b/R}\ge\alpha Q_i\).
The same priority product now gives mean examination probability
\(\alpha\int_0^1 e^{-D_*t/R}dt\ge\alpha k(s/R)\).
The threshold ensures room on every examination. This proves both versions.

## 2. The two blocks

For now let each item have a success bit of mean \(0<p_i\le1\),
size \(0<a_i\le1\), and a nominal load \(d_i\ge a_i p_i\), with
\(\sum_i d_i\le1\). Call sizes in \((0,1/3]\) tiny, \((1/3,1/2]\)
medium and \((1/2,1]\) big. Tiny and medium items together are small.
Let \(s,m\) be the total nominal loads of the tiny and medium items
respectively. The initial chain charges the size on success and zero
on failure. A block uses only unexamined small items, charging medium
items in the same way. For tiny items in blocks we allow any cost in
\([0,a_i]\) of mean at most \(d_i\), possibly dependent on their own bit.
All pairs of bits and costs are independent across items. The aim is
to examine every item with probability at least \(c\).

Choose a policy \((\ell,v,y,w)\in[0,1]^4\) from \(s,m\) alone.
Use the abbreviations
\[
 z=e^{-3m},\quad K=k(3m),\quad d=3m\mu(3m)=2-(2+3m)e^{-3m},
 \qquad U=\tfrac23(1-e^{-3s/2}).
\]

**Lemma 4.** For any given available subset with its original product
law there are two feasible blocks, one for residual capacity \(r\in[0,1]\)
and one for full capacity. For each available item of size \(a\) they
simultaneously give the following lower bounds on examination probabilities.
\[
\begin{array}{c|cc}
 &R(r)\text{ in residual capacity}&A\text{ in full capacity}\\ \hline
 \text{medium}&\ell K\,{\bf1}_{a\le r}
        &(1-v)[1-2U]_+k(2m)+v\mu(3m)\\
 \text{tiny}&(1-\ell(1-z))G(s,r,a)
        &(1-v)k(3s/2)+vV
\end{array}                                                       \tag{2}
\]
Here \(g=G(s,1,a),\ h=G(s,1/2,a)\) and
\(V=g(1-d/2)-[g/2-h]_+\min(d,2-d)\).

The sum of available medium success probabilities is at most \(3m\)
since \(p_i\le d_i/a_i\). In residual capacity, with probability
\(\ell\) run Lemma 2 for one success on just the fitting medium items,
with \(\lambda=3m\). End the block on success. Conditional on choosing
this phase the probability of a success is at most \(3mK=1-z\)
by the exact marginals. Otherwise, including omission of this phase,
use Lemma 3 in capacity \(r\) for the tiny items, whose laws remain
unchanged. At zero capacity use an empty block.

In full capacity with probability \(1-v\) first use the threshold
version of Lemma 3 for tiny items with \(R=2/3\), starting empty.
The final mean is bounded by \(U\). Follow with the same version for
medium items with \(R=1/2\), using the law of this random initial
consumption when computing the coins. The medium costs and fresh
priorities are independent of the first phase. These are precisely
the terms with weight \(1-v\).

With probability \(v\) instead run Lemma 2 for two successes on the
medium items with \(\lambda=3m\). Before a second success at least
\(1/2\) remains. The observed count \(N\in\{0,1,2\}\) has mean at
most \(d\). Run the first version of Lemma 3 for tiny items with
capacity \(1-N/2\), discarding any surplus. The three respective
bounds are \(g,h,0\) with \(g\ge h\ge0\), since (1) is nondecreasing
in capacity. In fact increasing \(r>a\) reduces the numerator of the
fraction subtracted in (1) and increases its denominator.

Fix \(t=\mathbb E N\) and minimize the expected bound over all laws on \(\{0,1,2\}\) of mean \(t\). Since these include the block's law,
the minimum is a lower bound for the block's expected bound. The three probabilities are precisely the convex weights, so the pairs of mean and expected bound
for these laws fill the slice at \(t\) of the convex hull of \((0,g),(1,h),(2,0)\). The minimum height is the chord \(g(1-t/2)\) when
\(h\ge g/2\), and the two segments through \((1,h)\) otherwise.
Both descriptions give a nonincreasing function, so the minimum at
\(d\) is a lower bound, equal to \(V\). This proves (2).

## 3. Exits from the initial chain

Set \(b_i=1\) for big items, \(2a_i y\) for tiny items and \(2a_i w\)
for medium items. Then \(0\le b_i\le\min(1,2a_i)\).
Write \(u_i=p_i b_i\). Independently for each item sample a private
time \(T_i\) with
\[
        \Pr(T_i\le t)=(1-e^{-u_i t})/p_i\qquad(0\le t\le1),       \tag{3}
\]
putting the remaining probability at infinity. This is valid since
the right side is nondecreasing and at most \(b_i t\).
For each item add two independent exponential clocks of rates
\[
 \lambda_i^{\rm pad}=b_i(d_i/a_i-p_i),\qquad
 \lambda_i^{\rm full}=(2-b_i/a_i)d_i .                            \tag{4}
\]
Add one more full clock of rate \(2(1-\sum_i d_i)\). All rates are
nonnegative. A clock of rate \(\lambda\) survives to \(t\) with
probability \(e^{-\lambda t}\), and rate zero means infinity.
All times and clocks are mutually independent and independent of the
item data.

Examine items in increasing finite time until the first success,
the first clock ring, or time one. A success of \(j\) leads to the
residual block at \(1-a_j\). A padding ring for \(j\) reserves \(a_j\)
and leads to exactly the same residual capacity, **without examining**
or excluding \(j\) if still unexamined. All clocks remain active after
failures, including those attached to failed items. A full ring or
reaching time one without exit leads to the full block. Only unexamined
items are available. Every initial examination starts with capacity
one, so the procedure is feasible on every path.

**Lemma 5 (exit and availability).** Up to time one the no-exit
probability is \(e^{-2t}\). Direct examination on the chain has
probability \(b_i c\). Given an exit cause and time \(t\), excluding
the successful item if the cause is a success, the indicators of
remaining unexamined are independent with respective probabilities
\[
             D_i(t)=1-\frac{1-p_i}{p_i}(e^{u_i t}-1).
\]
The same law holds at the terminal atom \(t=1\) with no prior exit.
Given the unexamined set as well, its data have the original product law.

Indeed, sample the input in advance for analysis. The potential success
time is \(T_i\) for a successful bit and infinity otherwise. Its survival
is \(1-p_i\Pr(T_i\le t)=e^{-u_i t}\). These times are independent
of each other and of all clocks. The three rates per item sum to
\(2d_i\), and the total including the extra clock is two. Hence a
cause of rate \(\lambda\) has exit density \(\lambda e^{-2t}\),
with remaining mass \(e^{-2}\) at the deadline. For direct examination
of \(i\), its own time has density \(b_i e^{-u_i t}\) and every other
cause, including both of its private clocks, must survive. Their joint
survival is \(e^{-(2-u_i)t}\). Integration gives \(b_i c\).

For the conditional law, in the density of an exit by a particular
cause, each other item contributes its own survival factor. Inserting
any separate restrictions on these items replaces each such factor
by the probability of survival together with its restriction. This
product identity gives the claimed conditioning for almost every
exit time, and directly at the deadline by the survival product.
A clock exit imposes only survival on every potential success, even
for the clock's own item. Under survival the probability of \(T_i>t\)
is \((1-\Pr(T_i\le t))e^{u_i t}=D_i(t)\). For \(T_i>t\) survival
is automatic, so the item's data are untouched. In particular at
\(p_i=1\) we get \(D_i(t)=1\). No unexamined data enter the earlier
history, and the blocks use fresh randomness. This proves Lemma 5.

**Lemma 6 (a focal small item).** Fix one small item of size \(a\)
and write \(b=b_i,\ p=p_i,\ u=pb\). Use its row of (2) and put
\[
\begin{aligned}
 B&=R(1/2),\\
 W&=\inf_{0\le r\le1/2}
       \left\{\left(2-\frac1{1-r}\right)A+\frac{R(r)}{1-r}\right\},\\
 H&=2\{s(1-y)+m(1-w)\}A+2(sy+mw)B+(1-s-m)W,\\
 \rho&=e^{-2}/c,\qquad \gamma=(1-\rho)/2,\qquad
 \delta=(1/2-\rho)/2 .
\end{aligned}                                                     \tag{5}
\]
The examination probability divided by \(c\) is at least
\[
 F=b+(H-uB)\{1-\gamma b+u(\gamma-\delta b)\}
               +\rho A\{1-b+u(1-b/2)\}.                          \tag{6}
\]
For a lower bound uniform in the focal mean it suffices to check
\(u=0\) and \(u=u_*\), with \(u_*=2y\min(a,s)\) for tiny items
and \(u_*=2w\min(a,m)\) for medium items.

To see this, consider exit rates weighted by the appropriate block
bound conditional on the focal item being available. Small-item
successes and padding together have rate \(2(sy+mw)\), always
leaving at least \(1/2\). As \(R\) is nondecreasing, each gets at
least \(B\). Small-item full clocks have rate
\(2\{s(1-y)+m(1-w)\}\). A big item of size \(1-r\) has combined
success and padding rate \(d_j/(1-r)\) and full rate
\(d_j(2-1/(1-r))\), giving at least \(d_j W\).
At \(r=0\) the expression for \(W\) is \(A\), so the extra full
clock supplies at least \(W\) per unused unit of load.

The focal success itself precludes further examination. Remove only
its rate \(u\) from the coefficient of \(B\). Its padding and full
clocks still allow availability with probability \(D_i(t)\).
Because \(a p\le d_i\) and \(p\le1\), we have
\(0\le u\le u_*\le 2(sy+mw)\). In particular \(H-uB\ge0\).
Lemmas 4 and 5 now give the following sum of disjoint contributions,
from direct examination, exits before one, and the deadline.
\[
 bc+(H-uB)\int_0^1 e^{-2t}D_i(t)\,dt+e^{-2}A D_i(1).
\]
For \(x=bt\in[0,1]\) expand the exponential in \(D_i\) and regroup
the absolutely convergent series to get
\[
 D_i(t)=1-x+\sum_{j=1}^\infty p^j\frac{x^j}{j!}
                           \left(1-\frac{x}{j+1}\right)
 \ge 1-bt+u(t-bt^2/2).
\]
Every discarded term is nonnegative, also for \(p=1\).
Against the probability density \(e^{-2t}/c\) on \([0,1]\),
integration by parts gives moments of \(t,t^2/2\) equal to
\((1-\rho)/2\) and \((\gamma-\rho/2)/2=\delta\).
This proves (6). The moments imply \(0<\delta<\gamma<1\).
The quadratic coefficient of \(u\) is \(-B(\gamma-\delta b)\le0\),
so \(F\) lies above its endpoint chord, including the trivial
one-point case \(u_*=0\).

## 4. One policy for each pair of loads

**Lemma 7 (bounds over intervals).** With policy and class fixed,
\(A,B,R(r),W\) are nonnegative and nonincreasing separately in
\(s,m,a\), even when their formulas are evaluated on the entire
square \(0\le s,m\le1\). For the medium formula on \([1/3,1/2]\),
\[
                     W=\min\{(1-2a)A/(1-a),2B\}.                \tag{7}
\]
For the tiny formula on \([0,1/3]\) take any partition of
\([a,1/2]\). A lower bound for \(W\) is the minimum of
\((1-2a)A/(1-a)\) and, for each consecutive pair \(r_0<r_1\),
\[
                 \frac{1-2r_1}{1-r_1}A+\frac{R(r_0)}{1-r_0}.     \tag{8}
\]

Indeed, (1) decreases weakly with \(s,a\), including its zero branch.
The envelope in Lemma 4 increases weakly in the two input heights
by its minimization description and decreases weakly in its mean.
Here \(d\) increases with \(m\) since the derivative of
\(2-(2+t)e^{-t}\) is \((1+t)e^{-t}\). Also \(U\) increases with
\(s\) and \(z\) decreases with \(m\). These facts and monotonicity of
\(k,\mu\) prove the assertions for (2). The infimum in (5) has
nonnegative coefficients, preserving these monotonicities.

Below \(a\), the residual term vanishes and the coefficient of \(A\)
decreases to \((1-2a)/(1-a)\). For medium sizes above or at \(a\),
the expression is affine in \(1/(1-r)\) and has endpoint values
at least \((1-2a)A/(1-a)\) at \(a\) and exactly \(2B\) at \(1/2\).
The limit from below proves (7), including \(a=1/2\). For tiny sizes
\(R(a)=0\), also at \(a=0\). On each partition interval the first
term decreases and the second increases weakly. Taking opposite
endpoints gives (8).

**Lemma 8 (medium sizes at low loads).** If \(s+m\le1/8\), policy
\((1,1,1,1)\) gives \(F\ge1\) on the entire medium interval.

We use \(\rho>312/1000,\ \gamma<344/1000,\ \mu(3/8)>97/100\),
verified below by integer bounds. Write \(\varepsilon=1/2-a\),
so \(0\le\varepsilon\le1/6\), \(b=1-2\varepsilon\) and
\(A=\mu(3m)>97/100\). Now
\[
 3\varepsilon\le\frac{4\varepsilon}{1+2\varepsilon}\le1/2,\qquad
 B=k(3m)\ge1-3m/2\ge13/16
\]
using \(e^{-t}\ge1-t\). Thus \(W\ge3\varepsilon A\) by (7)
and \(A\le1\). As \(u\le2m\), \(H-uB\ge(7/8)W\). Dropping
nonnegative terms in (6) yields
\[
 F\ge1-2\varepsilon+\varepsilon A
       \left\{\tfrac{21}{8}(1-\gamma)+2\rho\right\}\ge1
\]
since \((97/100)((21/8)(656/1000)+624/1000)>2\).
This includes \(\varepsilon=0\) without needing slack there.

**Lemma 9 (finite cover).** For every \(s,m\ge0,\ s+m\le1\) there
is a single policy giving \(F\ge1\) for both small classes at all their
sizes and for the full range \(0\le u\le u_*\).

Here is the finite certificate. The program `verify.py` contains the
subdivision and policy choices inline and recomputes all bounds by
integer arithmetic. The policy rows give \(16(\ell,v,y,w)\).
\[
\begin{array}{c|rrrr}
0&16&16&16&16\\
1&8&4&16&16\\
2&8&6&0&4\\
3&0&4&0&16\\
4&10&7&14&6\\
5&16&5&8&2\\
6&14&6&10&2\\
7&12&5&16&12\\
8&4&8&0&0
\end{array}
\]

**Cover.** Start with denominator \(n=16\) (local grid notation)
and the closed cells
\[
 [i/n,(i+1)/n]\times[j/n,(j+1)/n]\ \cap\ \{s+m\le1\},
 \qquad i,j\ge0,\quad i+j<n,
\]
where the intersection applies to the whole rectangle. Traverse in
lexicographic order of \(i,j\). A digit in the string TREE assigns a
policy. A dot replaces that cell recursively by the cells of denominator
\(2n\) with indices \((2i+e,2j+f)\), in lexicographic order of
\((e,f)\in\{0,1\}^2\), skipping index sums at least \(2n\).
The initial cells cover the load triangle and the children cover each
parent. Indeed all its interior points off the grid lines are covered
and the finite union of closed cells contains their closure. Thus all
shared edges, vertices and the hypotenuse are included. At a tie take
the first containing terminal cell. If \(i+j+2\le n\) use all four
vertices. Otherwise the diagonal cuts off just the upper right corner,
leaving the triangle with the remaining three vertices.

**A lower bound for a whole cell and size interval.** Use 80 equal
closed intervals in each of \([0,1/3]\) and \([1/3,1/2]\), using
the indicated class formula even on its added endpoint. Write
\([a_-,a_+]\) for one such interval. By Lemma 7 lower-bound
\(A,B,W\) at the upper corner \(((i+1)/n,(j+1)/n,a_+)\), even
when that load corner lies outside the triangle. For tiny items use
80 equal residual intervals from \(a_+\) to \(1/2\) in (8), including
also the separate bound up to \(a_+\). Denote the resulting lower
values by \(A_0,B_0,W_0\).

With these replacements \(H\) is affine in \(s,m\). Let \(H_0\)
be a lower bound for its minimum at the vertices, hence throughout
the cell by convex combination. Let \(b_-,b_+\) bound \(b\) at
the two size endpoints. For the first endpoint in Lemma 6 take
\(u_-=u_+=0\), and for the other bound \(u_*\) at the lower and
upper corners by its nondecreasing formula. At each **actual** point
\(2(sy+mw)-u\ge0\), and the coefficients of \(A,W\) in \(H-uB\)
are also nonnegative. Replace all three quantities in this combined
expression by their lower bounds before minimizing the affine part.
It follows that
\[
                      H-uB\ge[H_0-u_+B_0]_+.                     \tag{9}
\]
The \(B_0\) inside \(H_0\) and the subtracted \(B_0\) must be the
same. Taking the positive part uses \(H-uB\ge0\).
Both multipliers in braces in (6) are nonnegative, decrease with
\(b\), and increase with \(u\) on \([0,1]^2\), by the moment bounds
in Lemma 6. Consequently we may use
\[
 b_-+[H_0-u_+B_0]_+\{1-\gamma b_++u_-(\gamma-\delta b_+)\}
      +\rho A_0\{1-b_++u_-(1-b_+/2)\}.                           \tag{10}
\]
This bounds each of the two endpoints. Concavity handles their
interior. No monotonicity of the complete expression \(F\) is assumed.

**Arithmetic.** The fixed point scale is \(Q=10^{24}\).
Every division written as a floor in the program is mathematical floor,
including on signed inputs. The upward operation is
\(\lceil p/q\rceil=-\lfloor-p/q\rfloor\) for \(q>0\).
Grid loads have denominator 256, sizes and capacities 19200.
Size increments are respectively 80 and 40 in these units. For a
tiny upper size numerator \(a'\), \(9600-a'\) is divisible by 80.
Policy entries and all vertex coordinates are rational.

For the exponential routine take \(0\le x\le6\), \(t=x/64\).
For \(j\ge1\) write
\[
 E_j=1-t/j+t^2/(j(j+1))-\cdots=1-(t/j)E_{j+1}.
\]
The alternating terms decrease in magnitude to zero, so \(0\le E_{17}\le1\).
Starting from that interval, iterate \(j=16,\ldots,1\), subtracting
the upper product rounded up for the lower endpoint, and the lower
product rounded down for the upper endpoint. This encloses \(E_1=e^{-t}\).
Six outward-rounded squarings of nonnegative intervals enclose
\(e^{-x}\). In particular the bounds at \(2\) give bounds for
\(\rho=2e^{-2}/(1-e^{-2})\) by monotone substitution. Reverse endpoints
for \(\gamma,\delta\). The checks for Lemma 8 use these bounds and
\(\mu(3/8)=(16-19e^{-3/8})/3\).

For (1) only \(s>0,\ a>0\) are needed at upper grid corners.
For \(r\le a\) use zero. For \(r>a\) the unclipped integrand is
\((r e^{-st/r}-a)/(r-a)\), positive until \(st/r=\ln(r/a)\).
For any \(0\le Z\le s/r\), integrate this unclipped expression up
to \(t=rZ/s\) and discard the rest. Together with nonnegativity this gives
\[
 G(s,r,a)\ge
 \left[\frac{r\{r(1-e^{-Z})-aZ\}}{s(r-a)}\right]_+.              \tag{11}
\]
The optimal cutoff is \(Z=\min(s/r,\ln(r/a))\).
To choose a rational cutoff, repeatedly extract factors of two
from \(r/a\), adding a lower bound for \(\ln2\) each time. For the
remaining ratio \(1\le v\le2\), and for 2 itself, use the first
32 terms of
\[
 \ln v=2\sum_{k=1,3,5,\ldots}\frac{((v-1)/(v+1))^k}{k}.
\]
This follows by integrating the geometric series for \(2/(1-z^2)\)
from zero to \((v-1)/(v+1)\le1/3\). The powers are exact rational
powers and the positive terms are rounded down individually. Take the
lesser of this accumulated lower logarithm and \(s/r\) rounded down.
Then \(0\le Z\le\ln240<6\) since \(r\le1,\ a\ge1/240\) and the
series for \(e^6\) through degree six exceeds 240. The argument
range is checked on every exponential call. Use the upper exponential
endpoint in (11) and floor the signed quotient before clipping.

The remaining computations have the following directions.

* At positive \(t\) use the upper exponential endpoint in
  \(k(t)=(1-e^{-t})/t\). Use both endpoints for
  \(d=2-(2+3m)e^{-3m}\), reversing them under subtraction.
  Divide the lower \(d\) by \(3m>0\) for a lower \(\mu(3m)\).
  Use lower exponentials for \(z\) and
  \([1-2U]_+=[(4e^{-3s/2}-1)/3]_+\).
* For \(V\), use the upper \(d\) with the lower \(g,h\) by the
  envelope monotonicities. The code checks \(0\le d\le2\) for
  these endpoints and \(g\ge h\ge0\) for the lower heights.
  Evaluate the whole envelope numerator before flooring. Floor
  the mixtures and residual products. In (8) compute the first term
  as \(A_0-r_1 A_0/(1-r_1)\) rounding the subtraction operand up.
  For the second term floor the residual product, then its quotient.
* For the vertices use
  \(2(s+m)A_0+2(sy+mw)(B_0-A_0)+(1-s-m)W_0\),
  with exact signed differences, flooring only the combined value.
  For \(b,u\) round lower endpoints down and upper endpoints up.
  In (9) subtract the ceiling of the product. In the first brace of
  (10) use upper \(\gamma,\delta\) in the negative terms and lower
  \(\gamma\) in the positive term, flooring the signed sum.
  Floor the second brace and use lower \(\rho\). The program checks
  the resulting brace bounds are nonnegative before multiplying,
  and floors the combined contribution of both products.

**Finite result.** The string is consumed exactly. The counts of
terminal cells at denominators \(16,32,64,128,256\) are respectively
\(79,102,384,269,44\), totaling 878. The sum of twice their areas is
one. Each cell uses its single policy for all 320 endpoint calculations.
Policy 0 occurs only when \(8(i+j+2)\le n\). For those cells the
medium calculations are superseded by Lemma 8. Every remaining
calculation gives at least \(10001/10000\). The least such lower bound is
\[
                  \frac{1000129606140155770654534}{10^{24}}>1 .
\]
It occurs at \(n=64,\ i=25,\ j=11\), policy 1, tiny interval
\([79/240,1/3]\), \(u=0\). These checks and Lemma 8 prove Lemma 9.

## 5. Sharpness and the offline pointwise inequality

For the knapsack assertion drop \(x_i=0\), taking the empty tree
if nothing remains. Independently enable each remaining item with
probability \(x_i\), hidden as in Lemma 1. Apply the construction to
virtual bits \(E_i X_i\) of means \(x_i p_i\), with nominal loads
\(a_i x_i p_i\) and costs \(a_i E_iX_i\) everywhere. Big items
get examination probability \(c\) on the chain. Lemmas 6 and 9 give
at least \(c\) for all other items. Because disabled examinations
charge zero and reservations only reduce capacity, after contraction
every real test fits even on paths of input probability zero.
Lemma 1 gives the desired simultaneous probabilities \(c x_i\) or
larger.

For the offline assertion omit all zero sizes and all \(z_i=0\).
Use the remaining inclusion indicators as bits of means \(z_i\),
with \(x_i=1\) in the testing theorem. If there are none, start with
the empty selection. The tested successes form a feasible subset of
\(R\), and each has probability at least \(cz_i\) by independence
of testing from its own outcome. Include also all sampled zero-size
items, contributing their full expected value. Nonnegativity then
gives expected value at least \(c\,v\cdot z\). The optimum dominates
each realized selection, including for an empty sample.

In [Sergeev, §§1.3 and 4.1](https://arxiv.org/pdf/2404.00041#page=24)
the point called \(x\) is our \(z\) in the fractional polytope,
sizes lie in \([0,1]\) and values are positive. Definition 2.1
and the displayed extension in the [proof of Lemma 2.3](https://arxiv.org/pdf/2404.00041#page=12)
give exactly the ratio for positive denominator, including points with
some zero coordinates. For positive values, zero denominator forces
\(z=0\), of feasible empty support, with extended value one. The last
clause of the printed lemma repeats feasible support while describing
the complement of its displayed domain. We use the displayed extension.
For nonnegative values the convention one at every zero denominator
is part of our statement and requires no continuity claim.
This proves Conjecture 4.2.

For both sharpness assertions use the class-one family of
[Sergeev, Example 4.1](https://arxiv.org/pdf/2404.00041#page=20) with its small parameter equal to twice ours.
Take \(n\ge2,\ a=1/2+\varepsilon,\ 0<\varepsilon\le1/2\), common
mean \(p=1/(na)\), and all \(x_i=1\). The load is one and at most
one success can be tested. If all testing probabilities are at least
\(\theta\), the expected number of tested successes is at least
\(np\theta\) by Lemma 1 and at most the probability of any success.
Thus
\[
       \theta\le a\bigl(1-(1-1/(na))^n\bigr).
\]
With unit values and \(z_i=p\) the offline optimum is the indicator
of any success, giving exactly this ratio. Let \(n\to\infty\) for
fixed \(a\) and then \(\varepsilon\downarrow0\). The upper bound
tends to \(c\), ruling out each strictly larger uniform factor.

## 6. From capacity to a bound on the total number of splits

Now \(0<p_i<1\) and \(S\ge1\) is an integer. Write \(K_S=S+1\),
\(L=\log_2 K_S\), \(h_i=-p_i\log_2 p_i-(1-p_i)\log_2(1-p_i)\)
and \(g_i=w_i^2p_i(1-p_i)\) for real weights \(w_i\).
The entropy linear program maximizes \(g\cdot x\) over
\[
             0\le x_i\le1,\qquad \sum_i x_i\le S,\qquad
                       \sum_i x_i h_i\le L.                      \tag{12}
\]

**Lemma 10 (information and gain).** For a fixed \(S\)-split tree the
vector \(M_i=\Pr(i\text{ tested})\) satisfies (12) and its explained
variance for \(f=\sum_i w_i X_i\) equals \(g\cdot M\).

Indeed each leaf specifies exactly the bits tested on its path.
The untested bits still have the independent original laws, so the
conditional variance is the sum of \(g_i\) over them. Subtracting
its expectation from \(\sum_i g_i\) gives the formula. The sum of
the \(M_i\) is expected depth, at most \(S\), and the coordinate
bounds hold. For a reached leaf of mass \(P\), its information
\(-\log_2 P\) is the sum of the negative logarithms of the probabilities
of the outcomes on its path. Lemma 1 gives expectation \(\sum_i M_i h_i\).
For \(J\) positive leaf masses \(P_j\), the inequality
\(\ln t\le t-1\) gives
\(\sum_j P_j\ln(1/(J P_j))\le\sum_j(1/J-P_j)=0\).
Thus the expectation is at most \(\log_2 J\le L\), since each split
adds one leaf. This proves Lemma 10.

**Lemma 11 (unrestricted tree).** Take \(S\) sufficiently large that
\(D=L-32\log_2 L>0\), and any \(x\) satisfying (12). Omit \(x_i=0\).
For each remaining item let the minority outcome be the less probable
bit, choosing bit 1 in a tie. Set
\[
 q_i=\min(p_i,1-p_i),\quad \lambda_i=\log_2(1/q_i),\quad
 \beta_i=-\log_2(1-q_i).
\]
Then \(0<\beta_i\le1\le\lambda_i\) and
\(h_i=q_i\lambda_i+(1-q_i)\beta_i\).
Independently enable \(i\) with probability \(e_i=x_iD/L\) by
a hidden bit \(E_i\). There is a virtual procedure examining \(i\)
with probability at least \(c\), charging at most one total capacity,
and terminating on any enabled minority observation with \(\lambda_i>D\).

In fact take success to mean an enabled minority outcome. In Sections
2–4 use, including in (3) and (4),
\[
 p_i^{\rm virt}=e_i q_i,\qquad
 a_i=\min(1,\lambda_i/D),\qquad
 d_i=x_i h_i/L=e_i h_i/D .                                      \tag{13}
\]
The loads sum to at most one and \(a_i e_iq_i\le e_iq_i\lambda_i/D
\le d_i\). The chain and medium blocks charge size only on virtual
success. In tiny blocks charge zero when disabled and the information
of the actual outcome divided by \(D\) when enabled. This is bounded
by \(a_i=\lambda_i/D\) and has mean \(d_i\). Thus the independent
pairs of virtual bits and costs meet every assumption of the
construction, including when nominal load strictly exceeds mean
success cost. All clocks and orders use the laws without looking
at hidden enablements. Lemmas 5, 6 and 9 give the examination assertion,
and capacity, including padding reservations, is respected on every path.
An item with \(\lambda_i>D\) is big and can occur only on the chain.
Its success consumes one and the residual block is empty. Finally,
conditional on \(E_i=1\) the real test probability is at least \(c\)
by Lemma 1, before the following restriction on seeds.

**Lemma 12 (two exceptional events).** Sample all chain times \(T_i\)
from (3) even for items never examined. Define the private variables
\[
 N=\sum_i E_i,\qquad
 M=\sum_i E_i\beta_i
       \left({\bf1}_{1/3<a_i\le1/2}+{\bf1}_{T_i\le1}\right).
\]
Let \(\mathcal B\) be the union of
\[
             N>S-K_S/L,\qquad M>16\log_2 L.                     \tag{14}
\]
For all sufficiently large \(S\), uniformly in the instance and
retained \(i\), \(\Pr(\mathcal B\mid E_i=1)\le2/L^2\).

The two events use only enablements, private times and deterministic
parameters. First, for \(0<q\le1/2\), put \(\ell_q=-\ln(1-q)\).
Then
\[
                      \ell_q\log_2(1/q)\le h(q).                 \tag{15}
\]
Indeed \(\ell_q-q\le q^2/(2(1-q))\) by the logarithm series, and
\(\ln(1/q)\le(1-q)/q\). Multiplying gives
\((\ell_q-q)\ln(1/q)\le q/2\le(1-q)\ell_q\), as required.

A medium item has \(\lambda_i>D/3\), and by (3)
\(\Pr(T_i\le1)\le b_i\le2\lambda_i/D\) in every class.
Independence and (15) give
\[
 \mathbb E M\le\frac5D\sum_i e_i\beta_i\lambda_i
          \le\frac5{D\ln2}\sum_i e_i h_i\le\frac5{\ln2}.
\]
Each summand is in \([0,2]\). Conditioning on one enablement
preserves independence of the summands and increases this mean
bound by at most two. On \([0,2]\) convexity gives
\(2^t\le1+3t/2\). Multiplying the resulting expectations and using
\(1+t\le e^t\) gives
\[
 \mathbb E[2^M\mid E_i=1]\le
                  \exp\bigl((3/2)(5/\ln2+2)\bigr).
\]
Divide by \(L^{16}\) to bound the conditional probability of the
second event by \(L^{-2}\) eventually.

Under the same conditioning, \(N\) is a sum of independent bits,
one constant, of total mean \(\nu\le SD/L+1\le K_S\). For large
\(S\), \(32S\log_2 L\ge2K_S+L\), so \(S-K_S/L-\nu\ge K_S/L\).
For \(0<t\le1\), a bit of mean \(\theta\) has exponential moment
\(1+\theta(e^t-1)\le\exp(\theta(e^t-1))\). Centering and multiplying
therefore gives
\[
 \mathbb E[\exp(t(N-\nu))\mid E_i=1]
   \le \exp\{\nu(e^t-1-t)\}\le \exp(K_S t^2).
\]
Here \(\sum_{j\ge2}t^j/j!\le t^2\) since \(j!\ge2^{j-1}\).
Take \(t=1/(2L)\) and divide by \(\exp(tK_S/L)\). This bounds
the first conditional probability by
\(\exp(-K_S/(4L^2))\le L^{-2}\) eventually, since \(K_S=2^L\).
Adding the bounds proves the lemma with absolute thresholds.

**Lemma 13 (counting splits).** Replace each seed in \(\mathcal B\)
by the empty tree. Every resulting deterministic tree has at most
\(S\) internal nodes for all sufficiently large \(S\).

Fix a remaining seed and contract disabled examinations. The initial
splits form one chain continuing at each majority outcome. It has
length at most \(N\), since every such split uses a distinct enabled
item. The only other splits belong to disjoint subtrees, attached
at minority branches or at the chain's end upon voluntary exit or
deadline. This description includes a block starting at the root.
The block coins are fixed, including those for each possible history.

Consider any leaf of a block subtree with at least one real split,
including its whole prefix from the root. Lemma 11 excludes any
minority with \(\lambda_i>D\) on this path. All other minority
outcomes cost exactly \(\lambda_i/D\) and all tiny majority outcomes
inside blocks cost \(\beta_i/D\). Hence these charged outcomes have
total information at most \(D\). Every remaining majority outcome
occurs on the chain with \(T_i\le1\) or at a medium block item.
Their total information is at most \(M\), which may count some items
twice. Disabled calls specify no actual input. Thus the probability
of the leaf **in the whole tree**, for this seed independent of the
bits, is at least
\[
                  2^{-D-16\log_2 L}=L^{16}/K_S .
\]
All these leaf events are disjoint, even between blocks, so together
they number at most \(K_S/L^{16}\). A binary subtree has one fewer
internal node than leaves, so this also bounds all block splits.
Terminal branches from exceptionally rare minorities need no mass
bound since they add no block splits. Adding the chain gives at most
\(S-K_S/L+K_S/L^{16}\le S\), as claimed.

**Simultaneous lower bound.** Conditional on \(E_i=1\), subtract the
probability in Lemma 12 from the unrestricted test probability. This
uses no independence between abort and testing. Multiplying by \(e_i\)
gives
\[
 \Pr(i\text{ tested})\ge
 x_i(1-32\log_2 L/L)(c-2/L^2)
 \ge x_i(c-16\log_2 L/L).
\]
The last inequality holds eventually since
\(16-32c=16e^{-2}>0\) and \(2/L^2=o(\log_2 L/L)\).
All lower thresholds used here depend only on numerical constants,
so one absolute integer \(S_0\) suffices. If all coordinates vanish,
use the empty tree. The feasible region of (12) is compact and
nonempty. Apply this guarantee to an optimizer and use Lemma 10.
A best deterministic tree does at least as well as the average.
For positive optimum, division and the infimum give
\(c_S\ge c-16\log_2 L/L\).

**Reverse bound.** For every sufficiently large integer \(S\), set
\[
 q=K_S^{-1/2}/L,\qquad n=\lfloor L/h(q)\rfloor,\qquad
 p_i=q,\qquad w_i=1/\sqrt{q(1-q)} .
\]
The gains all equal one. The inequalities
\(q\le-\ln(1-q)\le q/(1-q)\), obtained by integrating \(1/(1-t)\),
give
\[
 h(q)/q=L/2+\log_2 L+O(1),\qquad
 nq=\frac{L}{L/2+\log_2 L+O(1)}+O(q)
    =2+O(\log_2 L/L).
\]
Thus \(1\le n=O(\sqrt{K_S}L)\le S\) eventually. All ones are feasible
by the floor, giving optimum \(n\). By Lemma 10 the explained variance
is expected depth, the sum of probabilities of reaching internal nodes.
The all-majority chain has at most \(n\) internal nodes with masses
\((1-q)^j\) starting at \(j=0\). Every other internal node has mass
at most \(q\) because reaching it requires a minority outcome.
Consequently, even for an optimal tree,
\[
                 c_S\le \frac{1-(1-q)^n}{nq}+\frac{Sq}{n}.
\]
Here \(Sq/n=S q^2/(nq)=O(L^{-2})\) since \(nq\to2\).
The logarithm series bounds
\(|n\ln(1-q)+nq|\le nq^2/(2(1-q))=O(q)\), so
\((1-q)^n=e^{-nq}+O(q)\). The first term is \(k(nq)+O(q)\),
which is \(c+O(\log_2 L/L)\) since the integral for \(k\) gives
\(|k'(t)|\le\int_0^1 v\,dv=1/2\) for \(t\ge0\).
Combining both directions and using \(L=\log_2(S+1)\) gives the
claimed absolute \(O(\log_2\log_2 S/\log_2 S)\) rate.

## 7. Additional exact checks on small trees

These checks are independent of the proof for arbitrary \(n\).
For \(1\le n\le3\) take all multisets of triples in
\[
 \{1/4,1/3,1/2,3/5,1\}\times\{1/4,4/5,1\}\times\{1/2,1\}
\]
with \(\sum_i a_i p_i x_i\le1\). Give equal triples distinct indices.
For each remaining set and capacity the vector of testing probabilities
can be zero by stopping. For each fitting first index \(i\), remove it
and take every pair of continuation vectors at unchanged capacity and
capacity reduced by \(a_i\), respectively. Weight them by \(1-p_i,p_i\)
and set coordinate \(i\) to one. Induction on the remaining count shows
this generates exactly all deterministic vectors, also when \(p_i=1\).

For the resulting finite set of vectors \(T\), rational simplex finds
nonnegative prices \(y_i\) and nonnegative masses \(m_t\) with
\[
 t\cdot y\le1\quad(t\in T),\qquad
 \sum_{t\in T}m_t t\ge x,\qquad \sum_t m_t=x\cdot y=b>0 .
\]
The program checks these inequalities directly against the generated
vectors, including any dominated rows dropped during optimization.
Normalizing masses by \(b\) exhibits coverage \(1/b\) times \(x\).
Any mixture with coverage \(\theta x\) or greater has price at least
\(\theta b\) and at most one. Thus \(1/b\) is exactly the maximum
minimum testing probability divided by its coordinate \(x_i\).
If a forced root leaves an index inaccessible the factor is zero.
The counts for \(n=1,2,3\) are \(30,417,3557\), with respective minima
\(1,5/9,5/9\), all greater than \(c\).

For a separate five-item check take \((1,1/4,1)\) and four triples
\((1/4,1,x_i)\) with \(x_i=1,1,1/2,1/2\). Total load is one.
With a fixed first test only the size-one root gives positive coverage,
since any other root consumes \(1/4\) surely. At that root the factor
is exactly \(3/4\) by testing all four smaller items on failure.
If the root is mixed and the large item goes first with probability
\(t\), its coverage is \(t\) and each smaller item has probability at
most \(1-t/4\). Testing all smaller items whenever possible attains
the two bounds. Maximizing \(\min(t,1-t/4)\) gives \(4/5\).
The program checks all five forced optima and the unrestricted optimum.
