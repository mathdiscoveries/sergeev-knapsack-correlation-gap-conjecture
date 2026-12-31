# Search log

> This package omits the external script described here.

Searches of December 31, 2026, and the works read for the comparison. "Our" theorems are those of `target.md`.

## Our own earlier finding

"Constant-factor size-limited decision trees for additive Bernoulli models via an entropy-budget linear program" (not published) uses the same split trees, the same explained variance and
the same entropy linear program. It proves for every `S >= 1` that the worst ratio `c_S` is at least
`(1 - e^-2)/(3 - e^-2)`, and that `c_S -> (1 - e^-2)/2`. The present work gives the rate
`|c_S - (1 - e^-2)/2| = O(log log S / log S)` and a simultaneous testing guarantee for every feasible point.

## Restatements

### Restatement A (Combinatorial Optimization: Contention Resolution Schemes & Stochastic Knapsack Probing)
- **Objects & hypotheses:** For $n\ge 1$, item sizes $a\in(0,1]^n$, activation probabilities $p\in(0,1]^n$, and marginal targets $x\in[0,1]^n$ with $\sum_{i=1}^n a_i p_i x_i \le 1$, consider randomized adaptive probing trees (stochastic knapsack policies where testing $i$ requires remaining capacity $\ge a_i$ and consumes $a_i X_i$ with independent $X_i\sim\mathrm{Bernoulli}(p_i)$). Equivalently, for the fractional knapsack polytope $P(a)=\{z\in[0,1]^n: a\cdot z\le 1\}$ and independent random set $R\sim\mathrm{Bernoulli}(z)$, consider offline contention resolution schemes (CRSs) and the correlation gap $\mathrm{CG}(a,v,z)=\mathbb{E}[\max_{B\subseteq R,\, a(B)\le 1} v(B)]/(v\cdot z)$ for $v\in[0,\infty)^n$.
- **Claim in field A:** There exists a randomized adaptive knapsack probing policy testing every item $i$ with probability $\ge c x_i$ simultaneously, where $c=(1-e^{-2})/2$ is universally sharp. By specializing $p_i=z_i, x_i=1$, this yields a $c$-balanced offline CRS for the fractional knapsack polytope $P(a)$ and proves $\mathrm{CG}(a,v,z)\ge (1-e^{-2})/2$ for all $a,v,z$ (Sergeev's Conjecture 4.2), with sharpness at identical sizes and probabilities.
- **Search lead:** `contention resolution scheme knapsack correlation gap "(1-e^-2)/2" OR "0.432"` / `stochastic knapsack adaptive probing balanced contention resolution`.
- **Search executed:** `scholar` (`contention resolution scheme knapsack correlation gap`, returned 10 results; top hits are Chekuri-Vondrák-Zenklusen 2011, Sergeev 2024, and dynamic/random-order CRS papers, none resolving Sergeev's Conjecture 4.2 or proving simultaneous $(1-e^{-2})/2$ adaptive knapsack testing).

### Restatement B (Information Theory & Sequential Testing: Size-Limited Decision Trees and Entropy-Budgeted Variable-Length Coding)
- **Objects & hypotheses:** For $n\ge 1$ independent bits $X_i\sim\mathrm{Bernoulli}(p_i)$ ($p_i\in(0,1)$) and an integer split budget $S\ge 1$ with $L=\log_2(S+1)$, consider rooted binary decision trees with at most $S$ internal nodes (no item tested twice on any path), analogous to prefix-free parsing dictionaries / adaptive sequential testing trees with $S+1$ leaves. The entropy-budget LP polytope is $\mathcal{P}_S(p)=\{x\in[0,1]^n: \sum_i x_i\le S,\ \sum_i h(p_i)x_i\le L\}$.
- **Claim in field B:** For all $S\ge S_0$ and $x\in\mathcal{P}_S(p)$, there exists a distribution over $S$-split trees simultaneously testing each coordinate $i$ with probability $\ge x_i(1-32\log_2 L/L)(c-2/L^2)\ge x_i(c-16\log_2 L/L)$ where $c=(1-e^{-2})/2$. For additive functions $f=\sum_i w_i X_i$, the worst-case explained-variance ratio $c_S$ to the entropy LP optimum satisfies $|c_S - c| = O(\log_2\log_2 S / \log_2 S)$.
- **Search lead:** `decision tree entropy budget linear program explained variance` / `variable-to-fixed prefix tree Bernoulli testing simultaneous probability`.
- **Search executed:** `core` (`decision tree entropy linear program explained variance`, initially HTTP 429 at 06:43:25Z, retried successfully at 06:44:20Z, returned 10 results; none address $S$-split decision-tree simultaneous testing probabilities or the $O(\log\log S/\log S)$ entropy-LP integrality gap rate).

## Searches

| time_utc | engine | query | total | returned |
|---|---|---|---|---|
| 2026-12-31T06:42:53Z | arxiv | all:"correlation gap" AND all:knapsack | 2 | 2 |
| 2026-12-31T06:42:55Z | arxiv | all:"contention resolution" AND all:knapsack | 13 | 10 |
| 2026-12-31T06:43:01Z | hexagon | knapsack correlation gap | 0 | 0 |
| 2026-12-31T06:43:03Z | datacite | Sergeev AND (knapsack OR "correlation gap") |  | 0 |
| 2026-12-31T06:43:18Z | oeis | 43233235838 | 0 | 0 |
| 2026-12-31T06:43:20Z | zbmath | knapsack "correlation gap" | 5 | 5 |
| 2026-12-31T06:43:22Z | scholar | contention resolution scheme knapsack correlation gap |  | 10 |
| 2026-12-31T06:43:50Z | datacite | knapsack AND "correlation gap" | 2 | 2 |
| 2026-12-31T06:44:20Z | core | decision tree entropy linear program explained variance | 16265573 | 10 |
| 2026-12-31T06:44:25Z | arxiv | all:Sergeev AND all:knapsack | 1 | 1 |
| 2026-12-31T06:44:26Z | arxiv | all:"uniform matroid" AND all:"correlation gap" | 1 | 1 |
| 2026-12-31T06:44:33Z | arxiv | all:"class-k" AND all:knapsack AND all:"correlation gap" | 0 | 0 |
| 2026-12-31T06:44:39Z | arxiv | all:"small items" AND all:knapsack AND all:"contention resolution" | 0 | 0 |
| 2026-12-31T06:46:07Z | arxiv | all:matroid AND all:"correlation gap" | 6 | 6 |
| 2026-12-31T06:46:10Z | arxiv | all:"bounded knapsack" AND all:"contention resolution" | 0 | 0 |
| 2026-12-31T06:46:16Z | arxiv | all:"arbitrary item sizes" AND all:knapsack AND all:"correlation gap" | 1 | 1 |
| 2026-12-31T06:46:56Z | arxiv | all:"k copies" AND all:knapsack | 1 | 1 |
| 2026-12-31T06:46:57Z | arxiv | all:"small items" AND all:knapsack | 6 | 6 |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | https://arxiv.org/pdf/2404.00041 | On contention resolution for the hypergraph matching, knapsack, and k-column sparse packing problems (arXiv:2404.00041) | relative | p. 24, Conjecture 4.2: For any instance I=(a,v) (with items of arbitrary size) and any point x in P(a), we have CG(a,v,x) >= (1-e^{-2})/2. Theorem 4.1 (p. 20) proves this for class-k instances; Lemma 4.4 (p. 25) gives (1-e^{-2})/2 for big items a_i>1/2; Lemma 4.5 (p. 25-27) gives 4/9 for small items a_i<=1/2; Lemma 4.8 (p. 29) gives only a monotone 0.279-balanced CRS for general fractional knapsack. |
| C2 | arxiv | https://arxiv.org/pdf/2107.02058 | Tight Guarantees for Multi-unit Prophet Inequalities and Online Stochastic Knapsack (arXiv:2107.02058) | relative | p. 24, Theorem 3 & Theorem 4: tight online stochastic knapsack LP-relative guarantee 1/(3+e^{-2}) approx 0.319. p. 31, Proposition 3: In the single-knapsack unit-density case, no online algorithm can achieve a better guarantee than (1-e^{-2})/2 approx 0.432 relative to the LP upper bound UP(H), while their unit-density policy achieves 0.3557. |
| C3 | arxiv | https://arxiv.org/pdf/2502.09521 | Forward-backward Contention Resolution Schemes for Fair Rationing (arXiv:2502.09521) | relative | p. 6, Theorem 1.4: There exists a knapsack FB-CRS which is 1/3-selectable. Theorem 1.2 (p. 5) gives a tight 1/(1+e^{-1/2})-selectable single-unit FB-CRS. |
| C4 | arxiv | https://arxiv.org/pdf/1302.5913 | A Stochastic Probing Problem with Applications (arXiv:1302.5913) | relative | p. 2, Theorem 1.1: The greedy algorithm for unweighted stochastic probing achieves a tight 1/(k_in+k_out)-approximation ratio when I_in is a k_in-system and I_out is a k_out-system; weighted probing achieves Omega(1/(k_in+k_out)^2) (p. 3). |
| C5 | arxiv | https://arxiv.org/pdf/1806.09251 | Optimal Online Contention Resolution Schemes via Ex-Ante Prophet Inequalities (arXiv:1806.09251) | relative | p. 1-2: We design the first optimal 1/2-OCRS for matroids by reducing the problem to designing a matroid prophet inequality compared to an ex-ante relaxation, and optimal (1-1/e)-random order CRSs for matroids. |
| C6 | arxiv | https://arxiv.org/pdf/2609.17932 | A Better-Than-3 Approximation Algorithm for Demand Matching via Knapsack Intersection LP and Contention Resolution (arXiv:2609.17932) | relative | p. 1 & p. 3: We prove the existence of a (q, 1/(1+q))-balanced contention resolution scheme for the integral knapsack polytope K(v)=conv{chi_S : d(S)<=b(v)} for every q in [0,1], rather than the fractional knapsack polytope P(a). |
| C7 | arxiv | https://arxiv.org/pdf/2407.12699 | Mechanism Design via the Interim Relaxation (arXiv:2407.12699) | relative | p. 3, Theorem 3 & Theorem 4: we give 1/10-selectable tOCRS for Knapsack constraints and a 1/9-selectable tOCRS for Multi-Choice Knapsack constraints. |
| C8 | arxiv | https://arxiv.org/pdf/1105.4593 | Submodular Function Maximization via the Multilinear Relaxation and Contention Resolution Schemes (arXiv:1105.4593) | relative | p. 23, Theorem 4.8: For any matroid M=(N,I) on n elements there exists a (b, (1-(1-b/n)^n)/b)-balanced CR scheme for P(M) (giving 1-1/e at b=1). p. 27-28, Lemma 4.15 & Corollary 4.16: for knapsack constraints, only a (1-eps, 1-eps)-balanced CRS on residual small items after enumerating large items. |
| C9 | arxiv | https://arxiv.org/pdf/1804.02584 | Random Order Contention Resolution Schemes (arXiv:1804.02584) | relative | p. 23, Theorem 10.1: There exists a random-order CR scheme for a bounded knapsack (item sizes s_e in [0, 1/2]) with c = 1/3; Theorem 1.1 (p. 3) gives c=1/(k+1) for intersection of k matroids. |
| C10 | arxiv | https://arxiv.org/pdf/2610.27661 | Multi-Capacity Online Assortment Optimization with Consecutive Stays under Markov Chain Choice (arXiv:2610.27661) | irrelevant | p. 1 & p. 28, Theorem 1: Online assortment optimization with consecutive stays under Markov chain choice recovers at least 1/2 under MNL and (1-1/e)/2 under general Markov choice relative to the sales-based LP benchmark; cites Sergeev (2024) only as background. |
| C11 | web | https://api.openaire.eu/search/publications?doi=10.1109%2Ffocs.2004.15&format=json | Dean, Goemans and Vondrák, Approximating the Stochastic Knapsack Problem: The Benefit of Adaptivity, FOCS 2004 | relative | OpenAIRE abstract (https://api.openaire.eu/search/publications?doi=10.1109%2Ffocs.2004.15&format=json): We bound the adaptivity gap of the stochastic knapsack problem by demonstrating a polynomial-time algorithm that computes a nonadaptive policy whose expected value approximates that of an optimal adaptive policy to within a factor of four. We also devise a polynomial-time adaptive policy that approximates the optimal adaptive policy to within a factor of 3 + ε for any constant ε > 0. |
| C12 | web | https://api.openaire.eu/search/publications?doi=10.1287%2Fmoor.1080.0330&format=json | Approximating the Stochastic Knapsack Problem: The Benefit of Adaptivity (doi:10.1287/moor.1080.0330) | relative | OpenAIRE abstract (https://api.openaire.eu/search/publications?doi=10.1287%2Fmoor.1080.0330&format=json): We bound the adaptivity gap of the stochastic knapsack problem by demonstrating a polynomial-time algorithm that computes a nonadaptive policy whose expected value approximates that of an optimal adaptive policy to within a factor of four. We also devise a polynomial-time adaptive policy that approximates the optimal adaptive policy to within a factor of 3 + ε for any constant ε > 0. |
| C13 | arxiv | https://arxiv.org/pdf/2602.24042 | Stochastic Knapsack: Semi-Adaptivity Gaps and Improved Approximation (arXiv:2602.24042) | relative | p. 15, Theorem 1: Algorithm 1 has an adaptivity gap of at most 2*phi^3 approx 8.47 for Risky Stochastic Knapsack; Theorem 2 (p. 17) bounds the 1-n semi-adaptivity gap by 8.26; Theorem 8 (p. 14) gives a lower bound of 2 on the adaptivity gap. |
| C14 | arxiv | https://arxiv.org/pdf/1504.02146 | Discrete Stochastic Submodular Maximization: Adaptive vs. Non-Adaptive vs. Offline (arXiv:1504.02146) | relative | p. 1 & p. 7, Theorem 2: proves an adaptivity gap of 1/tau for stochastic monotone submodular maximization over product distributions and a (1-1/e^tau) approximation relative to optimal offline under a cardinality constraint. |
| C15 | arxiv | https://arxiv.org/pdf/1303.0726 | Approximation Algorithms for Stochastic Boolean Function Evaluation and Stochastic Submodular Set Cover (arXiv:1303.0726) | relative | p. 12, Theorem 5: There is a polynomial-time 3-approximation algorithm solving the stochastic Boolean function evaluation (SBFE) problem for linear threshold functions by minimizing expected testing cost. |
| C16 | web | https://api.openaire.eu/search/publications?doi=10.1109%2Fisit.2006.261984&format=json | Precise Asymptotic Analysis of the Tunstall Code | irrelevant | OpenAIRE abstract (https://api.openaire.eu/search/publications?doi=10.1109%2Fisit.2006.261984&format=json): This analysis also provides a new argument for obtaining asymptotic results about the mean dictionary phrase length and average redundancy rates. |
| C17 | arxiv | https://arxiv.org/pdf/0809.0949 | Efficient Implementation of the Generalized Tunstall Code Generation Algorithm (arXiv:0809.0949) | irrelevant | p. 1, Abstract: A method is presented for constructing a Tunstall code that is linear time in the number of output items, taking O((1+(log s)/D)n) time and O(n) space for non-Bernoulli and Markov sources. |
| C18 | web | https://documents.epfl.ch/groups/i/ip/ipg/www/2013-2014/Information_Theory_and_Coding/tunstall.pdf | Notes on Tunstall Coding | irrelevant | p. 4: In general, we would like to construct the dictionary for a given M so as to maximize E[L]. (Also p. 5 shows the Tunstall code rate b/E[L] approaches H(U) as the dictionary size M grows.) |
| C19 | arxiv | https://arxiv.org/abs/2305.08622 | Size-stochastic Knapsack Online Contention Resolution Schemes (arXiv:2305.08622) | relative | Abstract (https://arxiv.org/abs/2305.08622): Under the hard constraint setting, we present an algorithm with an acceptance probability of $1/3$ and prove that no algorithm can achieve an acceptance probability greater than $3/7$. Under the soft constraint setting, we propose an algorithm with an acceptance probability of $1/2$ and demonstrate that this is best possible. |
| C20 | arxiv | https://arxiv.org/abs/2609.21993 | Dynamic Contention Resolution Schemes (arXiv:2609.21993) | relative | Abstract (https://arxiv.org/abs/2609.21993): We show the existence of $\Omega(1)$-balanced and $O(\log \mathrm{rank})$-recourse DCRSs for matroid constraints, and $\Omega(1)$-balanced/$O(1)$-recourse DCRSs for matching and knapsack constraints. |

## Unavailable

- core: the external script exit 4 at 2026-12-31T06:43:25Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-31T06:44:25+0000)"

## Not searched

- OpenAlex API: in cooldown until 2026-12-31T19:59:00Z.
- Paywalled publisher full texts (IEEE FOCS 2004 `doi:10.1109/focs.2004.15`, INFORMS Math. Oper. Res. 2008 `doi:10.1287/moor.1080.0330`, IEEE ISIT 2006 `doi:10.1109/isit.2006.261984`), which were verified via their original abstracts in OpenAIRE.
- Paywalled print monographs, non-digitized conference proceedings, and unindexed private seminar notes not indexed by arXiv, Hexagon, DataCite, OEIS, zbMATH, Google Scholar, or CORE.
