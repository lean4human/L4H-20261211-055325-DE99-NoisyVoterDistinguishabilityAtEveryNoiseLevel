# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does noisy voter distinguishability at one noise level imply distinguishability at every level?

## Original statement

    Fix two rooted graphs $(G_1,u_1)$ and $(G_2,u_2)$ as in the assumptions. For a common noise parameter $\varepsilon\in(0,1)$, write $\mathbb P_{j,\varepsilon}$ for the law of the noisy voter model on $G_j$ and $X_i^{(j,\varepsilon)}$ for the opinion observed at $u_j$ at time $i$.
    
    The pair is distinguishable at $\varepsilon$ if there are tests $\phi_t:\{0,1\}^{t+1}\to\{0,1\}$ depending on the full observation histories through time $t$, with output $1$ selecting the first graph, such that
    $$
    \begin{aligned}
    \mathbb P_{1,\varepsilon}\bigl(\phi_t(X_0^{(1,\varepsilon)},\ldots,X_t^{(1,\varepsilon)})=1\bigr)&\longrightarrow 1,\\
    \mathbb P_{2,\varepsilon}\bigl(\phi_t(X_0^{(2,\varepsilon)},\ldots,X_t^{(2,\varepsilon)})=1\bigr)&\longrightarrow 0
    \end{aligned}
    \qquad\text{as }t\to\infty.
    $$
    
    If this pair is distinguishable at some $\varepsilon_0\in(0,1)$, must the same pair be distinguishable at every $\varepsilon\in(0,1)$? The sequence of tests may depend on the pair and on $\varepsilon$.

## Source or original work

    Itai Benjamini, Hagai Helman Tov and Maksim Zhukovskii. Global information from local observations of the noisy voter model on a graph. Annals of Probability, volume 51, issue 5, pages 1963 to 1992, 2023. Section Seven, subsection One, the question about changing the noise level on page thirty-three of the second arXiv version. The model and the definition of distinguishability are in Section One on page two.

## Definitions and assumptions

    The graphs are connected, locally finite simple graphs, finite or infinite, with at least one neighbor at every vertex. The root in each graph is fixed.
    
    At time $0$, all vertices have independent $\operatorname{Bernoulli}(1/2)$ opinions. At each subsequent integer time, every vertex uses an independent $\operatorname{Bernoulli}(\varepsilon)$ refresh indicator. On refresh it takes a new fair bit. Otherwise it chooses a uniformly random neighbor and copies that neighbor's opinion at the preceding time. The initial opinions, refresh indicators, fresh bits and neighbor choices are mutually independent inputs across vertices and times. Updates are simultaneous.
