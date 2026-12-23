# How much is a replaceable AI worth?

Karan Javaji · 23 December 2026 · Preprint v1.0.0

[Read the paper](access-loss.pdf) · [LaTeX source](access-loss.tex) · [Zenodo archive](https://doi.org/10.5281/zenodo.25551997) · [Citation](CITATION.cff) · [Kernel transcript](lean-check.txt) · [Score replay](replay.txt) · [Public-category check](forecasts.txt)

A model supplier must let every customer keep its routing advice, including customers who decline to subscribe. Can it still charge for a model that loses to a rival on every type of task? In a one-shot model where that advice is the buyer's only information, it can. The advice says when to use the model and leaves the buyer unsure which rival would replace it.

Theorem 1 gives the exact range of the supplier's best fee over all markets with given menu sizes and four benchmark scores. Theorem 2 shows that an independent diagnosis priced at t caps the excess fee at t. A checkable retry costing κ caps it at (m−1)κ. Proposition 1 computes the fee on a known score matrix by a small linear program. Section 6 applies it to public coding scores.

The mechanism is known. It is the case in which an added action is not refining in Whitmeyer's sense, and the linear program is the standard recommendation program. What the paper adds is the interval, the diagnosis cap and the calculation on public scores. On those scores the upper end of the interval is the trivial one in every row. The ranking reversal in Section 6 needs a dispatcher that cannot see the job category, and a second check with categories public does not find it.

This preprint has not been peer reviewed.

## What merits review

1. The step from optimized conditional payoffs to probability masses in the proof of Theorem 1, and the interpolation between the two extremal markets.
2. Whether the interval already appears in the information-design or routing literature under other terms.
3. How the results change when the supplier sets a price per use after the message.

A specific counterexample or a closely matching reference is welcome through Issues.

## Reproduce

Run these commands from the directory containing this README. The exact finite examples use Python's standard library. The two table scripts need NumPy and SciPy. They produced identical transcripts with Python 3.11.11, NumPy 2.4.6 and SciPy 1.17.1, and with Python 3.12.8, NumPy 2.5.5 and SciPy 1.18.1. No credentials or paid inference are needed.

```sh
shasum -a 256 -c SHA256SUMS
python3 witnesses.py
python3 replay.py
python3 forecasts.py
```

The scripts keep the original task IDs only to check alignment and split separation. By default the last two download public score and forecast files under `data/` and verify their SHA-256 checksums. Pass an existing folder as the first argument to use another cache. Two score tables come from `data/agent-as-a-router/data/coderouterbench/` and a forecast table from `experiments_x/X12b_llm_signal/` in [the fixed revision](https://huggingface.co/datasets/Lance1573/route-anything-data/tree/bd361209720f27a2383857e314c554476bc81c5c) of the Route Anything data. The source's documentation and upstream terms apply. Task text, generated solutions and raw third-party files are excluded from this package.

The Lake project pins Lean 4.8.0 and the mathlib v4.8.0 release commit `b5eba595428809e96f3ed113bc7ba776c5f801ac`. With elan and network access on a fresh machine:

```sh
lake update
lake exe cache get
lake env lean Access.lean
```

Compare the output with `lean-check.txt`. The recorded check was rerun on 23 December 2026 with Lean 4.8.0 (commit df668f00e6c0) and gave the same output. No `sorry` or extra axiom is used.

Build the paper with Tectonic 0.17.0. Rebuilding in a separate directory preserves the checksums of the deposited copy.

```sh
mkdir -p rebuilt
SOURCE_DATE_EPOCH=1797984000 tectonic --outdir rebuilt access-loss.tex
```

## What has been checked

Lean defines no signal, market or fee. Each checked statement is an inequality on real numbers or finite sums, and the paper supplies its economic reading.

| Evidence | Scope |
|---|---|
| `pricing` | Given the highest attainable buyer surplus difference, posting it beats every fee on every signal with a weakly smaller difference. At indifference buyers accept. |
| `merge_mass`, `merge_value`, `merge_constraints`, `realize` | Given finite signal masses and conditional payoff inequalities, merging positive messages preserves the credited gain and satisfies the linear program. Conversely the buyer achieves at least the assigned objective given the optimized fallback. |
| `blind_bound`, `menu_bound`, `gross_bound`, `dual_bound` | Both finite sum ceilings and weak dual certificates, for arbitrary finite action and state types, subject to the coded joint mass, score and comparison assumptions. |
| `high_witness`, `zero_ceiling` | Feasibility arithmetic conditional on the choice of s and cap, and the combination of the two ceilings. In Lean use cap = min(rC, H) with (m−1)s ≤ O−B and ms ≤ cap−f. In the paper the H truncation is redundant since O ≤ mB. |
| `advice`, `advice_attained`, `portable` | An upper bound on willingness to pay with a common independent option, equality when the high construction reaches H, and the portable fallback bound. |
| [witnesses.py](witnesses.py) | Builds rational payoff atoms at 3,555 feasible specifications. Checks the four summaries, that one signal attains the upper endpoint, and that a fixed fallback certifies the lower endpoint. Includes zero probabilities, ties and one-action cases. |
| [replay.py](replay.py) and [forecasts.py](forecasts.py) | Integer tests of the computed primal and dual bounds after rounding, fixed-policy comparisons, missing-record sensitivity and the public-category check. Cost and quality are not pooled into a monetary payoff. The forecast subset has sparse cells. |

The general atom allocation, the interpolation over disjoint state spaces, existence of maximizing choices, the use of strong duality, the retry bound and the reading of commercial behavior are written arguments.

## Attribution and licenses

The author used AI to develop the argument, review the literature, prepare the manuscript, and write and test the code. The paper and LaTeX text are © 2026 Karan Javaji under [CC BY 4.0](LICENSE-PAPER). The original code is distributed under the [MIT license](LICENSE). The linked third-party works and data retain their respective terms.

_Last updated: 2026-12-23_
