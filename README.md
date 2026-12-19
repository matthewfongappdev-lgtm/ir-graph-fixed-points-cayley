# Abelian Cayley graphs isomorphic to their IR-graphs (towards Mynhardt–Roux Problem 5)

Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** C. M. Mynhardt and A. Roux, [arXiv:1812.03382](https://arxiv.org/abs/1812.03382), Problem 5.

A Cayley graph on a finite abelian group (every circulant graph included) is isomorphic to its IR-graph if and only if it is complete. Partial result: the classification for arbitrary graphs remains open.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P041.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P041.main_theorem` use only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/ir-graph-fixed-points-cayley
cd ir-graph-fixed-points-cayley
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
