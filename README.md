# A proof of the Fejér–Pólya conjecture

**Erdős Problem 517** · Liam Price and Jordan Rippon

Every transcendental entire function whose positive Taylor support has zero
natural density takes every complex value infinitely often. Equivalently, if
the positive exponents with nonzero coefficients are enumerated by
$n_1<n_2<\cdots$ and $n_k/k\to\infty$, then $f(z)=w$ has infinitely
many solutions for every $w\in\mathbb C$.

[Erdős Problem 517](https://www.erdosproblems.com/517)

## Manuscript and formal proof

- [Read the paper (PDF)](proof.pdf)
- [LaTeX source](proof.tex)
- [Lean formalisation](Solution.lean)

The paper derives a contradiction from a finite fibre by factoring
$f-w=P\exp(g)$ and iteratively reducing the exponent while retaining a
fixed nonzero Taylor coefficient. The AI disclosure appears before the
references.

## Build notes

Run `tectonic proof.tex` to build the PDF.

The Lean formalisation targets `Erdos517.erdos_517` and was checked with Lean
`v4.35.0-rc2`. The proof body relies on the challenge's imports, namespace
and footer.

Lean file SHA-256

```
c164680de36f0250bfec1adcfe36beb256d0f04df8b4a79184b06cd7b53a6a49
```
