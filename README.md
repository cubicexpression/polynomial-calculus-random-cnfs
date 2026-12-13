# How hard is it to prove that a random formula has no solution?

[Read the paper (PDF)](research_report.pdf) · [Explore the Lean proofs](lean/)

Imagine a bank of switches and a list of rules about which switches can be on together. With enough random rules, almost certainly no setting works. How hard is it to **prove** that every setting fails?

In a proof system called *polynomial calculus*, you turn the rules into equations and combine them until you get the contradiction $1=0$. A proof can be as long as you like. Its cost is the largest number of factors multiplied together in any one term along the way. Mathematicians call this the **degree**.

**The main result** is that for the random formulas studied here, almost every instance forces every such proof to reach a degree close to half the number of switches. The paper narrows the gap between our guarantee and that halfway mark. It works even if you choose the arithmetic system after seeing the rules.

## A problem about switches

Imagine a row of switches, each either off (0, false) or on (1, true). The letter $x$ means “switch x is on”, and $\neg x$ means “switch x is off”. Each is a **literal**. A **clause** offers alternatives joined by “or”, written $\lor$. A formula in **conjunctive normal form** (CNF) requires every clause to hold. The symbol $\land$ means “and”.

$$
(x\lor y)\land(\neg x\lor y)\land(\neg y)
$$

If $y$ is on, the last clause fails. If $y$ is off, the first two require $x$ to be both on and off. There is no solution. We call this **unsatisfiable**. SAT is the problem of deciding whether there is any setting that works. A proof of impossibility is called a **refutation**.

Let $n$ be the number of variables and let $k$ be the **width**, the number of literals per clause. The model draws $M=n2^k$ clauses independently. For each draw, choose $k$ different variables uniformly, then flip a fair coin for the sign of each. There are no repeats *within* a clause. A later draw can reproduce the entire clause, even with the same signs. We retain the draw positions when counting probabilities. For proving a contradiction we only need one copy of each different signed clause.

For instance, $n=8$ and $k=3$ gives 64 draws. One chosen setting fails a draw with probability $1/8$ because exactly one of the eight sign patterns disagrees on all three switches. Its chance of surviving is $(7/8)^{64}$. There are 256 settings. Adding their chances gives an upper bound on the chance that **any** setting survives. More generally,

$$
\Pr(\text{a solution exists})\le 2^n(1-2^{-k})^{n2^k}\le(2/e)^n.
$$

Here $e$ is about 2.718. The last inequality uses $1-u\le e^{-u}$. The bound goes to zero because $2/e<1$. We don't need different settings to be independent to add their chances. Knowing a solution is unlikely tells us very little about how hard a particular formula will be to refute.

The number of switches $n$ grows, and the number $k$ of switches in each rule grows with it, at most as fast as a constant times $\log n$. For instance, when $k=\log_2 n$, doubling $n$ adds just one switch per rule. The result also covers slower growth. The eight-switch example illustrates the probability calculation. The degree guarantee is about what happens as $n$ tends to infinity.

## A five-line proof

A polynomial is a sum of products such as $2xy+x^2-3$. Its **total degree** is the largest sum of exponents in a surviving term. Here it is 2. In ordinary polynomial calculus $x^3y$ has degree 4 even though it contains only two different variables. Later, simplifying on Boolean inputs lets us count distinct variables in each term.

Both 0 and 1 satisfy $x^2=x$. We include $x^2-x=0$ for every variable. A clause gives another equation. Use $1-x$ for a positive literal and $x$ for a negative one, multiply the factors and set the product equal to zero. Each factor records when a literal is false. For example $x\lor\neg y$ becomes $(1-x)y=0$. The product is one just when the whole clause fails.

Proof lines record the left-hand side of an equation to zero. We may multiply two earlier equations by any two field numbers and add the results, or multiply an earlier line by one variable. We can use a line as often as we want. Here is the switches example.

| Line | Polynomial | Reason |
|---|---|---|
| 1 | $(1-x)(1-y)$ | First clause |
| 2 | $x(1-y)$ | Second clause |
| 3 | $y$ | Third clause |
| 4 | $1-y$ | Add 1 and 2 |
| 5 | $1$ | Add 3 and 4 |

Line 5 says $1=0$, which is impossible. This proof reaches degree 2. Its last line has degree zero. The cost of a proof is the **highest degree anywhere**. We ask for the smallest such cost among *all* proofs. Cancellation can give a lower-degree line ready to multiply again. One cannot simply count the possible final polynomials.

The coefficients live in a **field**, a number system allowing addition, subtraction, multiplication and division by any nonzero element. Examples include rational numbers and arithmetic modulo a prime. In the two-element field $1+1=0$. Subtraction works there too, even though it equals addition. A proof over one field need not work over another. Our result says that a single random draw of the whole formula is likely to be hard for **all fields together**. It allows the proof writer to pick the field after seeing the formula.

## How close to half?

Write $d$ for the lowest peak degree that any proof can achieve. The paper shows that, with probability tending to one,

$$
d > \frac{n}{2} - \sqrt{\ln 2}\,\frac{n}{\sqrt{k}} - (\ln k+C)\frac{n}{k}.
$$

Here $C$ is a fixed positive constant and $\ln$ is the natural logarithm. A smaller amount subtracted from half means a stronger guarantee. The last term shrinks relative to $n/\sqrt{k}$ as $k$ grows. So the number in front of $n/\sqrt{k}$ tells us how the main part of the gap changed.

| Lower bound | Leading coefficient of the gap |
|---|---:|
| [Conneryd’s Theorem 1.1](https://arxiv.org/abs/2610.40397) | 4 |
| Best possible with Conneryd’s expansion test, as proved in this paper | About 1.249 |
| [The multiscale argument](lean/ProofComplexity/RoundThirteen.lean) | About 0.833 |

The middle row explains why tuning the old test cannot give the last row. Finding the exact minimum degree remains open.

## What makes the proof work?

Consider assigning each clause a different variable it mentions. Set that variable to satisfy its literal. This **matching** satisfies all those clauses, regardless of what the other variables do. For example, a valid assignment of responsibilities is

```text
(x or y)        →  x on
(not x or y)    →  y on
(not y or z)    →  z on
```

Hall's marriage theorem says a matching exists precisely when every group of clauses collectively mentions at least as many variables as there are clauses in that group. The proof counts the chance of a violation on small groups. There can be many ways to satisfy each small group, with no way to satisfy the whole formula.

The challenge is to make these small solutions useful when a proof combines equations. The paper shows how to simplify terms consistently by considering two collections of clauses at a time. Under the conditions it proves, every line of a low-degree proof simplifies to zero, while the constant 1 stays 1. So a proof within that degree limit cannot end in a contradiction.

To see why the conditions usually hold, imagine the smallest group of clauses that could make the simplification fail. The proof uses a matching to put those clauses in order. It then asks how often clauses in an early block could switch to variables farther along.

- **Few switches.** A short list of variables describes where the clauses can reach. That cuts down the number of possible groups we need to count.
- **Many switches.** Changing several partners at once leaves a set of variables that later clauses must avoid. That is unlikely for random clauses.

The argument repeats this count on smaller blocks. A clause can appear in several tests, so the proof has to account for those uses together. Counting the same draw twice as independent evidence would overstate the result.

## What Lean checked

[Lean](https://lean-lang.org/) is a program that checks each step of a mathematical proof against a precise statement. The [main library](lean/ProofComplexity.lean) checks the degree bounds for widths proportional to $\log n$, a rule for simplifying sums on a single set of variables, and two counterexamples to a proposed extension of that rule. A [separate check](lean/width/WidthAudit.lean) proves the main bound for the full range of growing widths in the paper.

The expansion threshold and the result about covering sets of variables after preprocessing have proofs in the paper only. The extensions of the single-pool bound and single-support rule to slower-growing widths are also proved on paper. The paper has not had independent human review.

### Run the checks

Install Git and [elan](https://github.com/leanprover/elan). From the repository root, run the following commands. The initial download of Lean and its mathematical libraries takes several gigabytes.

```sh
cd lean
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get $(awk '/^public import Mathlib[.]/ {print $3}' ProofComplexity/*.lean | sort -u)
lake build
lake env lean -DwarningAsError=true Audit.lean
```

To check the full width range, continue from the same `lean` directory. This uses a temporary copy so the original library remains unchanged.

```sh
work=$(mktemp -d)
cp -R ProofComplexity lakefile.toml lake-manifest.json lean-toolchain "$work/"
cp width/ProofComplexity/*.lean "$work/ProofComplexity/"
cp width/WidthAudit.lean "$work/"
mkdir "$work/.lake"
ln -s "$PWD/.lake/packages" "$work/.lake/packages"
(
  cd "$work" || exit 1
  lake build ProofComplexity.RoundTwo ProofComplexity.RoundEight ProofComplexity.RoundThirteen &&
  lake env lean -DwarningAsError=true WidthAudit.lean
)
```
