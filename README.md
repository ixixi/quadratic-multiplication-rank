# Optimal Multiplication Formulas in Field Extensions and Rank Doubling over Finite Fields

Multiplying two elements of $\mathbb F_4$ takes three terms over $\mathbb F_2$. Multiplying three takes six. Why does just one more input double the length, even when each summand can use different linear forms on every input?

[Main paper (PDF, 29 pages)](paper/main.pdf) · [Supplement (PDF, 12 pages)](paper/supplement.pdf) · [Main TeX](paper/main.tex) · [Supplement TeX](paper/supplement.tex) · [Lean proofs by result](FORMALIZATION.md)

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in the paper and its supplement has a Lean proof under its stated hypotheses. None requires an unproved external theorem. The [transitive axiom dependencies](checks/Verify.lean) are limited to the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

For a field extension $K/F$ of finite degree $d$, let $M_n$ be the smallest number of terms in a single formula

$$
x_1\cdots x_n=\sum_{j=1}^{M_n}v_j\prod_{i=1}^n\ell_{ij}(x_i)
$$

valid for every input tuple, with $v_j\in K$ and $F$-linear forms $\ell_{ij}:K\to F$. This is ordinary tensor rank over $F$.

For $K=\mathbb F_{q^2}$ and $F=\mathbb F_q$, interpolation at $q+1$ points on the projective line handles $q$ inputs. The paper proves that expanding the next input in a basis is already optimal.

$$
M_q=q+1,\qquad M_{q+1}=2(q+1).
$$

## Which formulas attain the linear bound?

In every finite degree the lower bound is $s=1+n(d-1)$. For $n\ge2$, equality holds precisely when $K/F$ is simple and $F$ has at least $n(d-1)$ elements. For $n=0,1$ the bound is always attained.

For $d,n\ge2$, **every formula of length $s$ comes from interpolation**. Its output vectors reveal the evaluation points. Keep the inputs labelled and allow permutations of terms and rescalings within each term by nonzero elements of $F$ with product one, including the output factor. The following data classify the formulas up to these operations.

- a two-dimensional $F$-subspace $W$ of $K$ such that $K=F(f/e)$ for a basis $e,f$ of $W$,
- an unordered set of $s$ points of $\mathbb P(W)$, the directions of the reciprocals $v_j^{-1}$,
- $n-1$ arbitrary shifts in $G=K^\times/F^\times$.

Every such choice works. On input $i$, the common kernel direction for any $d-1$ rows is the product of their points times a shift $g_i$ in $G$. All the shifts and points together have product one. Interpolation on the line reconstructs the formula.

For $|F|=q$ let $D_d(q)=\sum_{r\mid d}\mu(d/r)q^r$. The number of classes is

$$
\frac{(q^d-1)D_d(q)}{(q^2-1)(q^2-q)}
\binom{q+1}{s}
\left(\frac{q^d-1}{q-1}\right)^{n-1}.
$$

For three inputs in $\mathbb F_{7^3}/\mathbb F_7$, the rank is seven and there are **1,481,544 classes**. For $s>q+1$ the count vanishes because no formula of length $s$ exists.

## A recurrence in any finite degree

Pairing the output with an extra variable gives the scalar form $\lambda(x_1\cdots x_t)$, where $t=n+1$ and $\lambda$ is any nonzero $F$-linear functional on $K$. Its rank $R_t$ satisfies $M_n=R_{n+1}$.

Over a field of order $q$, substituting any nonzero element for one variable must leave at least $R_n$ terms in a decomposition of the scalar form on $n+1$ variables. These evaluations form a linear code, with the number of surviving terms measured by the weight of a codeword. Applying the Griesmer bound gives Theorem 4.4 for $n\ge1$.

$$
M_n\ge\sum_{i=0}^{d-1}\left\lceil\frac{M_{n-1}}{q^i}\right\rceil .
$$

In degree two, interpolation for $q$ inputs uses all $q+1$ points of a projective line. The next step requires a stronger argument.

## The doubling step

Let $K/F$ be a quadratic extension of a field with $q$ elements. When the input count rises from $q$ to $q+1$, the rank doubles. What must every shortest formula for $q+1$ inputs have in common?

| Multiplication inputs $n$ | Minimum length |
|---|---|
| $0\le n\le q$ | $n+1$ |
| $n=q+1$ | $2(q+1)$ |
| $n>q+1$ | Strictly greater than $2n$ |

The recurrence alone gives only $R_{q+2}\ge q+3$ at the jump. The proof of the stronger lower bound uses a shortest decomposition to construct one vector for each variable. For $t\ge q+2$ we split the variables into two sets so that, on each side, the coordinatewise products over subsets span a space of dimension at least twice the number of variables. A bound on the sum of these dimensions forces $R_t\ge2t-2$ for $t\ge q+2$.

For the connection between rank doubling and gaps in the ordinary ranks of tensors, see the companion preprint [*Rank Gaps for Tensors over Finite Fields with All Flattening Ranks at Most Two*](https://doi.org/10.5281/zenodo.25648219) ([Hexagon 2612.08196v2](https://hexagonmath.org/2612.08196v2), Theorems 1.1 and 1.2).

## What equality forces

At $t=q+2$, take **any** decomposition of length $N=2(q+1)$ of the scalar form. For each variable $i$ and summand $j$, choose any nonzero vector $u$ in the kernel of the corresponding factor and put $z_i(j)=-u/u^q$. The label is independent of this choice. In fact $[u]\mapsto -u/u^q$ identifies the kernel directions with the $q+1$ elements of norm one. This is a bijection of sets. The sign comes from solving $u+z u^q=0$. For a set $I$ of variables, let $V_I$ be the span over $K$ of the coordinatewise products of the $z_i$ indexed by all subsets of $I$. Write $h(I)=\dim_K V_I$.

- **Complementary spaces.** Some partition into nonempty sets $I,J$ satisfies $h(I)\ge 2|I|$ and $h(J)\ge 2|J|$. Every such partition attains equality on both sides. For the same nonzero row weights $w_j$ across all these partitions, the orthogonal complement of $V_J$ under $\sum_j w_j x_j y_j$ equals the intersection of two spans on $I$, one omitting the empty product and one omitting the full product. The reverse identity holds as well.
- **Partial selections.** If a nonempty $I$ leaves a representative of each proportionality class of vectors outside $I$, then $h(I)\le 2|I|$. Section 13 gives the more general condition on the complement and shows when all dimension increments must equal two.
- **Three variables.** For $q\ge3$ there is a set of three variables whose eight products span at most six dimensions over $K$.

These are necessary conditions at the jump. We also classify a family at this longer length. If some axis uses exactly two kernel directions, that axis is unique. Each of the two groups of $q+1$ terms gives an independent threshold formula after substitution. The total number of such classes, keeping the axes labelled and including the paired output among the possible axes, is

$$
(q+2)\binom{q+1}{2}(q+1)^{2q-2}.
$$

At $q=2$ this gives **108 classes with a two-direction axis**. The paper exhibits an optimal six-term formula with three directions on all four axes. The full classification at doubling remains open here.

## Growth after doubling

For every $j\ge0$ we obtain

$$
R_{q+2+j}\ge2(q+1)+3j,\qquad q^j R_{q+2+j}\ge(q+1)^j\cdot 2(q+1).
$$

Multiplying in blocks gives $R_{kq+r+1}\le(q+1)^k(r+1)$ for $k\ge0$ and $0\le r\le q$.

## Supplement A. Quadratic scalar decompositions

- **Threshold.** We have $R_t\ge t$ for $t\ge1$. Over a field of order $q$, equality holds exactly for $t\le q+1$. Over an infinite field, equality holds at every arity.
- **Classification.** Over any base field, every decomposition of length $t\ge2$ attaining the bound gives a set of $t$ kernel directions in $G=K^\times/F^\times$. Each variable uses a translate of that set. Fixing the first variable as reference leaves $t-2$ free shifts in $G$. An explicit interpolation formula recovers a decomposition from these data.
- **Count.** Keeping $\lambda$ fixed and the variables labelled, allow only permutations of summands and rescalings of all $t$ factors by elements of $F^\times$ with product one within each summand. For $t\ge2$ over a field of order $q$, the number of classes of decompositions of length $t$ for the scalar form is $\binom{q+1}{t}(q+1)^{t-2}$. For $t=1$ there is one class.

## Supplement B. An elementary proof for small fields

Simultaneous substitutions give $R_t\ge t+2$ for $t\ge q+2$. For $q\ge3$, we use this bound, the classification at equality and a lemma on five matchings to prove $R_t\ge t+3$ in the same range. These elementary bounds prove doubling for $q=2,3$ without using partial product spaces. For $q=4$ we use the general doubling theorem.

| Base field order | Examples |
|---|---|
| $2$ | $R_4=6$ and $R_5=9$ |
| $3$ | $R_5=8$ |
| $4$ | $R_5=5$, $R_6=10$ and $R_7\ge13$ |

## Supplement C. A second route to the finite-field threshold

Let $K/F$ have finite degree $d$, let $F$ have order $q$, and fix $\lambda\ne0$. For **at least two inputs** ($n\ge2$),

$$
R_{n+1}=1+n(d-1)\quad\Longleftrightarrow\quad n(d-1)\le q.
$$

Interpolation gives the construction. For necessity in degree at least three we use four axes when $n\ge3$. For two inputs and $d\ge2$, the reciprocals of the output vectors in a formula of length $2d-1$ have distinct directions in a common two-dimensional space. This last statement works over any base field.

## Version and licenses

The Lean 4 formalization accompanies the preprint by [YURI ODAGIRI](https://orcid.org/0009-0001-2250-1784), dated 26 December 2026. The [module guide](#proof-map) organizes the proofs by topic. The supplement gives three alternative proofs and its LaTeX source compiles independently.

The main paper and the supplement share one Zenodo record for version 1.0.0, [DOI 10.5281/zenodo.25648231](https://doi.org/10.5281/zenodo.25648231). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies only to the main paper, the supplement and their TeX sources.

The Lean code and the registration files are licensed under [Apache 2.0](LICENSE).

[Hexagon 2612.08207v2](https://hexagonmath.org/abs/2612.08207v2) · [Formalization metadata](formalization.yaml)

## Reproduce the proofs

The project pins Lean 4.35.0 in `lean-toolchain` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` in the Lake configuration. From the project root with Lean installed through elan, run

```sh
lake exe cache get
lake build Mathlib.FieldTheory.Finite.Extension
lake build
lake env lean checks/Examples.lean
lake env lean checks/ClassificationExamples.lean
lake env lean checks/FormulaExamples.lean
lake env lean checks/HigherDegreeExamples.lean
lake env lean checks/DoublingExamples.lean
lake env lean checks/EqualityExamples.lean
lake env lean checks/Verify.lean
```

The examples check zero and nonzero functionals, the empty product, degree one, and exact ranks for the quadratic extensions of the fields of orders two, three and four. They also check the counts $3,16,16$ at $(q,t)=(2,3),(3,3),(3,4)$. The equality examples check the labels for independently chosen representatives, then obtain a split for a shortest formula at $q=2$ and a triple of dimension at most six at $q=3$. Further examples check both the scalar and vector-valued quotients for the cubic extension of the field of order seven, an empty quotient past its threshold, the binary six-term formula and the simple-extension criterion over infinite fields. The checks for interpolation include unequal degree bounds at infinity and the sign of the finite evaluation point. Further checks recover the scalings with the rows fixed, test the signed norm-one coordinates in characteristics two and three and derive the steps used in Theorem 13.7 and Corollary 14.4 directly from the main paper's results. The verification file prints the types and transitive axiom dependencies of the public declarations.

## Proof map

Import `QuadraticMultiplication`. All declarations below belong to the namespace of the same name. The scalar rank takes a positive arity. For a nonzero functional `l`, `rank l (n+1)` refers to multiplication of **n** inputs.

| Source | Declarations and role |
|---|---|
| [Pairing](QuadraticMultiplication/Pairing.lean) | `pairEquiv`, `existsUnique_multiplier` identify the extension with its dual. |
| [Rank](QuadraticMultiplication/Rank.lean) | `Decomposes`, `decomposes_pow`, `rank_le_iff`, `decomposes_iff` and `rank_eq` handle finite decompositions, their minimum and changes of functional. |
| [Output](QuadraticMultiplication/Output.lean) | `multDecomposes_iff` and `rank_le_iff_multDecomposes` translate between vector outputs and scalar forms. |
| [Contraction](QuadraticMultiplication/Contraction.lean) | `contract_first`, `rank_le_support`, `rank_growth` and `rank_lower` give the lower bounds for arbitrary finite degree. The one-step upper estimate is `rank_succ_le` in Rank. |
| [PrimitiveLines](QuadraticMultiplication/PrimitiveLines.lean), [LineSpan](QuadraticMultiplication/LineSpan.lean) | `GeneratingLine` and `linePoints` specify a plane in the extension and its projective points. |
| [Formula](QuadraticMultiplication/Formula.lean), [FormulaData](QuadraticMultiplication/FormulaData.lean) | `Formula` stores an actual multiplication identity. `Formula.reserve` and `Formula.extract` recover the shifts, and `Formula.Matches.normalized` determines their product. |
| [FormulaPlane](QuadraticMultiplication/FormulaPlane.lean) | `Formula.Matches.collinear` and `Formula.Matches.generates` recover the line and a primitive element. |
| [LineInterpolation](QuadraticMultiplication/LineInterpolation.lean), [Reconstruct](QuadraticMultiplication/Reconstruct.lean) | `Formula.chart_prod_sum` allows a different degree bound for each factor. `Formula.interpolate` handles finite points and infinity. `Formula.reconstruct` realizes prescribed data. |
| [FormulaUniqueness](QuadraticMultiplication/FormulaUniqueness.lean), [FormulaClasses](QuadraticMultiplication/FormulaClasses.lean) | `Formula.classes` defines equivalence. `Formula.Matches.rescale` recovers the scalings for a prescribed row permutation. `Formula.classification` gives an equivalence from the quotient to the parameter space, with one input more than the number of free shifts. |
| [LineCountDegree](QuadraticMultiplication/LineCountDegree.lean), [LineCount](QuadraticMultiplication/LineCount.lean) | `full_degree_moebius` inverts the subfield counts over the integers. `card_generatingLine` counts the generating planes by their ordered bases. |
| [FormulaDual](QuadraticMultiplication/FormulaDual.lean) | `Formula.dualClasses` transfers the quotient to scalar decompositions for every input count and length. |
| [FormulaCount](QuadraticMultiplication/FormulaCount.lean) | `rank_simple_iff` gives the criterion over arbitrary fields. `Formula.count`, `Formula.count_quadratic` and `Formula.count_cubic_seven` count actual formula classes. |
| [BinaryFormula](QuadraticMultiplication/BinaryFormula.lean) | `binary_rows` and `binary_three_values` give a six-term optimal formula using three directions on every axis. |
| [TwoDirections](QuadraticMultiplication/TwoDirections.lean) | `TwoDirections.classification` and `TwoDirections.count` parametrize and count the classes with a two-direction axis at doubling. |
| [Directions](QuadraticMultiplication/Directions.lean) | `rank_direction_bound` counts nonzero evaluations in degree two. |
| [Interpolation](QuadraticMultiplication/Interpolation.lean) | `projective_interpolation` reconstructs a product of linear factors over any field. |
| [Threshold](QuadraticMultiplication/Threshold.lean) | `rank_of_embedding`, `rank_eq_arity_iff`, `rank_next_bounds` and `multiplication_threshold` give the construction, converse and bounds at the next arity. |
| [Kernel](QuadraticMultiplication/Kernel.lean), [Patterns](QuadraticMultiplication/Patterns.lean) and [Rigidity](QuadraticMultiplication/Rigidity.lean) | `kernel_pattern` and `Pattern.split` force the entries of a kernel array to be translates. `same_kernels_iff` determines the remaining freedom in the factors. |
| [KernelInterpolation](QuadraticMultiplication/KernelInterpolation.lean) and [Classification](QuadraticMultiplication/Classification.lean) | `kernel_interpolation`, `realize_directions` and `classify` build a decomposition from each admissible array. |
| [Counts](QuadraticMultiplication/Counts.lean) and [Enumeration](QuadraticMultiplication/Enumeration.lean) | `decompositionSetoid` defines the quotient. `decompositionEquiv` gives its parameters and `card_decompositions` counts the classes. |
| [Frobenius](QuadraticMultiplication/Frobenius.lean), [EndpointsCoefficients](QuadraticMultiplication/EndpointsCoefficients.lean) | `frobenius_coordinates` and `extract_moments` separate the two coefficients on each axis. |
| [NormOne](QuadraticMultiplication/NormOne.lean) | `norm_one_iff` translates the norm condition and `kernel_label_equiv` identifies the projective line with the norm-one subgroup as a set. |
| [PartialProducts](QuadraticMultiplication/PartialProducts.lean), [Endpoints](QuadraticMultiplication/Endpoints.lean), [EndpointsSpan](QuadraticMultiplication/EndpointsSpan.lean), [EndpointsDim](QuadraticMultiplication/EndpointsDim.lean) | `endpoints_kernelLabels` constructs `EndpointData` for the kernel labels of each shortest formula. The orthogonality of complementary spaces yields `EndpointData.cap`. |
| [RigidityGrowthScalar](QuadraticMultiplication/RigidityGrowthScalar.lean), [RigidityGrowth](QuadraticMultiplication/RigidityGrowth.lean) | `EndpointData.diagonal_scalar` and `EndpointData.growth_step` control axes that give just one new dimension. |
| [DoublingPairs](QuadraticMultiplication/DoublingPairs.lean), [DoublingBlocks](QuadraticMultiplication/DoublingBlocks.lean), [DoublingSelection](QuadraticMultiplication/DoublingSelection.lean) | `Doubling.paired_dimension`, `Doubling.companion` and `Doubling.split_axes` ensure large dimensions on both sides of a split. |
| [Doubling](QuadraticMultiplication/Doubling.lean) | `rank_after_threshold`, `rank_doubling` and `multiplication_doubling` prove the lower bound and the exact doubling step. `rank_linear_after_doubling` and `rank_exponential_after_doubling` give subsequent bounds. |
| [Equality](QuadraticMultiplication/Equality.lean) | `doubling_structure` gives the two dimension and orthogonality identities. `shortest_partial_bound` bounds a partial selection, `Doubling.exact_step` forces exact increments, and `exists_small_partial` yields `doubling_dependent_triple`. |
| [GapCover](QuadraticMultiplication/GapCover.lean) and [Gap](QuadraticMultiplication/Gap.lean) | `cover_bound` limits how many rows can vanish under simultaneous substitutions. `rank_gap_two` gives the first improvement, with equality in `rank_four_of_two`. |
| [GapTriple](QuadraticMultiplication/GapTriple.lean), [Rainbow](QuadraticMultiplication/Rainbow.lean) and [GapThree](QuadraticMultiplication/GapThree.lean) | `Gap.no_triple` and `Gap.rainbow` imply the stronger bound `rank_gap_three` and `rank_five_of_three`. |
| [Growth](QuadraticMultiplication/Growth.lean) and [Binary](QuadraticMultiplication/Binary.lean) | `rank_of_infinite`, `rank_exponential_lower`, `rank_submultiplicative` and `rank_blocks_upper` describe growth. `rank_five_of_two` combines both estimates. |
| [Arcs](QuadraticMultiplication/Arcs.lean) and [Griesmer](QuadraticMultiplication/Griesmer.lean) | `independent_of_minimal_step` and `rank_griesmer` give independence at equality and the finite-field recurrence in arbitrary finite degree. |
| [GeneralNodes](QuadraticMultiplication/GeneralNodes.lean) | `multDecomposes_of_powerBasis` interpolates using a power basis. `rank_threshold_interval` and `rank_threshold_of_dvd` compare the resulting bound with the Griesmer recurrence. |
| [Shortening](QuadraticMultiplication/Shortening.lean), [CrossRatio](QuadraticMultiplication/CrossRatio.lean) and [CrossRatioThreshold](QuadraticMultiplication/CrossRatioThreshold.lean) | `shortened_relation` and `length_le_card_add_one` yield `rank_general_threshold` and `general_multiplication_threshold` for at least three inputs in every finite degree. |
| [Bilinear](QuadraticMultiplication/Bilinear.lean), [BilinearThreshold](QuadraticMultiplication/BilinearThreshold.lean) | `reciprocal_outputs` gives the two-input converse. `rank_threshold_two_or_more` and `multiplication_threshold_two_or_more` cover all input counts from two onwards. |

## Reproduce the preprint

From `paper/`, run either command independently. Each source contains its own figures and bibliography. The supplement refers to main results by number.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error supplement.tex
```

## Comparing the statements with the proofs

The [Challenge](MultiplicationReview/Challenge.lean) states 12 results using only Mathlib. It includes all mathematical definitions needed to read the statements, with one deliberate placeholder per theorem. The [Solution](MultiplicationReview/Solution.lean) proves them using the [proof library of the preprint](https://github.com/ixixi/quadratic-multiplication-rank/tree/40cd95bdb99f001a763a2f4e49bc2f6b07bfa3c7). The two modules compile independently. The [configuration](comparator.json) lists the declarations in the namespace **MultiplicationReview** and permits only the three standard axioms listed above.

On Linux with bubblewrap available, run

~~~sh
lake build MultiplicationReview.Solution
lake comparator
~~~

| Paper | Compared theorem | Scope |
|---|---|---|
| Proposition 2.2 and Definition 2.4 | `duality` | Attainment of the minimum and equivalence of every length after pairing the output with a nonzero linear functional. |
| Theorems 4.1 and 7.1 | `threshold` | Linear lower bound and exact criterion for equality, including zero or one input. |
| Theorem 4.4 | `recurrence` | The Griesmer recurrence from n to n + 1 inputs for every n ≥ 0. |
| Theorems 5.6, 5.7 and 6.4 | `classification` | For n + 1 labelled inputs the map onto planes, point sets and n shifts has the required fibers and actual reciprocal and kernel coordinates. |
| Theorem 7.3 | `class_count` | Finite quotient and exact Möbius count at the linear bound in all degrees at least two. |
| Theorems 8.5, 12.2, 12.3 and Corollary 14.2 | `doubling` | The entire interpolation range, the exact jump, strict growth thereafter and both iterated lower bounds. |
| Lemma 9.3 | `norm_coordinates` | The signed Frobenius coordinate gives a bijection of directions with the q + 1 norm-one units. |
| Theorem 13.1 and Proposition 9.7 | `complementarity` | All endpoint conditions, the decomposition of each row and a tight split for every shortest formula at the jump. Common weights work for all eligible splits. |
| Proposition 13.3 and Corollaries 13.4 and 13.6 | `partial_products` | At the jump, the three alternatives bounding partial dimensions, exact increments and the dependent triple for q ≥ 3. |
| Theorem 13.7 | `other_axes` | A two-direction axis yields two disjoint substitution groups of size q + 1. All other axes have q + 1 kernel directions. |
| [Theorem 13.7](paper/main.tex#L2146-L2194) | [`two_directions`](MultiplicationReview/Challenge.lean#L259-L278) | The bijection records the unique two-direction axis (possibly the paired output), its unordered pair of kernel directions and the two contraction classes. The exact count gives 108 classes at $q=2$. |
| Example 13.8 | `binary_example` | A shortest six-term binary formula with three distinct nonzero entries on every axis including the output. |

For each unordered pair of kernel directions, fix nonzero representatives $a_0$ and $a_1$. The [inverse of the bijection](MultiplicationReview/Solution.lean#L362-L427) is [`send`](QuadraticMultiplication/TwoDirections.lean#L400-L406), which glues two threshold decompositions using the dual basis. A formula represents the resulting class **if and only if** the chosen axis has the prescribed kernel directions and substituting the two vectors on that axis recovers the prescribed decompositions up to row permutations and rescaling. In each surviving row, the rescaling factors multiply to the value of the removed factor.

## AI assistance

Yuri Odagiri directed the research and checked and understood parts of the paper. AI generated most of the text. OpenAI Codex (GPT-6.3 Astra) assisted with the mathematical arguments, implemented and checked the Lean proofs and prepared the manuscripts and comparison modules. Suggestions from Gemini, GPT and Claude informed the revisions. Only AI agents reviewed the Lean content. The author has not checked the Lean formalization personally.
