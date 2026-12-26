# From the paper to the Lean proofs

This index covers the 92 numbered statements in [the main paper](paper/main.pdf) and [the supplement](paper/supplement.pdf). Each number links to its PDF page and each topic to its LaTeX source. The last column links to all 289 explicit public declarations, including definitions and intermediate results. Names omit the prefix `QuadraticMultiplication.`. See [the verification file](checks/Verify.lean) for checks of the statements and axioms.

Rows group declarations by their mathematical role. Some proofs admit more than one route. For Theorem 13.7 the Lean count uses Theorem A.7, while the paper specializes Theorem 7.3 and Corollary 6.5. For Corollary 14.4 the Lean proof uses Theorem B.2 and the paper uses Theorem 12.3. The [equality examples](checks/EqualityExamples.lean) also check the two steps used in the main paper.

For multiplication of $n$ inputs the scalar rank has index $t=n+1$. The expression `rank l (n+1)` in Lean denotes $M_n=R_{n+1}$ when $l$ is nonzero.

## Section 1 · The multiplication problem

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma 1.1](paper/main.pdf#page=3) | [Multiplication pairing](paper/main.tex#L252) | [`pair`](QuadraticMultiplication/Pairing.lean#L22), [`pair_apply`](QuadraticMultiplication/Pairing.lean#L25), [`pair_ne_zero`](QuadraticMultiplication/Pairing.lean#L27), [`pair_injective`](QuadraticMultiplication/Pairing.lean#L34), [`pairEquiv`](QuadraticMultiplication/Pairing.lean#L42) |
| [Corollary 1.2](paper/main.pdf#page=4) | [Unique multiplier](paper/main.tex#L274) | [`existsUnique_multiplier`](QuadraticMultiplication/Pairing.lean#L45) |

## Section 2 · Decompositions and the output variable

| Result | Topic | Lean declarations |
|---|---|---|
| [Definition 2.1](paper/main.pdf#page=4) | [Scalar decompositions](paper/main.tex#L286) | [`Decomposes`](QuadraticMultiplication/Rank.lean#L25) |
| [Proposition 2.2](paper/main.pdf#page=4) | [Dualizing the output](paper/main.tex#L299) | [`MultDecomposes`](QuadraticMultiplication/Output.lean#L20), [`multDecomposes_iff`](QuadraticMultiplication/Output.lean#L27) |
| [Lemma 2.3](paper/main.pdf#page=4) | [Basis expansion](paper/main.tex#L331) | [`Decomposes.scale`](QuadraticMultiplication/Rank.lean#L32), [`decomposes_one`](QuadraticMultiplication/Rank.lean#L41), [`Decomposes.expand`](QuadraticMultiplication/Rank.lean#L70), [`decomposes_pow`](QuadraticMultiplication/Rank.lean#L87), [`exists_length`](QuadraticMultiplication/Rank.lean#L93) |
| [Definition 2.4](paper/main.pdf#page=5) | [Minimum length](paper/main.tex#L353) | [`Decomposes.mono`](QuadraticMultiplication/Rank.lean#L53), [`rank`](QuadraticMultiplication/Rank.lean#L100), [`rank_spec`](QuadraticMultiplication/Rank.lean#L103), [`Decomposes.rank_le`](QuadraticMultiplication/Rank.lean#L107), [`rank_le_iff`](QuadraticMultiplication/Rank.lean#L111), [`rank_le_iff_multDecomposes`](QuadraticMultiplication/Output.lean#L49) |
| [Corollary 2.5](paper/main.pdf#page=5) | [One-step upper bound](paper/main.tex#L364) | [`rank_succ_le`](QuadraticMultiplication/Rank.lean#L126) |

## Section 3 · Change of functional and contraction

| Result | Topic | Lean declarations |
|---|---|---|
| [Proposition 3.1](paper/main.pdf#page=5) | [Change of functional](paper/main.tex#L380) | [`decomposes_iff`](QuadraticMultiplication/Rank.lean#L63), [`rank_eq`](QuadraticMultiplication/Rank.lean#L115) |
| [Lemma 3.2](paper/main.pdf#page=5) | [Positivity and arity one](paper/main.tex#L399) | [`Decomposes.pos`](QuadraticMultiplication/Rank.lean#L44), [`rank_pos`](QuadraticMultiplication/Rank.lean#L120), [`rank_one`](QuadraticMultiplication/Rank.lean#L123) |
| [Lemma 3.3](paper/main.pdf#page=5) | [Contraction](paper/main.tex#L410) | [`contract_first`](QuadraticMultiplication/Contraction.lean#L57), [`Decomposes.contract`](QuadraticMultiplication/Contraction.lean#L73) |
| [Lemma 3.4](paper/main.pdf#page=6) | [Support after substitution](paper/main.tex#L442) | [`contract_rows`](QuadraticMultiplication/Contraction.lean#L22), [`rank_le_support`](QuadraticMultiplication/Contraction.lean#L42) |

## Section 4 · Rank growth and the Griesmer bound

| Result | Topic | Lean declarations |
|---|---|---|
| [Theorem 4.1](paper/main.pdf#page=6) | [Rank growth by contraction](paper/main.tex#L507) | [`rank_add_le_of_lt`](QuadraticMultiplication/Contraction.lean#L79), [`rank_growth`](QuadraticMultiplication/Contraction.lean#L94), [`rank_succ_ge`](QuadraticMultiplication/Contraction.lean#L98), [`rank_lower`](QuadraticMultiplication/Contraction.lean#L102), [`arity_le_rank`](QuadraticMultiplication/Contraction.lean#L110), [`rank_two`](QuadraticMultiplication/Contraction.lean#L116) |
| [Proposition 4.2](paper/main.pdf#page=6) | [Independence at equality](paper/main.tex#L541) | [`rank_le_axis_support`](QuadraticMultiplication/Arcs.lean#L24), [`independent_of_minimal_step`](QuadraticMultiplication/Arcs.lean#L39), [`independent_of_minimal_length`](QuadraticMultiplication/Arcs.lean#L70) |
| [Lemma 4.3](paper/main.pdf#page=7) | [Griesmer bound](paper/main.tex#L580) | [`griesmer_of_support`](QuadraticMultiplication/Griesmer.lean#L128) |
| [Theorem 4.4](paper/main.pdf#page=7) | [Rank recurrence](paper/main.tex#L617) | [`rank_griesmer`](QuadraticMultiplication/Griesmer.lean#L140) |
| [Corollary 4.5](paper/main.pdf#page=8) | [A necessary condition](paper/main.tex#L633) | [`rank_le_card_of_minimal_step`](QuadraticMultiplication/Griesmer.lean#L150), [`size_constraint_of_minimal_length`](QuadraticMultiplication/Griesmer.lean#L169) |
| [Proposition 4.6](paper/main.pdf#page=8) | [Interpolation in arbitrary degree](paper/main.tex#L660) | [`interpolate_product`](QuadraticMultiplication/GeneralNodes.lean#L28), [`multDecomposes_of_powerBasis`](QuadraticMultiplication/GeneralNodes.lean#L79), [`rank_general_nodes`](QuadraticMultiplication/GeneralNodes.lean#L100) |

## Section 5 · Recovering a projective line from the outputs

| Result | Topic | Lean declarations |
|---|---|---|
| [Definition 5.1](paper/main.pdf#page=8) | [Formulas and equivalence](paper/main.tex#L709) | [`Formula`](QuadraticMultiplication/Formula.lean#L22), [`Formula.Equivalent`](QuadraticMultiplication/FormulaUniqueness.lean#L22), [`Formula.classes`](QuadraticMultiplication/FormulaUniqueness.lean#L28) |
| [Definition 5.2](paper/main.pdf#page=9) | [Generating lines](paper/main.tex#L722) | [`GeneratingLine`](QuadraticMultiplication/PrimitiveLines.lean#L17), [`linePoints`](QuadraticMultiplication/PrimitiveLines.lean#L23) |
| [Lemma 5.3](paper/main.pdf#page=9) | [The line through two points](paper/main.tex#L729) | [`span_pair_units`](QuadraticMultiplication/LineSpan.lean#L15), [`span_eq_plane`](QuadraticMultiplication/LineSpan.lean#L25), [`generating_basis`](QuadraticMultiplication/LineCount.lean#L99) |
| [Lemma 5.4](paper/main.pdf#page=9) | [Isolating a row](paper/main.tex#L746) | [`Formula.blocks`](QuadraticMultiplication/Formula.lean#L30), [`Formula.kill`](QuadraticMultiplication/Formula.lean#L68), [`Formula.no_common`](QuadraticMultiplication/Formula.lean#L116), [`Formula.exact_zeros`](QuadraticMultiplication/Formula.lean#L134), [`Formula.isolate`](QuadraticMultiplication/Formula.lean#L163), [`Formula.out_ne`](QuadraticMultiplication/Formula.lean#L178) |
| [Lemma 5.5](paper/main.pdf#page=9) | [Exchange](paper/main.tex#L767) | [`Formula.node`](QuadraticMultiplication/Formula.lean#L186), [`Formula.reserve`](QuadraticMultiplication/Formula.lean#L190) |
| [Theorem 5.6](paper/main.pdf#page=10) | [Input directions and normalization](paper/main.tex#L817) | [`Formula.Matches`](QuadraticMultiplication/FormulaData.lean#L62), [`Formula.extract`](QuadraticMultiplication/FormulaData.lean#L119), [`Formula.Matches.exists_input`](QuadraticMultiplication/FormulaData.lean#L127), [`Formula.Matches.output`](QuadraticMultiplication/FormulaData.lean#L135), [`Formula.Matches.normalized`](QuadraticMultiplication/FormulaData.lean#L146), [`Formula.Matches.reciprocal`](QuadraticMultiplication/FormulaData.lean#L152) |
| [Theorem 5.7](paper/main.pdf#page=10) | [The line of reciprocal outputs](paper/main.tex#L846) | [`Formula.expansion`](QuadraticMultiplication/FormulaPlane.lean#L33), [`Formula.Matches.injective`](QuadraticMultiplication/FormulaPlane.lean#L76), [`Formula.Matches.collinear`](QuadraticMultiplication/FormulaPlane.lean#L90), [`Formula.ratios`](QuadraticMultiplication/FormulaPlane.lean#L121), [`Formula.Matches.generates`](QuadraticMultiplication/FormulaPlane.lean#L134) |

## Section 6 · Interpolation and the classification

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma 6.1](paper/main.pdf#page=11) | [Interpolation at prescribed directions](paper/main.tex#L893) | [`Formula.chart`](QuadraticMultiplication/LineInterpolation.lean#L23), [`Formula.product_degree_le_sum`](QuadraticMultiplication/LineInterpolation.lean#L28), [`Formula.chart_prod_sum`](QuadraticMultiplication/LineInterpolation.lean#L34), [`Formula.chart_prod`](QuadraticMultiplication/LineInterpolation.lean#L50), [`Formula.product_degree`](QuadraticMultiplication/LineInterpolation.lean#L55), [`Formula.interpolate`](QuadraticMultiplication/LineInterpolation.lean#L96) |
| [Theorem 6.2](paper/main.pdf#page=11) | [Reconstruction](paper/main.tex#L919) | [`Formula.coordinates`](QuadraticMultiplication/LineInterpolation.lean#L122), [`Formula.reconstruct`](QuadraticMultiplication/Reconstruct.lean#L149) |
| [Lemma 6.3](paper/main.pdf#page=11) | [Uniqueness with the rows fixed](paper/main.tex#L948) | [`Formula.Matches.transport`](QuadraticMultiplication/FormulaUniqueness.lean#L119), [`Formula.Matches.rescale`](QuadraticMultiplication/FormulaUniqueness.lean#L129), [`Formula.Matches.equivalent`](QuadraticMultiplication/FormulaUniqueness.lean#L140) |
| [Theorem 6.4](paper/main.pdf#page=11) | [Classification at the linear bound](paper/main.tex#L962) | [`Formula.Equivalent.transport`](QuadraticMultiplication/FormulaUniqueness.lean#L146), [`Formula.Parameters`](QuadraticMultiplication/FormulaClasses.lean#L22), [`Formula.Represents`](QuadraticMultiplication/FormulaClasses.lean#L32), [`Formula.represents_exists`](QuadraticMultiplication/FormulaClasses.lean#L38), [`Formula.represents_surjective`](QuadraticMultiplication/FormulaClasses.lean#L63), [`Formula.Represents.equivalent`](QuadraticMultiplication/FormulaClasses.lean#L90), [`Formula.Represents.unique`](QuadraticMultiplication/FormulaClasses.lean#L139), [`Formula.classification`](QuadraticMultiplication/FormulaClasses.lean#L162) |
| [Corollary 6.5](paper/main.pdf#page=12) | [Pairing preserves the quotient](paper/main.tex#L990) | [`ScalarFormula`](QuadraticMultiplication/FormulaDual.lean#L22), [`scalarClasses`](QuadraticMultiplication/FormulaDual.lean#L27), [`scalarClasses_square`](QuadraticMultiplication/FormulaDual.lean#L46), [`Formula.dual`](QuadraticMultiplication/FormulaDual.lean#L54), [`Formula.dualClasses`](QuadraticMultiplication/FormulaDual.lean#L87), [`Formula.dualClassification`](QuadraticMultiplication/FormulaDual.lean#L116) |

## Section 7 · The threshold and the number of classes

| Result | Topic | Lean declarations |
|---|---|---|
| [Theorem 7.1](paper/main.pdf#page=12) | [Attaining the linear bound over an arbitrary field](paper/main.tex#L1012) | [`multiplication_simple_iff`](QuadraticMultiplication/FormulaCount.lean#L25), [`rank_simple_iff`](QuadraticMultiplication/FormulaCount.lean#L64) |
| [Lemma 7.2](paper/main.pdf#page=12) | [Counting generating lines](paper/main.tex#L1034) | [`fullDegreeCount`](QuadraticMultiplication/LineCountDegree.lean#L21), [`full_degree_moebius`](QuadraticMultiplication/LineCountDegree.lean#L57), [`card_full_degree`](QuadraticMultiplication/LineCountDegree.lean#L83), [`card_linePoints`](QuadraticMultiplication/LineCount.lean#L73), [`card_generatingLine`](QuadraticMultiplication/LineCount.lean#L161) |
| [Theorem 7.3](paper/main.pdf#page=13) | [Number of formula classes](paper/main.tex#L1064) | [`card_ray_general`](QuadraticMultiplication/FormulaCount.lean#L73), [`Formula.finite_classes`](QuadraticMultiplication/FormulaCount.lean#L83), [`Formula.card_classes`](QuadraticMultiplication/FormulaCount.lean#L92), [`Formula.count`](QuadraticMultiplication/FormulaCount.lean#L106), [`Formula.count_quadratic`](QuadraticMultiplication/FormulaCount.lean#L116) |
| [Example 7.4](paper/main.pdf#page=13) | [Three inputs of degree three](paper/main.tex#L1082) | [`fullDegreeCount_prime`](QuadraticMultiplication/LineCountDegree.lean#L88), [`Formula.count_cubic_seven`](QuadraticMultiplication/FormulaCount.lean#L127) |

## Section 8 · A quadratic estimate by counting directions

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma 8.1](paper/main.pdf#page=13) | [Interpolation with a value at infinity](paper/main.tex#L1109) | [`projective_interpolation`](QuadraticMultiplication/Interpolation.lean#L21) |
| [Proposition 8.2](paper/main.pdf#page=13) | [Quadratic interpolation](paper/main.tex#L1124) | [`multDecomposes_of_embedding`](QuadraticMultiplication/Threshold.lean#L35), [`rank_of_embedding`](QuadraticMultiplication/Threshold.lean#L61) |
| [Corollary 8.3](paper/main.pdf#page=14) | [Infinite base fields](paper/main.tex#L1143) | [`rank_of_infinite`](QuadraticMultiplication/Growth.lean#L56) |
| [Lemma 8.4](paper/main.pdf#page=14) | [Counting contractions](paper/main.tex#L1158) | [`card_mul_le_of_support`](QuadraticMultiplication/Directions.lean#L26), [`rank_direction_bound`](QuadraticMultiplication/Directions.lean#L64) |
| [Theorem 8.5](paper/main.pdf#page=14) | [The quadratic threshold](paper/main.tex#L1203) | [`rank_strict`](QuadraticMultiplication/Threshold.lean#L70), [`rank_eq_arity_iff`](QuadraticMultiplication/Threshold.lean#L83), [`rank_next_bounds`](QuadraticMultiplication/Threshold.lean#L95) |
| [Corollary 8.6](paper/main.pdf#page=15) | [Threshold for the product map](paper/main.tex#L1227) | [`multiplication_threshold`](QuadraticMultiplication/Threshold.lean#L105) |
| [Lemma 8.7](paper/main.pdf#page=15) | [Directions](paper/main.tex#L1246) | [`Ray`](QuadraticMultiplication/Kernel.lean#L23), [`ray`](QuadraticMultiplication/Kernel.lean#L29), [`ray_surjective`](QuadraticMultiplication/Kernel.lean#L32), [`ray_eq_iff`](QuadraticMultiplication/Kernel.lean#L36), [`kernelRep`](QuadraticMultiplication/Kernel.lean#L60), [`kernelRay`](QuadraticMultiplication/Kernel.lean#L65), [`card_ray`](QuadraticMultiplication/Kernel.lean#L70), [`kernelRep_mem`](QuadraticMultiplication/Kernel.lean#L82), [`eval_eq_zero_iff`](QuadraticMultiplication/Kernel.lean#L91), [`linear_eq_of_two_rays`](QuadraticMultiplication/Kernel.lean#L109), [`kernelRay_eq_iff`](QuadraticMultiplication/Kernel.lean#L117) |
| [Lemma 8.8](paper/main.pdf#page=15) | [Transversals](paper/main.tex#L1275) | [`row_unique_of_vanish`](QuadraticMultiplication/Rigidity.lean#L25), [`factor_ne_zero`](QuadraticMultiplication/Rigidity.lean#L49), [`kernel_pattern`](QuadraticMultiplication/Rigidity.lean#L60) |

## Section 9 · Partial products from a shortest decomposition

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma 9.1](paper/main.pdf#page=16) | [Simultaneous substitutions](paper/main.tex#L1320) | [`cover_bound`](QuadraticMultiplication/GapCover.lean#L41) |
| [Lemma 9.2](paper/main.pdf#page=16) | [Nonzero factors in a shortest sum](paper/main.tex#L1339) | [`Gap.shortest_nonzero`](QuadraticMultiplication/GapTriple.lean#L340) |
| [Lemma 9.3](paper/main.pdf#page=16) | [Frobenius coordinates](paper/main.tex#L1354) | [`frobenius_coordinates`](QuadraticMultiplication/Frobenius.lean#L19), [`form_coordinates`](QuadraticMultiplication/Frobenius.lean#L55), [`ratio_eq_iff`](QuadraticMultiplication/Frobenius.lean#L69), [`normalized_form`](QuadraticMultiplication/EndpointsCoefficients.lean#L104), [`norm_one_iff`](QuadraticMultiplication/NormOne.lean#L21), [`kernel_label_equiv`](QuadraticMultiplication/NormOne.lean#L30) |
| [Lemma 9.4](paper/main.pdf#page=17) | [Endpoint coefficients](paper/main.tex#L1406) | [`extract_moments`](QuadraticMultiplication/EndpointsCoefficients.lean#L76), [`conjugate_weight`](QuadraticMultiplication/EndpointsCoefficients.lean#L112) |
| [Definition 9.5](paper/main.pdf#page=17) | [Partial products and endpoint data](paper/main.tex#L1436) | [`partialSpace`](QuadraticMultiplication/PartialProducts.lean#L17), [`partialDim`](QuadraticMultiplication/PartialProducts.lean#L21), [`axisProportional`](QuadraticMultiplication/PartialProducts.lean#L25), [`lowerSpace`](QuadraticMultiplication/Endpoints.lean#L17), [`upperSpace`](QuadraticMultiplication/Endpoints.lean#L21), [`EndpointData`](QuadraticMultiplication/Endpoints.lean#L25) |
| [Lemma 9.6](paper/main.pdf#page=17) | [Independence and spanning](paper/main.tex#L1467) | [`shortest_rows_independent`](QuadraticMultiplication/EndpointsSpan.lean#L22), [`shortest_rows_extended`](QuadraticMultiplication/EndpointsSpan.lean#L51), [`partial_products_annihilate`](QuadraticMultiplication/EndpointsSpan.lean#L77), [`EndpointData.span_top`](QuadraticMultiplication/EndpointsSpan.lean#L92) |
| [Proposition 9.7](paper/main.pdf#page=18) | [Data from a shortest decomposition](paper/main.tex#L1497) | [`kernelLabels`](QuadraticMultiplication/EndpointsSpan.lean#L114), [`kernelLabels_eq`](QuadraticMultiplication/EndpointsSpan.lean#L133), [`endpoints_kernelLabels`](QuadraticMultiplication/EndpointsSpan.lean#L142), [`endpoints_of_shortest`](QuadraticMultiplication/EndpointsSpan.lean#L213) |
| [Lemma 9.8](paper/main.pdf#page=18) | [Complementary dimensions](paper/main.tex#L1551) | [`weightedPair`](QuadraticMultiplication/EndpointsDim.lean#L18), [`weightedPair_apply`](QuadraticMultiplication/EndpointsDim.lean#L21), [`weightedPair_comm`](QuadraticMultiplication/EndpointsDim.lean#L25), [`weightedPair_injective`](QuadraticMultiplication/EndpointsDim.lean#L29), [`lower_le_partial`](QuadraticMultiplication/EndpointsDim.lean#L36), [`upper_le_partial`](QuadraticMultiplication/EndpointsDim.lean#L42), [`EndpointData.lower_orthogonal`](QuadraticMultiplication/EndpointsDim.lean#L48), [`EndpointData.full_not_lower`](QuadraticMultiplication/EndpointsDim.lean#L80), [`EndpointData.one_not_upper`](QuadraticMultiplication/EndpointsDim.lean#L94), [`EndpointData.lower_dim`](QuadraticMultiplication/EndpointsDim.lean#L103), [`partial_le_upper_sup_one`](QuadraticMultiplication/EndpointsDim.lean#L116), [`EndpointData.upper_dim`](QuadraticMultiplication/EndpointsDim.lean#L125), [`EndpointData.upper_sum`](QuadraticMultiplication/EndpointsDim.lean#L132), [`EndpointData.mem_upper`](QuadraticMultiplication/EndpointsDim.lean#L140), [`EndpointData.cap`](QuadraticMultiplication/EndpointsDim.lean#L152) |
| [Lemma 9.9](paper/main.pdf#page=19) | [Equality for complementary dimensions](paper/main.tex#L1589) | [`EndpointData.intersection_iff`](QuadraticMultiplication/Equality.lean#L48) |

## Section 10 · When the dimension increases by one

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma 10.1](paper/main.pdf#page=19) | [Growth by one dimension](paper/main.tex#L1612) | [`EndpointData.growth_one`](QuadraticMultiplication/RigidityGrowth.lean#L32), [`EndpointData.map_lower_eq_upper`](QuadraticMultiplication/RigidityGrowth.lean#L61) |
| [Lemma 10.2](paper/main.pdf#page=19) | [Single axes and pairs](paper/main.tex#L1631) | [`EndpointData.single_dim`](QuadraticMultiplication/RigidityGrowth.lean#L80), [`EndpointData.pair_dim`](QuadraticMultiplication/RigidityGrowth.lean#L109) |
| [Lemma 10.3](paper/main.pdf#page=19) | [Diagonal actions](paper/main.tex#L1651) | [`EndpointData.diagonal_scalar`](QuadraticMultiplication/RigidityGrowthScalar.lean#L129) |
| [Proposition 10.4](paper/main.pdf#page=20) | [Choosing between two axes](paper/main.tex#L1698) | [`EndpointData.proportional_of_unit_growth`](QuadraticMultiplication/RigidityGrowth.lean#L138), [`EndpointData.growth_step`](QuadraticMultiplication/RigidityGrowth.lean#L170) |

## Section 11 · A second column for a repeated class

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma 11.1](paper/main.pdf#page=20) | [Paired evaluations](paper/main.tex#L1724) | [`Doubling.paired_dimension`](QuadraticMultiplication/DoublingPairs.lean#L81) |
| [Lemma 11.2](paper/main.pdf#page=21) | [Blocks and axes](paper/main.tex#L1757) | [`Doubling.proportional_equiv`](QuadraticMultiplication/DoublingBlocks.lean#L23), [`Doubling.deficient_blocks`](QuadraticMultiplication/DoublingBlocks.lean#L43) |
| [Lemma 11.3](paper/main.pdf#page=21) | [A companion for each class](paper/main.tex#L1785) | [`Doubling.companion`](QuadraticMultiplication/DoublingBlocks.lean#L103) |

## Section 12 · Splitting the axes and proving doubling

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma 12.1](paper/main.pdf#page=21) | [Splitting the axes](paper/main.tex#L1809) | [`Doubling.split_axes`](QuadraticMultiplication/DoublingSelection.lean#L90), [`Doubling.bound_of_growth`](QuadraticMultiplication/Doubling.lean#L26) |
| [Theorem 12.2](paper/main.pdf#page=22) | [Lower bound beyond interpolation](paper/main.tex#L1908) | [`rank_after_threshold`](QuadraticMultiplication/Doubling.lean#L50) |
| [Theorem 12.3](paper/main.pdf#page=23) | [Doubling](paper/main.tex#L1929) | [`rank_doubling`](QuadraticMultiplication/Doubling.lean#L60), [`multiplication_doubling`](QuadraticMultiplication/Doubling.lean#L67) |

## Section 13 · What a shortest formula must satisfy at doubling

| Result | Topic | Lean declarations |
|---|---|---|
| [Theorem 13.1](paper/main.pdf#page=23) | [Structure at doubling](paper/main.tex#L1956) | [`Doubling.Tight`](QuadraticMultiplication/Equality.lean#L196), [`Doubling.tight_of_split`](QuadraticMultiplication/Equality.lean#L200), [`doubling_structure`](QuadraticMultiplication/Equality.lean#L242) |
| [Lemma 13.2](paper/main.pdf#page=24) | [Keeping axes in reserve](paper/main.tex#L2018) | [`Doubling.Protects`](QuadraticMultiplication/Equality.lean#L71), [`Doubling.Remaining`](QuadraticMultiplication/Equality.lean#L77), [`Doubling.HasCompanions`](QuadraticMultiplication/Equality.lean#L82), [`Doubling.remaining_bound`](QuadraticMultiplication/Equality.lean#L168), [`Doubling.remaining_of_pairwise`](QuadraticMultiplication/Equality.lean#L189) |
| [Proposition 13.3](paper/main.pdf#page=24) | [A bound before completing the split](paper/main.tex#L2068) | [`shortest_partial_bound`](QuadraticMultiplication/Equality.lean#L224), [`doubling_prefix`](QuadraticMultiplication/Equality.lean#L264), [`doubling_seed`](QuadraticMultiplication/Equality.lean#L279) |
| [Corollary 13.4](paper/main.pdf#page=24) | [Exact increments](paper/main.tex#L2086) | [`Doubling.exact_step`](QuadraticMultiplication/Equality.lean#L290) |
| [Proposition 13.5](paper/main.pdf#page=25) | [Selecting axes with small partial dimension](paper/main.tex#L2105) | [`Doubling.exists_remaining`](QuadraticMultiplication/Equality.lean#L329), [`Doubling.dependent_of_partialDim`](QuadraticMultiplication/Equality.lean#L353), [`exists_small_partial`](QuadraticMultiplication/Equality.lean#L369) |
| [Corollary 13.6](paper/main.pdf#page=25) | [Dependence on three axes](paper/main.tex#L2125) | [`doubling_dependent_triple`](QuadraticMultiplication/Equality.lean#L384) |
| [Theorem 13.7](paper/main.pdf#page=25) | [Two kernel directions at doubling](paper/main.tex#L2146) | [`columnRays`](QuadraticMultiplication/TwoDirections.lean#L24), [`twoDirectionClasses`](QuadraticMultiplication/TwoDirections.lean#L28), [`TwoDirections.Labels`](QuadraticMultiplication/TwoDirections.lean#L36), [`TwoDirections.order`](QuadraticMultiplication/TwoDirections.lean#L42), [`TwoDirections.point`](QuadraticMultiplication/TwoDirections.lean#L47), [`TwoDirections.invariant`](QuadraticMultiplication/TwoDirections.lean#L143), [`TwoDirections.partition`](QuadraticMultiplication/TwoDirections.lean#L194), [`TwoDirections.Choices`](QuadraticMultiplication/TwoDirections.lean#L393), [`TwoDirections.Parameters`](QuadraticMultiplication/TwoDirections.lean#L397), [`TwoDirections.classification`](QuadraticMultiplication/TwoDirections.lean#L461), [`TwoDirections.other_columns`](QuadraticMultiplication/TwoDirections.lean#L469), [`TwoDirections.count`](QuadraticMultiplication/TwoDirections.lean#L501), [`TwoDirections.count_binary`](QuadraticMultiplication/TwoDirections.lean#L519) |
| [Example 13.8](paper/main.pdf#page=26) | [A shortest formula with three directions on every axis](paper/main.tex#L2200) | [`binary_rows`](QuadraticMultiplication/BinaryFormula.lean#L32), [`threeValues`](QuadraticMultiplication/BinaryFormula.lean#L54), [`threeValues.excludes_pair`](QuadraticMultiplication/BinaryFormula.lean#L59), [`binary_three_values`](QuadraticMultiplication/BinaryFormula.lean#L82) |

## Section 14 · Growth with the number of inputs

| Result | Topic | Lean declarations |
|---|---|---|
| [Proposition 14.1](paper/main.pdf#page=26) | [Iterated lower bound](paper/main.tex#L2239) | [`direction_iff_ceil`](QuadraticMultiplication/Growth.lean#L61), [`rank_ceil_lower`](QuadraticMultiplication/Growth.lean#L73), [`rank_iterate`](QuadraticMultiplication/Growth.lean#L79), [`rank_exponential_lower`](QuadraticMultiplication/Growth.lean#L90) |
| [Corollary 14.2](paper/main.pdf#page=27) | [Starting at the doubled rank](paper/main.tex#L2265) | [`rank_linear_after_doubling`](QuadraticMultiplication/Doubling.lean#L78), [`rank_strict_after_doubling`](QuadraticMultiplication/Doubling.lean#L94), [`rank_exponential_after_doubling`](QuadraticMultiplication/Doubling.lean#L102) |
| [Proposition 14.3](paper/main.pdf#page=27) | [Products in blocks](paper/main.tex#L2293) | [`MultDecomposes.combine`](QuadraticMultiplication/Growth.lean#L24), [`rank_submultiplicative`](QuadraticMultiplication/Growth.lean#L40), [`rank_blocks`](QuadraticMultiplication/Growth.lean#L47), [`rank_blocks_upper`](QuadraticMultiplication/Growth.lean#L97) |
| [Corollary 14.4](paper/main.pdf#page=27) | [Rank nine over the binary field](paper/main.tex#L2316) | [`rank_five_of_two`](QuadraticMultiplication/Binary.lean#L21) |

## Supplement A · Quadratic classification by scalar kernels

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma A.1](paper/supplement.pdf#page=1) | [Rectangle identity](paper/supplement.tex#L87) | [`Pattern`](QuadraticMultiplication/Patterns.lean#L22), [`Pattern.rigid`](QuadraticMultiplication/Patterns.lean#L43), [`Pattern.split`](QuadraticMultiplication/Patterns.lean#L65) |
| [Lemma A.2](paper/supplement.pdf#page=2) | [Interpolation on prescribed lines](paper/supplement.tex#L159) | [`nodeForm`](QuadraticMultiplication/KernelInterpolation.lean#L24), [`nodeForm_ne_zero`](QuadraticMultiplication/KernelInterpolation.lean#L28), [`nodeForm_ray`](QuadraticMultiplication/KernelInterpolation.lean#L32), [`nodeWeight`](QuadraticMultiplication/KernelInterpolation.lean#L44), [`nodeWeight_ne_zero`](QuadraticMultiplication/KernelInterpolation.lean#L47), [`kernel_interpolation`](QuadraticMultiplication/KernelInterpolation.lean#L121) |
| [Theorem A.3](paper/supplement.pdf#page=3) | [Realization of kernel arrays](paper/supplement.tex#L200) | [`realize_directions`](QuadraticMultiplication/Classification.lean#L25), [`classify`](QuadraticMultiplication/Classification.lean#L78) |
| [Lemma A.4](paper/supplement.pdf#page=3) | [Uniqueness with the rows ordered](paper/supplement.tex#L229) | [`isolate_row`](QuadraticMultiplication/Rigidity.lean#L79), [`same_kernels_iff`](QuadraticMultiplication/Rigidity.lean#L98) |
| [Definition A.5](paper/supplement.pdf#page=3) | [Equivalence of scalar decompositions](paper/supplement.tex#L250) | [`SquareDecomposition`](QuadraticMultiplication/Enumeration.lean#L23), [`decompositionSetoid`](QuadraticMultiplication/Enumeration.lean#L28), [`scalarClasses_square`](QuadraticMultiplication/FormulaDual.lean#L46) |
| [Proposition A.6](paper/supplement.pdf#page=3) | [Coordinates for the arrays](paper/supplement.tex#L267) | [`Pattern.base`](QuadraticMultiplication/Counts.lean#L24), [`Pattern.shift`](QuadraticMultiplication/Counts.lean#L33), [`Pattern.entry`](QuadraticMultiplication/Counts.lean#L36), [`Pattern.total`](QuadraticMultiplication/Counts.lean#L40), [`Pattern.coordinates`](QuadraticMultiplication/Counts.lean#L48), [`Pattern.coordinates_eq_iff`](QuadraticMultiplication/Counts.lean#L81), [`Pattern.coordinates_surjective`](QuadraticMultiplication/Counts.lean#L106), [`Pattern.rowSetoid`](QuadraticMultiplication/Counts.lean#L137), [`Pattern.orbitEquiv`](QuadraticMultiplication/Counts.lean#L148), [`Pattern.card_orbits`](QuadraticMultiplication/Counts.lean#L158) |
| [Theorem A.7](paper/supplement.pdf#page=4) | [Classification and count](paper/supplement.tex#L299) | [`card_decompositions_one`](QuadraticMultiplication/Enumeration.lean#L48), [`kernelOrbitEquiv`](QuadraticMultiplication/Enumeration.lean#L69), [`decompositionEquiv`](QuadraticMultiplication/Enumeration.lean#L101), [`finite_decompositions`](QuadraticMultiplication/Enumeration.lean#L107), [`card_decompositions`](QuadraticMultiplication/Enumeration.lean#L115) |

## Supplement B · An elementary bound from repeated labels

| Result | Topic | Lean declarations |
|---|---|---|
| [Lemma B.1](paper/supplement.pdf#page=4) | [Two extra rows](paper/supplement.tex#L348) | [`Gap.two_extra`](QuadraticMultiplication/Gap.lean#L67) |
| [Theorem B.2](paper/supplement.pdf#page=5) | [Two extra terms](paper/supplement.tex#L375) | [`rank_gap_two`](QuadraticMultiplication/Gap.lean#L114), [`rank_gap_bounds`](QuadraticMultiplication/Gap.lean#L131), [`rank_four_of_two`](QuadraticMultiplication/Gap.lean#L137) |
| [Proposition B.3](paper/supplement.pdf#page=5) | [Excluding triple repetitions](paper/supplement.tex#L404) | [`Gap.no_triple`](QuadraticMultiplication/GapTriple.lean#L360) |
| [Lemma B.4](paper/supplement.pdf#page=6) | [Five matchings](paper/supplement.tex#L524) | [`Gap.rainbow`](QuadraticMultiplication/Rainbow.lean#L363) |
| [Lemma B.5](paper/supplement.pdf#page=7) | [The first length beyond the threshold](paper/supplement.tex#L648) | [`Gap.first_gap`](QuadraticMultiplication/GapThree.lean#L61) |
| [Theorem B.6](paper/supplement.pdf#page=8) | [Rank beyond the threshold](paper/supplement.tex#L667) | [`rank_gap_three`](QuadraticMultiplication/GapThree.lean#L116), [`rank_five_of_three`](QuadraticMultiplication/GapThree.lean#L125) |

## Supplement C · Support bounds in arbitrary degree

| Result | Topic | Lean declarations |
|---|---|---|
| [Corollary C.1](paper/supplement.pdf#page=8) | [Comparing the two bounds](paper/supplement.tex#L692) | [`rank_threshold_interval`](QuadraticMultiplication/GeneralNodes.lean#L113), [`rank_threshold_exists`](QuadraticMultiplication/GeneralNodes.lean#L134), [`rank_threshold_of_dvd`](QuadraticMultiplication/GeneralNodes.lean#L154) |
| [Lemma C.2](paper/supplement.pdf#page=9) | [Restricting two columns](paper/supplement.tex#L742) | [`no_common_zero`](QuadraticMultiplication/Shortening.lean#L24), [`exists_exact_zeros`](QuadraticMultiplication/Shortening.lean#L42), [`shortened_relation`](QuadraticMultiplication/Shortening.lean#L163) |
| [Proposition C.3](paper/supplement.pdf#page=10) | [A projective coordinate](paper/supplement.tex#L808) | [`length_le_card_add_one`](QuadraticMultiplication/CrossRatio.lean#L192) |
| [Theorem C.4](paper/supplement.pdf#page=10) | [At least three inputs](paper/supplement.tex#L881) | [`rank_general_threshold`](QuadraticMultiplication/CrossRatioThreshold.lean#L27), [`general_multiplication_threshold`](QuadraticMultiplication/CrossRatioThreshold.lean#L50) |
| [Proposition C.5](paper/supplement.pdf#page=11) | [Reciprocal output vectors](paper/supplement.tex#L923) | [`reciprocal_outputs`](QuadraticMultiplication/Bilinear.lean#L165) |
| [Theorem C.6](paper/supplement.pdf#page=12) | [Two inputs](paper/supplement.tex#L974) | [`rank_bilinear_threshold`](QuadraticMultiplication/BilinearThreshold.lean#L54) |
| [Theorem C.7](paper/supplement.pdf#page=12) | [Attaining the linear bound](paper/supplement.tex#L996) | [`rank_threshold_two_or_more`](QuadraticMultiplication/BilinearThreshold.lean#L73), [`multiplication_threshold_two_or_more`](QuadraticMultiplication/BilinearThreshold.lean#L83) |
