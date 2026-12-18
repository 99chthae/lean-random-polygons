import PoissonPolygons.Preliminaries.ConventionBound
import PoissonPolygons.Preliminaries.GrowthIntroEfron
import PoissonPolygons.Preliminaries.PairDistances
import PoissonPolygons.Preliminaries.ConditionPoisson
import PoissonPolygons.Preliminaries.SingleCap
import PoissonPolygons.Preliminaries.GrowthIntro
import PoissonPolygons.Preliminaries.DepthProcessLaw
import PoissonPolygons.Preliminaries.BinSample
import PoissonPolygons.Preliminaries.BinRealization
import PoissonPolygons.Preliminaries.ExtremalModels
import PoissonPolygons.Preliminaries.EfronPoisson
import PoissonPolygons.Preliminaries.WassJoint
import PoissonPolygons.Preliminaries.SectionNine
import PardonAudit.CapEquality
import PardonAudit.ExampleOriginal
import PardonAudit.Equality
import PardonAudit.Extra
import PardonAudit.Sharp
import PoissonPolygons.Preliminaries.Realization
import PardonAudit.Standard
import PardonAudit.Growth
import Lean.Elab.Command

/-! Inspect types and proof terms. The general axiom scan cannot detect a change
to the set of named literature propositions reached by a proof. When a proved
geometric proposition occurs, require its proof in the dependency graph. -/
open Lean Elab Command PoissonPolygons

run_cmd do
  let env ← getEnv
  let finalInputs := [``Pardon.Section9, ``TY.Theorem21Remark22]
  let registered := finalInputs ++ [``TY.Wasserstein21Remark22, ``Pardon.Equation14, ``Pardon.Section9Full, ``Pardon.Proposition41,
    ``Pardon.Equation67, ``Pardon.Moment2012, ``Pardon.Equation39, ``Pardon.Equation14Sharp]
  let binRefs := [``Pardon.Section9Full, ``Pardon.Equation14, ``Pardon.Moment2012,
    ``TY.Theorem21Remark22, ``Pardon.Equation39]
  let binReach := finalInputs ++ [``TY.Wasserstein21Remark22, ``Pardon.Equation14,
    ``Pardon.Section9Full, ``Pardon.Moment2012, ``Pardon.Equation39]
  let poissonReach := finalInputs ++ [``Pardon.Equation14, ``Pardon.Section9Full]
  let proved := [
    (``Pardon.StandardPosition, ``Pardon.standardPosition),
    (``Pardon.Lemma36, ``Pardon.lemma36), (``Pardon.Lemma37, ``Pardon.lemma37),
    (``Pardon.Equation52, ``Pardon.equation52), (``Pardon.Lemma73, ``Pardon.lemma73),
    (``Pardon.Lemma74, ``Pardon.lemma74), (``DepthComparison, ``Pardon.depth136)]
  -- Only project modules can depend on project declarations. Traverse
  -- their kernel types and proof terms. GeometryAudit separately walks all
  -- dependencies including Mathlib and the foundational axioms.
  let mut project : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`PoissonPolygons).isPrefixOf m || (`PardonAudit).isPrefixOf m then
      for n in d.constNames do project := project.insert n
  let check : Name → List Name → CommandElabM Unit := fun (n : Name) (expected : List Name) => do
    let mut visited : NameSet := {}
    let mut todo := [n]
    repeat
      let x :: rest := todo | break
      todo := rest
      unless visited.contains x do
        visited := visited.insert x
        let some info := env.checked.get.find? x | throwError "Missing declaration {x}"
        for dep in info.getUsedConstantsAsSet do
          if project.contains dep then todo := dep :: todo
    let used := registered.filter visited.contains
    unless used == expected do
      throwError "Unexpected registered dependencies of {n}: {used}, expected {expected}"
    let signature := (← getConstInfo n).type.getUsedConstants
    for (statement, proof) in proved do
      let companion := n == ``Pardon.lemma21_depth_direct && statement == ``DepthComparison
      if !companion && n != proof && signature.contains statement then
        throwError "{n} still mentions the proved premise {statement} in its type"
      if !companion && visited.contains statement && !visited.contains proof then
        throwError "{n} reaches {statement} without its verified proof {proof}"
    let main := [``Body.unit_berry_esseen, ``Body.uniform_berry_esseen,
      ``Body.uniform_berry_esseen_realization].contains n
    let bin := [``Body.binomial_sample, ``Body.binomial_realization, ``Body.corollary1_2].contains n
    if bin then
      for dep in registered do
        unless signature.contains dep == binRefs.contains dep do
          throwError "Unexpected binomial premise status for {dep}"
      for dep in [``Body.poissonLaw_isPoisson, ``Body.mix_joint, ``Body.wet_hulls,
          ``Body.wet_grid, ``Body.wet_bound, ``Body.hull_rate, ``Body.binomial_moments,
          ``Transfer.kolmogorov, ``Transfer.wasserstein, ``Body.binomial_rescale] do
        unless visited.contains dep do throwError "{n} missing {dep}"
    if main then
      for dep in registered do
        unless signature.contains dep == finalInputs.contains dep do
          throwError "Unexpected Poisson premise status for {dep}"
    if (bin || main) && visited.contains ``Body.section9 then throwError "Unexpected Section 9 proof"
    if n == ``Body.section9 then
      for proof in [``Body.section9, ``Body.mean_upper, ``Body.mean_lower,
          ``Body.polygon_variance, ``Body.shield, ``Body.TestData.lower, ``Body.Bump.gain,
          ``Body.Bump.vertices_gain, ``Body.Bump.area_gain, ``Body.variance_lower] do
        unless visited.contains proof do throwError "{n} missing {proof}"
    if main || n == ``Pardon.lemma2_1_verified || n == ``Body.lemma3_1 then
      for proof in [``Pardon.depth136, ``CapDepth.compare_depths] do
        unless visited.contains proof do throwError "{n} missing {proof}"
      for dep in visited.toList do
        if (`PoissonPolygons.Pardon.Extra).isPrefixOf dep || dep == ``Pardon.lemma21_depth_direct then
          throwError "{n} still uses {dep}"
    logInfo m!"{n} reaches {used.length} registered interfaces"
  check ``Pardon.Sweep.AreaScale.quarter []
  check ``Pardon.Sweep.AreaScale.quarter_iff []
  check ``Pardon.Sweep.AreaScale.chord_midpoint []
  check ``Pardon.Sweep.AreaScale.semicircle []
  check ``Pardon.Sweep.AreaScale.bisectors []
  check ``Pardon.Sweep.AreaScale.longer []
  check ``Pardon.Sweep.Example.original_set []
  check ``Pardon.Sweep.Example.original_large []
  check ``Pardon.Sweep.Example.original_asymmetry []
  check ``Pardon.Sweep.Example.original_cap []
  check ``Pardon.Sweep.Example.original_overlap []
  check ``Pardon.Sweep.Example.original_length []
  check ``Pardon.Sweep.Example.original_mass []
  check ``Pardon.Sweep.Example.half_optimal_large []
  check ``Body.mean_upper []
  check ``Body.mean_lower []
  check ``Body.polygon_variance []
  check ``Body.section9 [``Pardon.Section9]
  check ``Pardon.standardPosition []
  check ``Pardon.lemma36 []
  check ``Pardon.lemma37 []
  check ``CapDepth.compare_depths []
  check ``CapDepth.euclidean []
  check ``Pardon.depth136 []
  check ``Pardon.lemma21_depth_direct []
  check ``Pardon.Sweep.central_quarter []
  check ``Pardon.Sweep.central_half []
  check ``Pardon.Sweep.quarter_optimal []
  check ``Pardon.Sweep.half_optimal []
  check ``Pardon.Sweep.quarter_mass []
  check ``Pardon.Sweep.half_lower []
  check ``Pardon.equation52 []
  check ``Pardon.lemma2_1_verified []
  check ``Body.division_exists_verified []
  check ``Body.angular_estimates_verified []
  check ``Body.cyclic_mass_verified []
  check ``Pardon.lemma73 []
  check ``Pardon.lemma74 []
  check ``Body.lemma2_2_verified []
  check ``Body.lemma3_2_verified []
  check ``Body.weights_for_divisions_verified []
  check ``Body.lemma3_2_max_verified []
  check ``Body.lemma3_1 []
  check ``Body.proposition3_3_verified [``TY.Theorem21Remark22]
  check ``Body.uniform_wasserstein_realization [``Pardon.Section9, ``TY.Wasserstein21Remark22]
  check ``Body.remark4_1_poisson (finalInputs ++ [``TY.Wasserstein21Remark22])
  check ``Body.unit_berry_esseen finalInputs
  check ``Body.uniform_berry_esseen finalInputs
  check ``Body.uniform_berry_esseen_realization finalInputs

  check ``Body.mecke []
  check ``Body.missed_antitone []
  check ``Body.cloud_law []
  check ``Body.cloud_pts []
  check ``Body.real_poisson []
  check ``Body.wet_area []
  check ``Body.wet_bad_log []
  check ``Body.wet_hulls [``Pardon.Equation39]
  check ``Body.hull_rate [``Pardon.Equation14, ``Pardon.Section9Full, ``Pardon.Equation39]
  check ``Body.binomial_sample binReach
  check ``Body.binomial_realization binReach
  check ``Body.corollary1_2 binReach
  check ``Body.poisson_optimal poissonReach
  check ``Body.binomial_optimal binReach
  check ``Body.poisson_extrema (poissonReach ++ [``Pardon.Equation14Sharp])
  check ``Body.binomial_extrema (binReach ++ [``Pardon.Equation14Sharp])
  check ``Body.IsUnitPoisson.depth_process []
  check ``Body.IsUnitPoisson.after_process []
  check ``Body.IsUnitPoisson.first_depth []
  check ``Body.IsUnitPoisson.post_first []
  check ``Body.Growth.intermediate binReach
  check ``Body.Growth.prescribed binReach
  check ``Body.Growth.oscillating binReach
  check ``Pardon.single_map []
  check ``Pardon.single_compact []
  check ``Body.convention_robust []
  check ``Body.poisson_dry []
  check ``Transfer.standardized_pair []
  check ``Body.Growth.deficit_area_rates binReach
