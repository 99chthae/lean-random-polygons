import PoissonPolygons.Preliminaries.ConventionBound
import PoissonPolygons.Preliminaries.GrowthIntroEfron
import PoissonPolygons.Preliminaries.SingleCap
import PoissonPolygons.Preliminaries.DepthProcessLaw
import PoissonPolygons.Preliminaries.PairDistances
import PoissonPolygons.Preliminaries.ConditionPoisson
import PoissonPolygons.Preliminaries.GrowthIntro
import PoissonPolygons.Preliminaries.ExtremalModels
import PoissonPolygons.Preliminaries.BinSample
import PoissonPolygons.Preliminaries.WassJoint
import PoissonPolygons.Preliminaries.SectionNine
import PardonAudit.CapEquality
import PardonAudit.ExampleOriginal
import PardonAudit.Equality
import PardonAudit.Extra
import PardonAudit.Sharp
import PardonAudit.Standard
import PardonAudit.Growth
import PoissonPolygons.Preliminaries.Realization
import PardonAudit.TriangleMass
set_option pp.proofs true
set_option pp.fullNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
run_cmd IO.println "\nI. FINAL THEOREMS AND COMPANION RESULTS\n"
#check PoissonPolygons.Body.uniform_berry_esseen_realization
#check PoissonPolygons.Body.uniform_berry_esseen
#check PoissonPolygons.Body.unit_berry_esseen
#check PoissonPolygons.Body.lemma3_1
#check PoissonPolygons.Body.proposition3_3_verified
#check PoissonPolygons.Pardon.lemma73
#check PoissonPolygons.Pardon.lemma74
#check PoissonPolygons.Pardon.lemma74_of_lemma73
#check PoissonPolygons.Pardon.TriangleAudit.counterexample
#check PoissonPolygons.Pardon.standardPosition
#check PoissonPolygons.Pardon.lemma36
#check PoissonPolygons.Pardon.lemma37
#check PoissonPolygons.Pardon.lemma21_depth_direct
#check PoissonPolygons.Pardon.Sweep.quarter_mass
#check PoissonPolygons.Pardon.Sweep.half_lower
#check PoissonPolygons.Pardon.equation52
#check PoissonPolygons.Pardon.lemma2_1_verified
#check PoissonPolygons.CapDepth.compare_depths
#check PoissonPolygons.CapDepth.euclidean
#check PoissonPolygons.CapDepth.factor_two
#check PoissonPolygons.CapDepth.factor_lt
#check PoissonPolygons.Pardon.half_depth
#check PoissonPolygons.Pardon.depth136
#check PoissonPolygons.Pardon.Sweep.disk_quarter
#check PoissonPolygons.Pardon.Sweep.disk_half
#check PoissonPolygons.Pardon.Sweep.quarter_optimal
#check PoissonPolygons.Pardon.Sweep.half_optimal
#check PoissonPolygons.Pardon.Sweep.central_quarter
#check PoissonPolygons.Pardon.Sweep.central_half
#check PoissonPolygons.Pardon.Sweep.AreaScale.quarter
#check PoissonPolygons.Pardon.Sweep.AreaScale.quarter_iff
#check PoissonPolygons.Pardon.Sweep.AreaScale.chord_midpoint
#check PoissonPolygons.Pardon.Sweep.AreaScale.semicircle
#check PoissonPolygons.Pardon.Sweep.AreaScale.bisectors
#check PoissonPolygons.Pardon.Sweep.AreaScale.longer
#check PoissonPolygons.Pardon.Sweep.Example.original_set
#check PoissonPolygons.Pardon.Sweep.Example.original_large
#check PoissonPolygons.Pardon.Sweep.Example.original_asymmetry
#check PoissonPolygons.Pardon.Sweep.Example.original_cap
#check PoissonPolygons.Pardon.Sweep.Example.original_overlap
#check PoissonPolygons.Pardon.Sweep.Example.original_length
#check PoissonPolygons.Pardon.Sweep.Example.original_mass
#check PoissonPolygons.Pardon.Sweep.Example.half_optimal_large
#check PoissonPolygons.Body.mean_upper
#check PoissonPolygons.Body.mean_lower
#check PoissonPolygons.Body.polygon_variance
#check PoissonPolygons.Body.section9
#check PoissonPolygons.Body.remark4_1_poisson
#check PoissonPolygons.Body.binomial_sample
#check PoissonPolygons.Body.corollary1_2
#check PoissonPolygons.Body.binomial_realization
#check PoissonPolygons.Body.poisson_optimal
#check PoissonPolygons.Body.binomial_optimal
#check PoissonPolygons.Body.intro_moments
#check PoissonPolygons.Body.poisson_shape
#check PoissonPolygons.Body.binomial_shape
#check PoissonPolygons.Body.poisson_extrema
#check PoissonPolygons.Body.binomial_extrema
#check PoissonPolygons.Body.Growth.prescribed
#check PoissonPolygons.Body.Growth.intermediate
#check PoissonPolygons.Body.Growth.oscillating
#check PoissonPolygons.Body.real_poisson
#check PoissonPolygons.Body.cloud_pts
#check PoissonPolygons.Body.mecke
#check PoissonPolygons.Body.missed_antitone
#check PoissonPolygons.Pardon.single_compact
#check PoissonPolygons.Body.IsUnitPoisson.depth_process
#check PoissonPolygons.Body.IsUnitPoisson.post_first
#check PoissonPolygons.Body.convention_robust
#check PoissonPolygons.Body.poisson_dry
#check PoissonPolygons.Transfer.standardized_pair
#check PoissonPolygons.Body.Growth.deficit_area_rates
run_cmd IO.println "\nII. EXPLICIT INPUTS (FIRST TWO FOR THE POISSON THEOREM)\n"
run_cmd IO.println "\n1. PoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Pardon.Section9
run_cmd IO.println "\n2. PoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.Theorem21Remark22
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Pardon.Section9Full
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Pardon.Equation14
run_cmd IO.println "\nPoissonPolygons.Preliminaries.RateComparison\n"
#print PoissonPolygons.Pardon.Moment2012
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CountTV\n"
#print PoissonPolygons.Pardon.Equation39
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ExtremalShape\n"
#print PoissonPolygons.Pardon.Equation14Sharp
run_cmd IO.println "\nIII. PROJECT DEFINITIONS IN THE STATEMENTS AND HYPOTHESES\n"
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Body
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Partition\n"
#print PoissonPolygons.Body.Division
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Restricted\n"
#print PoissonPolygons.Body.Division.A
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Partition\n"
#print PoissonPolygons.Body.Division.I
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Restricted\n"
#print PoissonPolygons.Body.Division.N
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Partition\n"
#print PoissonPolygons.Body.Division.a
run_cmd IO.println "\nPoissonPolygons.Preliminaries.LocalArea\n"
#print PoissonPolygons.Body.Division.area
run_cmd IO.println "\nPoissonPolygons.Preliminaries.FullHull\n"
#print PoissonPolygons.Body.Division.localArea
run_cmd IO.println "\nPoissonPolygons.Preliminaries.LocalCount\n"
#print PoissonPolygons.Body.Division.localCount
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Partition\n"
#print PoissonPolygons.Body.Division.m
run_cmd IO.println "\nPoissonPolygons.Preliminaries.LocalArea\n"
#print PoissonPolygons.Body.Division.piece
run_cmd IO.println "\nPoissonPolygons.Preliminaries.LocalArea\n"
#print PoissonPolygons.Body.Division.sector
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Domain\n"
#print PoissonPolygons.Body.FirstBounds
run_cmd IO.println "\nPoissonPolygons.Preliminaries.SimplePoisson\n"
#print PoissonPolygons.Body.IsUnitPoisson
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Domain\n"
#print PoissonPolygons.Body.SecondBounds
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Restricted\n"
#print PoissonPolygons.Body.States
run_cmd IO.println "\nPoissonPolygons.Preliminaries.MainUnit\n"
#print PoissonPolygons.Body.UnitRate
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Body.V
run_cmd IO.println "\nPoissonPolygons.Preliminaries.AffineMeasure\n"
#print PoissonPolygons.Body.angleMeasureSpace
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Body.areaMissed
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Body.cap
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Body.carrier
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Counting\n"
#print PoissonPolygons.Body.counting
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Body.cut
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Body.depth
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Restricted\n"
#print PoissonPolygons.Body.insertAt
run_cmd IO.println "\nPoissonPolygons.Preliminaries.FullHull\n"
#print PoissonPolygons.Body.missed
run_cmd IO.println "\nPoissonPolygons.Preliminaries.AffineMeasure\n"
#print PoissonPolygons.Body.oneArea
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Body.tailArea
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Body.vertices
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Weights\n"
#print PoissonPolygons.Body.weight
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Configurations\n"
#print PoissonPolygons.Config
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Insertion\n"
#print PoissonPolygons.Config.addPoint
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Configurations\n"
#print PoissonPolygons.Config.count
run_cmd IO.println "\nPoissonPolygons.Preliminaries.FullHull\n"
#print PoissonPolygons.Config.full
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Configurations\n"
#print PoissonPolygons.Config.hull
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Configurations\n"
#print PoissonPolygons.Config.inhabitedSet
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Configurations\n"
#print PoissonPolygons.Config.instMeasurableSpace
run_cmd IO.println "\nPoissonPolygons.Preliminaries.FullHull\n"
#print PoissonPolygons.Config.polygon
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Configurations\n"
#print PoissonPolygons.Config.pts
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Insertion\n"
#print PoissonPolygons.Config.supported
run_cmd IO.println "\nPoissonPolygons.Preliminaries.PoissonLaw\n"
#print PoissonPolygons.IndependentCounts
run_cmd IO.println "\nPoissonPolygons.Preliminaries.PoissonLaw\n"
#print PoissonPolygons.IsCounting
run_cmd IO.println "\nPoissonPolygons.Preliminaries.PoissonLaw\n"
#print PoissonPolygons.IsPoisson
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Pardon\n"
#print PoissonPolygons.Pardon.A
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Adjacent\n"
#print PoissonPolygons.Pardon.Adjacent
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.BoundedConvex
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.C
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.Carries
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.H
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.Half
run_cmd IO.println "\nPardonAudit.Repair\n"
#print PoissonPolygons.Pardon.Lemma73
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Rotation\n"
#print PoissonPolygons.Pardon.Lemma74
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Pardon.PolygonProcess
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.Transform
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Rotation\n"
#print PoissonPolygons.Pardon.arcSet
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Pardon\n"
#print PoissonPolygons.Pardon.areaAt
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Pardon\n"
#print PoissonPolygons.Pardon.chordLength
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.depthAt
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.f
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.firstDir
run_cmd IO.println "\nPardonAudit.Samples\n"
#print PoissonPolygons.Pardon.massTo
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.one
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.outward
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Pardon.polygonA
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Comparison\n"
#print PoissonPolygons.Pardon.polygonN
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.secondDir
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Rotation\n"
#print PoissonPolygons.Pardon.tangentMeasure
run_cmd IO.println "\nPardonAudit.Repair\n"
#print PoissonPolygons.Pardon.unitSet
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.width
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.Plane
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Polygon\n"
#print PoissonPolygons.Polygon
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Endpoint\n"
#print PoissonPolygons.Polygon.arcs
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Polygon\n"
#print PoissonPolygons.Polygon.carrier
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Endpoint\n"
#print PoissonPolygons.Polygon.exterior
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Polygon\n"
#print PoissonPolygons.Polygon.gen
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Endpoint\n"
#print PoissonPolygons.Polygon.initial
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Polygon\n"
#print PoissonPolygons.Shape
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Sides\n"
#print PoissonPolygons.SideNormal
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.D
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.D₂
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.firstMoment
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.kNumerator
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.secondFourth
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.wasserstein
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.γ₀
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.γ₁
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.γ₂
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.γ₃
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.γ₄
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.γ₅
run_cmd IO.println "\nPoissonPolygons.Preliminaries.TrauthweinYukich\n"
#print PoissonPolygons.TY.γ₆
run_cmd IO.println "\nPoissonPolygons.Preliminaries.VisibleBase\n"
#print PoissonPolygons.Visible
run_cmd IO.println "\nPoissonPolygons.Preliminaries.VisibleBase\n"
#print PoissonPolygons.VisibleArc
run_cmd IO.println "\nPoissonPolygons.Preliminaries.FullHull\n"
#print PoissonPolygons.asPolygon
run_cmd IO.println "\nPoissonPolygons.Preliminaries.NormalBound\n"
#print PoissonPolygons.centered
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Differences\n"
#print PoissonPolygons.delta
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Differences\n"
#print PoissonPolygons.delta₂
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.normal
run_cmd IO.println "\nPoissonPolygons.Preliminaries.NormalBound\n"
#print PoissonPolygons.normalDistance
run_cmd IO.println "\nPoissonPolygons.Preliminaries.CapIntegration\n"
#print PoissonPolygons.proj
run_cmd IO.println "\nPoissonPolygons.Preliminaries.NormalBound\n"
#print PoissonPolygons.standardized
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Support\n"
#print PoissonPolygons.support
run_cmd IO.println "\nPoissonPolygons.Preliminaries.LocalCount\n"
#print PoissonPolygons.vertexCount
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.Lemma36
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.Lemma37
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Depth\n"
#print PoissonPolygons.Pardon.StandardPosition
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Adjacent\n"
#print PoissonPolygons.Pardon.Equation52
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ProjectionCone\n"
#print PoissonPolygons.DepthComparison
run_cmd IO.println "\nPardonAudit.Sweep\n"
#print PoissonPolygons.Pardon.Sweep.capOne
run_cmd IO.println "\nPardonAudit.CapScale\n"
#print PoissonPolygons.CapDepth.root
run_cmd IO.println "\nPardonAudit.CapScale\n"
#print PoissonPolygons.CapDepth.factor
run_cmd IO.println "\nPardonAudit.CapComparison\n"
#print PoissonPolygons.CapDepth.cap
run_cmd IO.println "\nPardonAudit.CapComparison\n"
#print PoissonPolygons.CapDepth.depth
run_cmd IO.println "\nPardonAudit.SharpDisk\n"
#print PoissonPolygons.Pardon.Sweep.radius
run_cmd IO.println "\nPardonAudit.SharpDisk\n"
#print PoissonPolygons.Pardon.Sweep.disk
run_cmd IO.println "\nPardonAudit.AreaScale\n"
#print PoissonPolygons.Pardon.Sweep.AreaScale.mass
run_cmd IO.println "\nPardonAudit.ExampleBody\n"
#print PoissonPolygons.Pardon.Sweep.Example.apex
run_cmd IO.println "\nPardonAudit.ExampleBody\n"
#print PoissonPolygons.Pardon.Sweep.Example.body
run_cmd IO.println "\nPardonAudit.ExampleOriginal\n"
#print PoissonPolygons.Pardon.Sweep.Example.original
run_cmd IO.println "\nPardonAudit.ExampleOriginal\n"
#print PoissonPolygons.Pardon.Sweep.Example.target
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinLaw\n"
#print PoissonPolygons.Body.blank
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinLaw\n"
#print PoissonPolygons.Body.draw
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinLaw\n"
#print PoissonPolygons.Body.repeatDraw
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinLaw\n"
#print PoissonPolygons.Body.iidLaw
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinLaw\n"
#print PoissonPolygons.Body.binLaw
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinLaw\n"
#print PoissonPolygons.Body.poissonLaw
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinSplit\n"
#print PoissonPolygons.Body.binMass
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinThin\n"
#print PoissonPolygons.Body.poiMix
run_cmd IO.println "\nPoissonPolygons.Preliminaries.RateDraw\n"
#print PoissonPolygons.Body.uniformDraw
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Sample\n"
#print PoissonPolygons.Body.sample
run_cmd IO.println "\nPoissonPolygons.Preliminaries.SampleLaw\n"
#print PoissonPolygons.Body.cloud
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Scaling\n"
#print PoissonPolygons.Body.dilate
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ExtremalShape\n"
#print PoissonPolygons.Pardon.Curved
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ExtremalShape\n"
#print PoissonPolygons.Pardon.Polygonal
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ExtremalBounds\n"
#print PoissonPolygons.Body.vertexError
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ExtremalBounds\n"
#print PoissonPolygons.Body.vertexRange
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ExtremalOrder\n"
#print PoissonPolygons.Body.shapeScale
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ExtremalOrder\n"
#print PoissonPolygons.Body.shapeEstimates
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroOrder\n"
#print PoissonPolygons.Body.Growth.Comparable
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroOrder\n"
#print PoissonPolygons.Body.Growth.Exponent
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroProfile\n"
#print PoissonPolygons.Body.Growth.profile
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroRates\n"
#print PoissonPolygons.Body.Growth.distance
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroRates\n"
#print PoissonPolygons.Body.Growth.Rates
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroScale\n"
#print PoissonPolygons.Body.Growth.mean
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroScale\n"
#print PoissonPolygons.Body.Growth.bin
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroScale\n"
#print PoissonPolygons.Body.Growth.binMean
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroTransfer\n"
#print PoissonPolygons.Body.Growth.Stable
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroDeficit\n"
#print PoissonPolygons.Body.Growth.tube
run_cmd IO.println "\nPoissonPolygons.Preliminaries.GrowthIntroStable\n"
#print PoissonPolygons.Body.Growth.growth
run_cmd IO.println "\nPoissonPolygons.Preliminaries.DepthProcess\n"
#print PoissonPolygons.Body.depthProcess
run_cmd IO.println "\nPoissonPolygons.Preliminaries.DepthProcess\n"
#print PoissonPolygons.Body.afterDepth
run_cmd IO.println "\nPoissonPolygons.Preliminaries.IndepAtoms\n"
#print PoissonPolygons.Body.keep
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Strip\n"
#print PoissonPolygons.Body.Strip.R
run_cmd IO.println "\nPoissonPolygons.Preliminaries.LocalCap\n"
#print PoissonPolygons.Config.minDepth
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Wet\n"
#print PoissonPolygons.Body.wet
run_cmd IO.println "\nPoissonPolygons.Preliminaries.WetLaw\n"
#print PoissonPolygons.Body.wetLevel
run_cmd IO.println "\nPoissonPolygons.Preliminaries.BinHull\n"
#print PoissonPolygons.Body.stateHull
run_cmd IO.println "\nPoissonPolygons.Preliminaries.ConditionDry\n"
#print PoissonPolygons.Body.missesDry
run_cmd IO.println "\nPoissonPolygons.Preliminaries.PairDistances\n"
#print PoissonPolygons.Transfer.dW
run_cmd IO.println "\nPoissonPolygons.Preliminaries.PairDistances\n"
#print PoissonPolygons.Transfer.dK
run_cmd IO.println "\nPoissonPolygons.Preliminaries.Normalized\n"
#print PoissonPolygons.Pardon.normalized
