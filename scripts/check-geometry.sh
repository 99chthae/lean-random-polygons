#!/bin/bash
# Compile in dependency order and inspect all project declarations with full proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_NUM_THREADS=1
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$paths"
dir=PoissonPolygons/Preliminaries
mkdir -p "$build/$dir"
for name in CapIntegration MovingCaps AffineMeasure ArcMass Chord HalfOverlap Pardon Depth Reflection Invariance Overlap Rotation Adjacent Weights AngularBounds Partition WeightAssembly Angular Kernel ShortArc Support VisibleBase Polygon Sides Rows FiveDefs Visible SideTurns Endpoint LocalCount Five LocalArea SideBijection FiveUniform SideSegment Degenerate SideMeasure Configurations Differences Domain Reduction SideUnique FullHull Functionals Insertion Restricted NormalBound Counting PoissonLaw TrauthweinYukich Gamma Unmarked SimplePoisson NormalPoisson LocalCap ProjectionCone LocalEnvelope LocalInsertion Pointwise CountFamily ProjectionAE FirstLaw TruncatedTail Fourth LpFourth LocalMoment TotalLaw Moments Factorial TupleTransfer GeneralPosition LocalIndicators Comparison MainUnit Scaling ScalingLaw MainScaling Strip StripLaw MovingStrip MovingLaw ArrivalZero ArrivalPositive Arrival Normalized; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
mkdir -p "$build/PardonAudit"
for name in Counterexample TriangleArea TriangleChord Samples Packing Through Decay Repair TriangleMass NormalizeTriangle NormalizeFrame Normalize EndpointAngles EndpointCaps Endpoint DyadicAngles DyadicBands Dyadic LiftBase LiftAngle LiftArc LiftChord LiftIntegral Transport Intersection StandardWidth Standard GrowthSlice GrowthArea GrowthClosure Growth ExtraDisk Extra SweepWedge SweepDifference SweepLocal SweepClosure SweepMass Sweep CapFrame CapScale CapControl CapComparison CapEuclidean CapPlanar Sector SharpDisk Sharp Equality Consequences Subdivision NoReturn ConcurAdd RigidSector RigidCross RigidGlue Rigid ConcurrentTriangle ConcurrentLocal ConcurrentMidpoint Concurrent SemiBase SemiCircle AreaScaleFrame AreaScale CapEquality ExampleBody ExampleCaps ExampleAsymmetry Example ExampleOriginal; do
  echo "Building $name"
  lean -j1 -o "$build/PardonAudit/$name.olean" "PardonAudit/$name.lean"
  echo "import PardonAudit.$name" >>"$build/modules"
done
for name in MeanUpper MeanLowerPacking MeanLowerEvent MeanLowerSum MeanLower VariancePacking VarianceTests VarianceLower SectionTransportLaw SectionTransport IndepAtoms IndepKeep TestData TestMean TestProb TestKeep TestLower ShieldSigns ShieldFrame ShieldBalls Shield BumpTurn BumpArea BumpVertices BumpGain BumpFamily SectionNine; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
lean -j1 -o "$build/$dir/Main.olean" "$dir/Main.lean"
echo "import PoissonPolygons.Preliminaries.Main" >>"$build/modules"
lean -j1 -o "$build/$dir/Realization.olean" "$dir/Realization.lean"
echo "import PoissonPolygons.Preliminaries.Realization" >>"$build/modules"
for name in WassTY WassCubic WassGamma WassPoisson WassEstimate WassUnit WassMain WassJoint; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
for name in TransferMoment TransferW TransferWBound TransferGaussian TransferScale TransferK BinLaw BinDraw BinSplit CountTV BinThin BinJoint BinDry BinResidual BinMix BinCoupling BinHull BinCDF BinTransfer MixGenerate MixSingle MixMass MixJoint MixPoisson RatePowers RateMoments RateRelative RateLog RateTransfer RateFinal RatePoisson RateScaled RateDraw RateComparison RateAssembly RateRescale RateHull RateJoint RateBin Wet WetGrid WetProb WetLaw WetArea WetBound HullBound; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
for name in Binomial Sample SampleLaw BinRealization IntroAtoms IntroRates IntroOptimal; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
for name in BinSample Efron EfronCount EfronMean EfronMono EfronPoisson ExtremalShape ExtremalFixed ExtremalBounds ExtremalTransfer ExtremalOrder ExtremalRates ExtremalModels; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
for name in GrowthIntroRing GrowthIntroJoint GrowthIntroLikelihood GrowthIntroSandwich GrowthIntroMecke GrowthIntroOrder GrowthIntroProfile GrowthIntroScale GrowthIntroTransfer GrowthIntroRates GrowthIntro; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
for name in DepthProcess DepthProcessFixed DepthProcessGrid DepthProcessLaw; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
for name in SingleCapFrame SingleCapChord SingleCapMap SingleCap; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
for name in GrowthIntroDeficit GrowthIntroConcavity GrowthIntroStable GrowthIntroRealization GrowthIntroEfron Convention ConventionPoisson ConventionBound PairDistances ConditionTilt ConditionDry ConditionPoisson; do
  echo "Building $name"
  lean -j1 -o "$build/$dir/$name.olean" "$dir/$name.lean"
  echo "import PoissonPolygons.Preliminaries.$name" >>"$build/modules"
done
lean -j1 -o "$build/PoissonPolygons.olean" PoissonPolygons.lean
lean -j1 scripts/CheckCap.lean
lean -j1 scripts/CheckMain.lean
lean -j1 scripts/CheckDependencies.lean
cat "$build/modules" scripts/GeometryAudit.txt | POLYGON_GRAPH="$build/ProofGraph.tsv" lean -j1 --stdin
python3 scripts/check-graph.py "$build/ProofGraph.tsv"
cmp docs/PoissonPolygons/ProofGraph.tsv "$build/ProofGraph.tsv"
lean -j1 scripts/Export.lean >"$build/Statements.txt"
cmp docs/PoissonPolygons/Statements.txt "$build/Statements.txt"
echo "Verified statements, proof graph and model inputs"
