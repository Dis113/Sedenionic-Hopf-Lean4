#!/usr/bin/env bash
# Run after installing the pinned toolchain and fetching the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."

lean --version | tee toolchain.log
git rev-parse HEAD | tee source-commit.log
git status --short | tee source-status.log
git -C .lake/packages/mathlib rev-parse HEAD | tee mathlib-revision.log
sha256sum SedenionicHopf/*.lean SedenionicHopf.lean CoreAudit.lean Audit*.lean \
  lakefile.toml lean-toolchain lake-manifest.json scripts/*.py scripts/*.sh \
  scripts/rational_width/generate.py scripts/rational_width/width.cpp > source-hashes.log
python3 scripts/check_multiplication_gram.py | tee independent-gram.log
# Stage the project modules so memory-heavy Mathlib imports do not compete.
# The final default-target build is still mandatory and covers new root imports.
modules=(Octonion Core Completion Witness MatrixWitness MatrixBridge QuantumSupport
  FiniteMeasurements Fibers ImageEquations DirectionalKernel JacobianRank
  FiberPlanes WitnessKernels DensityUniqueness DensityFaces
  DensityGeometry DensityCompression KernelEmbedding SupportedDensity DensityExposed
  DensityFaceDimensions AnalyticDerivative SubspaceSphere AntipodalQuotient
  FiberTopology FiberObservation FiberProjective CriticalLocus
  ExponentialKernel FourierPositive FourierProjector FourierScaling ProjectiveProjector
  FourierTransfer BallAverages BallOverlap KernelBallIntegral GaussianFourierTest
  GaussianSchwartz GaussianFourierCertificate GaussianOverlap LocalFourierObstruction
  ComplexStructure GaussianLinearSource ParsevalL1 FourierParameterIntegral
  BargmannIntegral BargmannKernel BargmannKernelBounds GaussianCorrelationConsequences
  BargmannPairIntegral BargmannSpectral BargmannLift BargmannCorrelation
  Chapter20GaussianCorrelation HolomorphicPolarization HolomorphicRadialGauge
  ComplexHarmonic HolomorphicGauge FubiniStudyPotential LaplacianCalculus
  FubiniStudyMetric DirectionalFubiniStudy ProjectiveHolomorphic
  ControlledHolomorphicGauge CauchyProjection CauchyProjectionError
  Chapter20HolomorphicGauge CauchyInteriorError CauchyParameter CauchyPolydisk
  CauchyPolydiskAnalytic WirtingerCovector MixedComplexHessian EuclideanWirtinger
  ProjectedCovector ControlledCovectorGauge FubiniStudyHessian HermitianTraceBound
  Chapter20CauchyGauge Chapter20PointwiseGauge ExponentialAbsorption
  Chapter20ExponentialGauge MetricWitness
  MultiplicationGram Sharpness Gaps PairPolynomial SpectralBlocks MatrixSpectra
  CriticalGap TripleNormalForm
  UniformProjectiveChart UniformProjectiveDifferential UniformProjectiveLocal
  UniformProjectiveRadius AnalyticMetricDeficitBasic AnalyticMetricDeficitPolarization
  CauchyBoundaryOperator CauchyPolydiskPowerSeries FiniteDimensionalHolomorphic
  AnalyticMetricDeficitChart PolynomialMeanBound AnalyticTaylorBound
  AnalyticMetricDeficitTaylor ProjectiveMetric ProjectiveDeficitTaylor
  PolynomialMeanBall PolynomialMeanDecay Chapter20MeanGeometry Chapter20MeanDeficit
  SmoothProjectiveFrame GlobalProjectiveFrame DolbeaultDerivative DolbeaultCalculus
  DolbeaultDirections DolbeaultMaps DolbeaultCoordinates GlobalProjectiveLiftTransport
  DolbeaultFiniteElimination CompactParameterIntegral CompactDolbeaultIntegral
  CauchyGreenKernel CauchyGreenFTC CauchyGreenRegularity CauchyGreenInverse
  CauchyGreenParameter DolbeaultCoordinatePrimitive DolbeaultPolydisk
  DolbeaultFrameForm GlobalProjectiveLiftSpace GlobalProjectiveLift Chapter20NearlyFlatLift
  BargmannMatrixMass MatrixMassSpectrum IntegratedMatrixOverlap BargmannWindowMass Chapter20MatrixMass
  IntegralEvaluationPoint PolynomialEvaluationPoint PolynomialCenterBound ExactMeanBall
  Chapter20ExactDeficit Chapter20ExactLift
  RectangleMaximum PolarizationLine GrowingPolarization PolarizationScale
  Chapter20Polarization ProjectiveTranslation ProjectiveCapacity CapacityMonotone
  CapacityAllDimensions CapacityRate FourierMargin FourierSeparation FourierTestMargin
  BallFourierBridge Chapter20LocalGap Chapter20FourierTransfer Chapter20CapacityBounds
  SharpRateReduction
  BallDerivative PeriodicPotential PeriodicCapacity
  EllipticThetaSections EllipticPeriods HexagonalShell HexagonalTail
  HexagonalNormalization HexagonalMoments HexagonalEnergy EllipticThetaFourier
  EllipticThetaMetric Chapter20Hexagonal
  PolarizedMultiplier PolarizedGaussian PolarizedSpan PolarizedKernel
  PolarizedTrace PolarizedCell LogDiagonalBound PolarizedDiagonal
  PolarizedDecomposition SignedCosineSeries PolarizedEstimates PolarizedRate
  PolarizedReproduction PolarizedUnfolding PolarizedHolomorphic PolarizedSections
  Chapter20Lattice PolarizedCompetitors
  PolarizedCoordinates PolarizedE8Data PolarizedE8Basis PolarizedE8
  PolarizedLeechData PolarizedLeechBasis PolarizedGolay PolarizedLeechGram
  PolarizedLeechMinimum Chapter20SpecialLattices
  Chapter20SharpRates
  LocalProjectiveLift MetricDiscrepancy LocalMetricInput LocalMetricGauge
  LocalMetricChart LocalMetricTaylor LocalMetricPeak MetricDoubling
  RadialMean RadialTrace LocalEnergyMean LocalEnergyMonotone
  LocalMetricBound LocalMetricInterpolation LocalMetricScale Chapter20LocalReduction
  WindowAveraging WindowVolumeRatio GaussianWindowNorms GaussianWindowCenter
  Chapter20WindowLift GaussianCutoff BargmannLocalMean BargmannApproximation
  BargmannInput BargmannEntire BargmannLinearization WindowDecay Chapter20Localization
  GaussianWindowFourier GaussianWindowFourierTilt GaussianCorrection
  GaussianCorrectionConvolution GaussianCorrectionMass GaussianDensityDifference
  GaussianLowMass GaussianLowDecay Chapter20LowFrequency
  ShellMatrixScalar ShellMatrixFubini ShellMatrixTest
  ShellScalarMultiplier ShellScalarComparison ShellScalarWindow
  ShellSplit ShellRadial ShellScales ShellExpansion
  ShellCorrection ShellTestedMass ShellCost Chapter20Shell
  SlopeTaylor SlopeMultiplier SlopeIntegral
  Chapter20SlopeEnergy Chapter20CenteredEnergy
  WindowNorm WindowMatrix WindowSymbol WindowDerivatives
  WindowPhysical WindowStep WindowIteration WindowCommutator
  WindowTail WindowBand WindowTailBound Chapter20WindowDerivative
  WindowSlopeAlgebra Chapter20LocalSlope QuadraticBall QuadraticAverage Chapter20Slope
  KissingBoxes KissingSlope LatticeShift LatticeKissing
  TriangularShell E8ShellCount E8Shell Chapter20QuadraticLower Chapter20LeechLower
  ConcentrationAlgebra ConcentrationMultiplier ConcentrationDensity
  ConcentrationIntegral ConcentrationLower ConcentrationUpper ConcentrationBand
  Chapter20Concentration Chapter20ConcentrationExamples
  LeechWords LeechCoordinates LeechOctads LeechEven LeechOdd LeechShell
  QuadraticRemainder QuadraticTail QuadraticDirectional
  QuadraticMatrix QuadraticModes QuadraticModeCost
  QuadraticPadding QuadraticUpper Chapter20Quadratic
  MeanNorm MeanAlgebra MeanKernel MeanCutoff MeanSymbol
  MeanPhysical MeanCenter MeanShell MeanMultiplier MeanFrequency
  MeanStep MeanIteration MeanRemainder Chapter20MeanWindow MeanEnvelope Chapter20FirstMoment
  PatchPolarization PatchVectors PatchMatrix PatchScale PatchDecay
  PatchSchur PatchCover PatchRows PatchIntegral Chapter20Patch
  PatchWeight PatchAverage Chapter20WeightedCorrelation
  DualCutoff DualGaussian DualRadial DualEnvelope DualSymbol
  DualPlancherel Chapter20DualKernel DualCorrelation DualPair
  DualReconstruction Chapter20Dual MeanGaussianTerm MeanGaussianError
  MeanPairTerm MeanPairPoint MeanPairLower MeanPairUpper
  MeanScalarTransfer Chapter20Mean
  RestrictProjection RestrictSpan RestrictShift RestrictOrder
  RestrictList RestrictArc RestrictCover RestrictAverage RestrictGrid
  RestrictIntegral RestrictModulation RestrictPlane Chapter20Restriction
  RestrictGaussian RestrictGaussianAverage RestrictPhysical RestrictEnergy
  RestrictRetention RestrictTail RestrictBands RestrictInterpolation
  RestrictNormalization Chapter20Band RestrictPartition RestrictMoment
  RestrictWindow RestrictSum Chapter20Need RestrictScale
  Chapter20RestrictionTransfer
  GaussianCapture GlobalOverlap GlobalSpectrum
  Chapter20GlobalPatch Chapter20GlobalMass
  CapModulation CapPhysical CapCutoff CapSpectrum CapBand
  Chapter20LocalCap Chapter20Planar
  SliceFrames SliceRadius SliceVolume SliceCover SlicePlane SliceFubini SliceOffset
  Chapter20SliceRestriction
  SliceBands SliceRetention SliceTail SliceEnergy SlicePartition SliceMoment SliceWindow
  SliceCutoff SliceCapBand SliceGlobalSpectrum Chapter20SliceCaps
  SliceNeed SliceNormalization SliceScale SliceBand SliceSum Chapter20Slicing
  Packet PacketPacking PacketChart PacketRescale
  PacketKernelDecay PacketKernelTilt PacketKernel
  PacketTubeLine PacketTubeGeometry PacketTube PacketTubeOverlap
  PacketKernelShift PacketDyadic PacketConvolution PacketAverage
  PacketEndpoint PacketReconstruction PacketShift PacketSquare
  PacketPairScalar PacketPairGeometry PacketPairFourier PacketFourth PacketSector
  PacketMoments Chapter20Packet
  OuterProjectionFourier OuterProjectionConj OuterProjection
  OuterProjectionIntegral OuterCapModulation OuterProjectionSupport
  OuterProjectionLimit OuterProjectionGaussian OuterWindow
  OuterHeight OuterProjectionExp OuterCapWindow
  OuterCapKernel OuterCap OuterCapLine
  OuterCapIntegral OuterCapTransverse OuterCapProjection
  OuterCauchy OuterLog OuterBudget
  OuterTree OuterTreeLevels OuterTreePlancherel
  OuterTests OuterTail OuterCapPacket
  OuterTreeSector OuterTreeEnumeration OuterTreeCombine
  OuterTreeOverlap OuterTreeTransfer OuterTreeGlobal
  OuterClip OuterClipped OuterProduct
  OuterPair OuterCorrection OuterAverage
  OuterTreeScalar OuterSector Chapter20Directional
  Chapter20DampedTest
  DampCoverNet DampCoverProfile DampCover
  DampTailPacking DampTailCount DampTailBound
  DampTail DampPlateau DampGaussian
  DampWitness DampPackets DampSum
  DampSumScalar DampSumScale Chapter20DampTransfer
  DampTubes DampSharp DampSumCenter
  DampSumLocal Chapter20DampAbsolute DampNormalized
  DampBand DampUniform Chapter20Damping
  HopfPacking HopfNetBase HopfNet
  HopfDirections HopfCapChart HopfCapBand
  HopfCapProfile HopfCap HopfTailCount
  HopfTailBound HopfTail HopfTailWitness
  HopfTailCentered HopfOverlap HopfPairing
  Chapter20HopfDirections
  TubePlateau TubeGaussian Tube
  TubeScale TubeKernelRescale TubeKernelDecay
  TubeKernelTilt TubeKernel TubeKernelReconstruction
  TubePackets TubeMass TubeSumConvolution
  TubeStability TubeEndEnergy TubeEndKernelShift
  TubeEndAverage TubeEndShift TubeGeometry
  TubeCross TubeOverlap TubeSumScales
  TubeSumDyadic TubeSumSquare TubeSumSector
  TubeSum TubeEndMain TubeCentered
  Chapter20ShiftedTubes
  SphereGrid SpherePacking SphereCrossing SphereProjection
  SphereGroups SphereDamping SphereLevel SphereTree Chapter20SphereTree
  SphereWindow SphereHeight SphereLog SphereHeightContinuity
  SphereClip SphereScale SphereBudget SphereContinuity SpherePairing
  SphereIntegral SphereWeighted SphereCutoff SphereSupport
  SphereRestriction SphereBand Chapter20SphereDamping
  SphereAlong SphereTransverse SphereReproduce SphereCompare
  SpherePair SphereRemove SphereRow SphereBalance SphereAnnulus Chapter20SphereAnnulus
  SphereSumScalar SphereSum SphereTransfer Chapter20HopfDamping
  MomentNorm MomentTheta MomentCost MomentPower MomentAverage
  MomentAlgebra MomentKernel MomentStep
  MomentPhysical MomentIteration MomentRemainder MomentWindow MomentCenter
  MomentSmall MomentMiddle MomentBandNorm MomentBandOverlap
  MomentBandFourth MomentBandPair MomentBand MomentUniform
  MomentSumScalar MomentSumScale MomentTransfer MomentLocal
  MomentInverseBase MomentInverse MomentLaw MomentMinimum
  MomentLower Chapter20Moments
  LaguerreBasis LaguerreParity LaguerrePhysical LaguerreSlope
  LaguerreSpectrum RationalSign LaguerreTest RationalNodes
  PiBracket RationalWidth RationalDigits RationalCheck Chapter20Rational
  CertInput CertSnapshot CertS CertT CertScaling
  CertPoly CertFactors CertNodes CertOrigin CertDegree
  CertParity CertProductS CertProductT CertParityS CertParityT
  CertShiftCore CertShiftBlock CertShift CertMix
  CertDivide CertPositive CertAssemble CertWitness Chapter20Certificate)
: > build.log
for module in "${modules[@]}"; do
  lake build "SedenionicHopf.$module" 2>&1 | tee -a build.log
done
lake build 2>&1 | tee -a build.log
if grep -E "sorryAx|declaration uses .sorry." build.log; then
  exit 1
fi
for audit in CoreAudit.lean Audit*.lean; do
  lake env lean "$audit" 2>&1 | tee "$audit.log"
  python3 scripts/check_axioms.py --source "$audit" "$audit.log"
done
python3 scripts/check_chapter20_coverage.py
sha256sum --check source-hashes.log
