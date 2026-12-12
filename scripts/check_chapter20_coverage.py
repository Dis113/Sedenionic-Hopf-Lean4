#!/usr/bin/env python3
"""Check exact public-declaration coverage of the Chapter 20 extension.

Lean's axiom reports are checked separately by check_axioms.py. This gate
ensures that every public definition, instance, lemma and theorem in the
listed extension modules is selected exactly once by the Chapter 20 audits.
The complex structure and window types, constructors and projections are
also selected explicitly. Type abbreviations contain no separate proof
and are excluded.
"""

from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    "AuditChapter20Certificate.lean": [
        "CertInput", "CertSnapshot", "CertS", "CertT", "CertScaling",
        "CertPoly", "CertFactors", "CertNodes", "CertOrigin", "CertDegree",
        "CertParity", "CertProductS", "CertProductT", "CertParityS", "CertParityT",
        "CertShiftCore", "CertShiftBlock", "CertShift", "CertMix",
        "CertDivide", "CertPositive", "CertAssemble", "CertWitness", "Chapter20Certificate",
    ],
    "AuditChapter20Rational.lean": [
        "LaguerreBasis", "LaguerreParity", "LaguerrePhysical", "LaguerreSlope",
        "LaguerreSpectrum", "RationalSign", "LaguerreTest", "RationalNodes",
        "PiBracket", "RationalWidth", "RationalDigits", "RationalCheck", "Chapter20Rational",
    ],
    "AuditChapter20Moments.lean": [
        "MomentNorm", "MomentTheta", "MomentCost", "MomentAverage",
        "MomentPower", "MomentAlgebra", "MomentKernel", "MomentStep",
        "MomentPhysical", "MomentIteration", "MomentRemainder", "MomentWindow", "MomentCenter",
        "MomentSmall", "MomentMiddle", "MomentBandNorm", "MomentBandOverlap",
        "MomentBandFourth", "MomentBandPair", "MomentBand", "MomentUniform",
        "MomentSumScalar", "MomentSumScale", "MomentTransfer", "MomentLocal",
        "MomentInverseBase", "MomentInverse", "MomentLaw", "MomentMinimum",
        "MomentLower", "Chapter20Moments",
    ],
    "AuditChapter20HopfDamping.lean": [
        "SphereSumScalar", "SphereSum", "SphereTransfer", "Chapter20HopfDamping",
    ],
    "AuditChapter20SphereAnnulus.lean": [
        "SphereAlong", "SphereTransverse", "SphereReproduce", "SphereCompare",
        "SpherePair", "SphereRemove", "SphereRow", "SphereBalance", "SphereAnnulus", "Chapter20SphereAnnulus",
    ],
    "AuditChapter20SphereDamping.lean": [
        "SphereWindow", "SphereHeight", "SphereLog", "SphereHeightContinuity",
        "SphereClip", "SphereScale", "SphereBudget", "SphereContinuity", "SpherePairing",
        "SphereIntegral", "SphereWeighted", "SphereCutoff", "SphereSupport",
        "SphereRestriction", "SphereBand", "Chapter20SphereDamping",
    ],
    "AuditChapter20SphereTree.lean": [
        "SphereGrid", "SpherePacking", "SphereCrossing", "SphereProjection",
        "SphereGroups", "SphereDamping", "SphereLevel", "SphereTree", "Chapter20SphereTree",
    ],
    "AuditChapter20ShiftedTubes.lean": [
        "TubePlateau", "TubeGaussian", "Tube",
        "TubeScale", "TubeKernelRescale", "TubeKernelDecay",
        "TubeKernelTilt", "TubeKernel", "TubeKernelReconstruction",
        "TubePackets", "TubeMass", "TubeSumConvolution",
        "TubeStability", "TubeEndEnergy", "TubeEndKernelShift",
        "TubeEndAverage", "TubeEndShift", "TubeGeometry",
        "TubeCross", "TubeOverlap", "TubeSumScales",
        "TubeSumDyadic", "TubeSumSquare", "TubeSumSector",
        "TubeSum", "TubeEndMain", "TubeCentered",
        "Chapter20ShiftedTubes",
    ],
    "AuditChapter20HopfDirections.lean": [
        "HopfPacking", "HopfNetBase", "HopfNet",
        "HopfDirections", "HopfCapChart", "HopfCapBand",
        "HopfCapProfile", "HopfCap", "HopfTailCount",
        "HopfTailBound", "HopfTail", "HopfTailWitness",
        "HopfTailCentered", "HopfOverlap", "HopfPairing",
        "Chapter20HopfDirections",
    ],
    "AuditChapter20Damping.lean": [
        "DampCoverNet", "DampCoverProfile", "DampCover",
        "DampTailPacking", "DampTailCount", "DampTailBound",
        "DampTail", "DampPlateau", "DampGaussian",
        "DampWitness", "DampPackets", "DampSum",
        "DampSumScalar", "DampSumScale", "Chapter20DampTransfer",
        "DampTubes", "DampSharp", "DampSumCenter",
        "DampSumLocal", "Chapter20DampAbsolute", "DampNormalized",
        "DampBand", "DampUniform", "Chapter20Damping",
    ],
    "AuditChapter20Directional.lean": [
        "OuterProjectionFourier", "OuterProjectionConj", "OuterProjection",
        "OuterProjectionIntegral", "OuterCapModulation", "OuterProjectionSupport",
        "OuterProjectionLimit", "OuterProjectionGaussian", "OuterWindow",
        "OuterHeight", "OuterProjectionExp", "OuterCapWindow",
        "OuterCapKernel", "OuterCap", "OuterCapLine",
        "OuterCapIntegral", "OuterCapTransverse", "OuterCapProjection",
        "OuterCauchy", "OuterLog", "OuterBudget",
        "OuterTree", "OuterTreeLevels", "OuterTreePlancherel",
        "OuterTests", "OuterTail", "OuterCapPacket",
        "OuterTreeSector", "OuterTreeEnumeration", "OuterTreeCombine",
        "OuterTreeOverlap", "OuterTreeTransfer", "OuterTreeGlobal",
        "OuterClip", "OuterClipped", "OuterProduct",
        "OuterPair", "OuterCorrection", "OuterAverage",
        "OuterTreeScalar", "OuterSector", "Chapter20Directional",
    ],
    "AuditChapter20DampedTest.lean": ["Chapter20DampedTest"],
    "AuditChapter20Packet.lean": [
        "Packet", "PacketPacking", "PacketChart", "PacketRescale",
        "PacketKernelDecay", "PacketKernelTilt", "PacketKernel",
        "PacketTubeLine", "PacketTubeGeometry", "PacketTube", "PacketTubeOverlap",
        "PacketKernelShift", "PacketDyadic", "PacketConvolution", "PacketAverage",
        "PacketEndpoint", "PacketReconstruction", "PacketShift", "PacketSquare",
        "PacketPairScalar", "PacketPairGeometry", "PacketPairFourier", "PacketFourth", "PacketSector",
        "PacketMoments", "Chapter20Packet",
    ],
    "AuditChapter20Slicing.lean": [
        "SliceFrames", "SliceRadius", "SliceVolume", "SliceCover", "SlicePlane", "SliceFubini", "SliceOffset",
        "Chapter20SliceRestriction",
        "SliceBands", "SliceRetention", "SliceTail", "SliceEnergy", "SlicePartition", "SliceMoment", "SliceWindow",
        "SliceCutoff", "SliceCapBand", "SliceGlobalSpectrum", "Chapter20SliceCaps",
        "SliceNeed", "SliceNormalization", "SliceScale", "SliceBand", "SliceSum", "Chapter20Slicing",
    ],
    "AuditChapter20Planar.lean": [
        "GaussianCapture", "GlobalOverlap", "GlobalSpectrum",
        "Chapter20GlobalPatch", "Chapter20GlobalMass",
        "CapModulation", "CapPhysical", "CapCutoff", "CapSpectrum", "CapBand",
        "Chapter20LocalCap", "Chapter20Planar",
    ],
    "AuditChapter20Restriction.lean": [
        "MeanEnvelope",
        "RestrictProjection", "RestrictSpan", "RestrictShift", "RestrictOrder",
        "RestrictList", "RestrictArc", "RestrictCover", "RestrictAverage", "RestrictGrid",
        "RestrictIntegral", "RestrictModulation", "RestrictPlane", "Chapter20Restriction",
        "RestrictGaussian", "RestrictGaussianAverage", "RestrictPhysical", "RestrictEnergy",
        "RestrictRetention", "RestrictTail", "RestrictBands", "RestrictInterpolation",
        "RestrictNormalization", "Chapter20Band", "RestrictPartition", "RestrictMoment",
        "RestrictWindow", "RestrictSum", "Chapter20Need", "RestrictScale",
        "Chapter20RestrictionTransfer",
    ],
    "AuditChapter20Mean.lean": [
        "DualCutoff", "DualGaussian", "DualRadial", "DualEnvelope", "DualSymbol",
        "DualPlancherel", "Chapter20DualKernel", "DualCorrelation", "DualPair",
        "DualReconstruction", "Chapter20Dual", "MeanGaussianTerm", "MeanGaussianError",
        "MeanPairTerm", "MeanPairPoint", "MeanPairLower", "MeanPairUpper",
        "MeanScalarTransfer", "Chapter20Mean",
    ],
    "AuditChapter20Patch.lean": [
        "PatchPolarization", "PatchVectors", "PatchMatrix", "PatchScale", "PatchDecay",
        "PatchSchur", "PatchCover", "PatchRows", "PatchIntegral", "Chapter20Patch",
        "PatchWeight", "PatchAverage", "Chapter20WeightedCorrelation",
    ],
    "AuditChapter20FirstMoment.lean": [
        "MeanNorm", "MeanAlgebra", "MeanKernel", "MeanCutoff", "MeanSymbol",
        "MeanPhysical", "MeanCenter", "MeanShell", "MeanMultiplier", "MeanFrequency",
        "MeanStep", "MeanIteration", "MeanRemainder", "Chapter20MeanWindow",
        "Chapter20FirstMoment",
    ],
    "AuditChapter20Quadratic.lean": [
        "QuadraticRemainder", "QuadraticTail", "QuadraticDirectional",
        "QuadraticMatrix", "QuadraticModes", "QuadraticModeCost",
        "QuadraticPadding", "QuadraticUpper", "Chapter20Quadratic",
    ],
    "AuditChapter20LeechShell.lean": [
        "LeechWords", "LeechCoordinates", "LeechOctads", "LeechEven", "LeechOdd",
        "LeechShell",
    ],
    "AuditChapter20Concentration.lean": [
        "ConcentrationAlgebra", "ConcentrationMultiplier", "ConcentrationDensity",
        "ConcentrationIntegral", "ConcentrationLower", "ConcentrationUpper",
        "ConcentrationBand", "Chapter20Concentration", "Chapter20ConcentrationExamples",
    ],
    "AuditChapter20Kissing.lean": [
        "KissingBoxes", "KissingSlope", "LatticeShift", "LatticeKissing",
        "TriangularShell", "E8ShellCount", "E8Shell", "Chapter20QuadraticLower",
        "Chapter20LeechLower",
    ],
    "AuditChapter20WindowDerivative.lean": [
        "WindowNorm", "WindowMatrix", "WindowSymbol", "WindowDerivatives",
        "WindowPhysical", "WindowStep", "WindowIteration", "WindowCommutator",
        "WindowTail", "WindowBand", "WindowTailBound", "Chapter20WindowDerivative",
        "WindowSlopeAlgebra", "Chapter20LocalSlope", "QuadraticBall", "QuadraticAverage", "Chapter20Slope",
    ],
    "AuditChapter20ShellCost.lean": [
        "ShellMatrixScalar", "ShellMatrixFubini", "ShellMatrixTest",
        "ShellScalarMultiplier", "ShellScalarComparison", "ShellScalarWindow",
        "ShellSplit", "ShellRadial", "ShellScales", "ShellExpansion",
        "ShellCorrection", "ShellTestedMass", "ShellCost", "Chapter20Shell",
    ],
    "AuditChapter20Slope.lean": [
        "SlopeTaylor", "SlopeMultiplier", "SlopeIntegral",
        "Chapter20SlopeEnergy", "Chapter20CenteredEnergy",
    ],
    "AuditChapter20Window.lean": [
        "WindowAveraging", "WindowVolumeRatio", "GaussianWindowNorms", "GaussianWindowCenter",
        "Chapter20WindowLift", "GaussianCutoff", "BargmannLocalMean", "BargmannApproximation",
        "BargmannInput", "BargmannEntire", "BargmannLinearization", "WindowDecay", "Chapter20Localization",
    ],
    "AuditChapter20Shell.lean": [
        "GaussianWindowFourier", "GaussianWindowFourierTilt", "GaussianCorrection",
        "GaussianCorrectionConvolution", "GaussianCorrectionMass", "GaussianDensityDifference",
        "GaussianLowMass", "GaussianLowDecay", "Chapter20LowFrequency",
    ],
    "AuditChapter20Local.lean": [
        "LocalProjectiveLift", "MetricDiscrepancy", "LocalMetricInput", "LocalMetricGauge",
        "LocalMetricChart", "LocalMetricTaylor", "LocalMetricPeak", "MetricDoubling",
        "RadialMean", "RadialTrace", "LocalEnergyMean", "LocalEnergyMonotone",
        "LocalMetricBound", "LocalMetricInterpolation", "LocalMetricScale", "Chapter20LocalReduction",
    ],
    "AuditChapter20Theta.lean": [
        "BallDerivative", "PeriodicPotential", "PeriodicCapacity",
        "EllipticThetaSections", "EllipticPeriods", "HexagonalShell", "HexagonalTail",
        "HexagonalNormalization", "HexagonalMoments", "HexagonalEnergy", "EllipticThetaFourier",
        "EllipticThetaMetric", "Chapter20Hexagonal",
    ],
    "AuditChapter20Lattice.lean": [
        "PolarizedMultiplier", "PolarizedGaussian", "PolarizedSpan", "PolarizedKernel",
        "PolarizedTrace", "PolarizedCell", "LogDiagonalBound", "PolarizedDiagonal",
        "PolarizedDecomposition", "SignedCosineSeries", "PolarizedEstimates", "PolarizedRate",
        "PolarizedReproduction", "PolarizedUnfolding", "PolarizedHolomorphic", "PolarizedSections",
        "Chapter20Lattice", "PolarizedCompetitors",
    ],
    "AuditChapter20LatticeExamples.lean": [
        "PolarizedCoordinates", "PolarizedE8Data", "PolarizedE8Basis", "PolarizedE8",
        "PolarizedLeechData", "PolarizedLeechBasis", "PolarizedGolay", "PolarizedLeechGram",
        "PolarizedLeechMinimum", "Chapter20SpecialLattices",
        "Chapter20SharpRates",
    ],
    "AuditChapter20Polarization.lean": [
        "RectangleMaximum", "PolarizationLine", "GrowingPolarization",
        "PolarizationScale", "Chapter20Polarization",
    ],
    "AuditChapter20Transfer.lean": [
        "ProjectiveTranslation", "ProjectiveCapacity", "CapacityMonotone",
        "CapacityAllDimensions", "CapacityRate", "FourierMargin",
        "FourierSeparation", "FourierTestMargin", "BallFourierBridge",
        "Chapter20LocalGap", "Chapter20FourierTransfer", "Chapter20CapacityBounds",
        "SharpRateReduction",
    ],
    "AuditChapter20Mass.lean": [
        "BargmannMatrixMass", "MatrixMassSpectrum", "IntegratedMatrixOverlap",
        "BargmannWindowMass", "Chapter20MatrixMass",
    ],
    "AuditChapter20Exact.lean": [
        "IntegralEvaluationPoint", "PolynomialEvaluationPoint", "PolynomialCenterBound",
        "ExactMeanBall", "Chapter20ExactDeficit", "Chapter20ExactLift",
    ],
    "AuditChapter20Fourier.lean": [
        "ExponentialKernel", "FourierPositive", "FourierProjector",
        "FourierScaling", "ProjectiveProjector", "FourierTransfer",
        "GaussianFourierTest", "GaussianSchwartz", "GaussianFourierCertificate",
    ],
    "AuditChapter20Integral.lean": [
        "BallAverages", "BallOverlap", "KernelBallIntegral",
        "GaussianOverlap", "LocalFourierObstruction",
    ],
    "AuditChapter20Gaussian.lean": [
        "ComplexStructure", "GaussianLinearSource", "ParsevalL1",
        "FourierParameterIntegral", "BargmannIntegral", "BargmannKernel",
        "BargmannPairIntegral", "BargmannKernelBounds", "BargmannSpectral",
        "GaussianCorrelationConsequences", "BargmannLift",
        "BargmannCorrelation", "Chapter20GaussianCorrelation",
    ],
    "AuditChapter20Holomorphic.lean": [
        "HolomorphicPolarization", "HolomorphicRadialGauge", "ComplexHarmonic",
        "HolomorphicGauge", "FubiniStudyPotential", "LaplacianCalculus",
        "FubiniStudyMetric", "DirectionalFubiniStudy", "ProjectiveHolomorphic",
        "ControlledHolomorphicGauge", "CauchyProjection", "CauchyProjectionError",
        "Chapter20HolomorphicGauge",
    ],
    "AuditChapter20Cauchy.lean": [
        "CauchyInteriorError", "CauchyParameter", "CauchyPolydisk", "CauchyPolydiskAnalytic",
        "WirtingerCovector", "MixedComplexHessian", "EuclideanWirtinger",
        "ProjectedCovector", "ControlledCovectorGauge", "FubiniStudyHessian",
        "HermitianTraceBound", "Chapter20CauchyGauge", "Chapter20PointwiseGauge",
        "ExponentialAbsorption", "Chapter20ExponentialGauge",
    ],
    "AuditChapter20LiftMean.lean": [
        "UniformProjectiveChart", "UniformProjectiveDifferential", "UniformProjectiveLocal",
        "UniformProjectiveRadius", "AnalyticMetricDeficitBasic", "AnalyticMetricDeficitPolarization",
        "CauchyBoundaryOperator", "CauchyPolydiskPowerSeries", "FiniteDimensionalHolomorphic",
        "AnalyticMetricDeficitChart", "PolynomialMeanBound", "AnalyticTaylorBound",
        "AnalyticMetricDeficitTaylor", "ProjectiveMetric", "ProjectiveDeficitTaylor",
        "PolynomialMeanBall", "PolynomialMeanDecay", "Chapter20MeanGeometry", "Chapter20MeanDeficit",
        "SmoothProjectiveFrame", "GlobalProjectiveFrame", "DolbeaultDerivative", "DolbeaultCalculus",
        "DolbeaultDirections", "DolbeaultMaps", "DolbeaultCoordinates", "GlobalProjectiveLiftTransport",
        "DolbeaultFiniteElimination", "CompactParameterIntegral", "CompactDolbeaultIntegral",
        "CauchyGreenKernel", "CauchyGreenFTC", "CauchyGreenRegularity", "CauchyGreenInverse",
        "CauchyGreenParameter", "DolbeaultCoordinatePrimitive", "DolbeaultPolydisk",
        "DolbeaultFrameForm", "GlobalProjectiveLiftSpace", "GlobalProjectiveLift",
        "Chapter20NearlyFlatLift",
    ],
}

# Some continuations share their mathematical namespace with an earlier
# module. All other modules retain the filename-based namespace.
NAMESPACE_OVERRIDES = {
    "LaguerreBasis": "SedenionicHopf.LaguerreParity",
    "OuterTreeLevels": "SedenionicHopf.OuterTree",
    "OuterTreePlancherel": "SedenionicHopf.OuterTree",
    "OuterTreeSector": "SedenionicHopf.OuterTree",
    "OuterTreeEnumeration": "SedenionicHopf.OuterTree",
    "OuterTreeCombine": "SedenionicHopf.OuterTree",
    "OuterTreeOverlap": "SedenionicHopf.OuterTree",
    "OuterTreeTransfer": "SedenionicHopf.OuterTree",
    "OuterTreeGlobal": "SedenionicHopf.OuterTree",
    "OuterTreeScalar": "SedenionicHopf.OuterTree",
    "RestrictGaussianAverage": "SedenionicHopf.RestrictGaussian",
    "AnalyticMetricDeficitBasic": "SedenionicHopf.AnalyticMetricDeficit",
    "AnalyticMetricDeficitChart": "SedenionicHopf.AnalyticMetricDeficit",
    "AnalyticMetricDeficitPolarization": "SedenionicHopf.AnalyticMetricDeficit",
    "AnalyticMetricDeficitTaylor": "SedenionicHopf.AnalyticMetricDeficit",
    "DolbeaultCalculus": "SedenionicHopf.DolbeaultDerivative",
    "DolbeaultDirections": "SedenionicHopf.DolbeaultDerivative",
    "DolbeaultMaps": "SedenionicHopf.DolbeaultDerivative",
    "UniformProjectiveDifferential": "SedenionicHopf.UniformProjectiveChart",
    "UniformProjectiveLocal": "SedenionicHopf.UniformProjectiveChart",
    "UniformProjectiveRadius": "SedenionicHopf.UniformProjectiveChart",
}

# Track the planar and higher-dimensional packet abbreviations and the structure interfaces explicitly.
# Lean generates the constructors and projections from the source fields.
STRUCTURE_INTERFACES = {
    "Tube": ["SedenionicHopf.Tube.J"],
    "TubeKernelTilt": ["SedenionicHopf.TubeKernelTilt.Params"],
    "Packet": ["SedenionicHopf.Packet.J"],
    "PacketKernelTilt": ["SedenionicHopf.PacketKernelTilt.Params"],
    "SliceFrames": [
        "SedenionicHopf.SliceFrames.Frame",
        "SedenionicHopf.SliceFrames.Frame.mk",
        "SedenionicHopf.SliceFrames.Frame.T",
        "SedenionicHopf.SliceFrames.Frame.norm_sq",
        "SedenionicHopf.SliceFrames.Frame.center",
    ],
    "Chapter20WindowLift": [
        "SedenionicHopf.Chapter20WindowLift.Window",
        "SedenionicHopf.Chapter20WindowLift.Window.mk",
        "SedenionicHopf.Chapter20WindowLift.Window.mem",
        "SedenionicHopf.Chapter20WindowLift.Window.interior",
        "SedenionicHopf.Chapter20WindowLift.Window.integrable",
        "SedenionicHopf.Chapter20WindowLift.Window.weighted_integrable",
        "SedenionicHopf.Chapter20WindowLift.Window.weighted",
        "SedenionicHopf.Chapter20WindowLift.Window.local_mean",
    ],
    "ComplexStructure": [
        "SedenionicHopf.ComplexStructure",
        "SedenionicHopf.ComplexStructure.mk",
        "SedenionicHopf.ComplexStructure.J",
        "SedenionicHopf.ComplexStructure.J_sq",
    ],
}


def without_comments(source: str) -> str:
    """Remove nested Lean block comments and line comments, retaining lines."""
    out = []
    i = 0
    depth = 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif string:
            out.append(source[i])
            if source[i] == "\\" and i + 1 < len(source):
                out.append(source[i + 1])
                i += 2
            else:
                if source[i] == '"':
                    string = False
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end == -1:
                end = len(source)
            out.extend(" " * (end - i))
            i = end
        else:
            string = source[i] == '"'
            out.append(source[i])
            i += 1
    if depth or string:
        raise ValueError("Unclosed comment or string in Lean source")
    return "".join(out)


DECLARATION = re.compile(
    r"^\s*(?:@\[[^\n]*?\]\s+)*(?:(?:noncomputable|protected)\s+)*"
    r"(?:def|theorem|lemma|instance)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)", re.M
)
AUDIT = re.compile(r"^\s*#print\s+axioms\s+(\S+)\s*$", re.M)


def public_declarations(module: str) -> list[str]:
    source = without_comments((ROOT / "SedenionicHopf" / f"{module}.lean").read_text())
    if re.search(r"\b(?:sorry|admit|axiom)\b", source):
        raise ValueError(f"Admission or additional axiom in {module}")
    namespace = NAMESPACE_OVERRIDES.get(module, f"SedenionicHopf.{module}")
    return STRUCTURE_INTERFACES.get(module, []) + [
        f"{namespace}.{name}" for name in DECLARATION.findall(source)
    ]


def main() -> None:
    total = 0
    all_names = []
    for audit, modules in GROUPS.items():
        expected = [name for module in modules for name in public_declarations(module)]
        actual = AUDIT.findall(without_comments((ROOT / audit).read_text()))
        if Counter(actual) != Counter(expected) or len(actual) != len(set(actual)):
            missing = list((Counter(expected) - Counter(actual)).elements())
            extra = list((Counter(actual) - Counter(expected)).elements())
            raise SystemExit(f"Coverage mismatch in {audit}: missing={missing}, extra={extra}")
        print(f"{audit}: exactly {len(actual)} public declarations covered")
        total += len(actual)
        all_names.extend(actual)
    if len(all_names) != len(set(all_names)):
        raise SystemExit("Duplicate declaration across Chapter 20 audits")
    print(f"Chapter 20 extension: {total} public declarations across "
          f"{sum(map(len, GROUPS.values()))} modules; no admissions or extra axioms")


if __name__ == "__main__":
    main()
