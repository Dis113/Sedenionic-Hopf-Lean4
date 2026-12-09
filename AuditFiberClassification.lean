import SedenionicHopf.FiberProjective
import SedenionicHopf.CriticalLocus

/-! Axiom audit for all public definitions and theorems connecting the
actual observation, sphere and projective fibers, derivative ranks, and
critical locus. Type abbreviations contain no separate proof. -/

-- FiberObservation
#print axioms SedenionicHopf.FiberObservation.continuous_jointObservation
#print axioms SedenionicHopf.FiberObservation.fiber_eq_observation_preimage
#print axioms SedenionicHopf.FiberObservation.z_eq_zero_iff_cross_eq_zero
#print axioms SedenionicHopf.FiberObservation.z_ne_zero_iff_cross_ne_zero

-- FiberProjective
#print axioms SedenionicHopf.FiberProjective.sourcePoint
#print axioms SedenionicHopf.FiberProjective.regular_fiber_antipodal
#print axioms SedenionicHopf.FiberProjective.regular_projective_eq_source
#print axioms SedenionicHopf.FiberProjective.regular_projective_subsingleton
#print axioms SedenionicHopf.FiberProjective.regularProjectiveFiberHomeomorph
#print axioms SedenionicHopf.FiberProjective.noncollinearProjectiveFiberHomeomorph
#print axioms SedenionicHopf.FiberProjective.collinearProjectiveFiberHomeomorph
#print axioms SedenionicHopf.FiberProjective.regular_fiber_classification
#print axioms SedenionicHopf.FiberProjective.noncollinear_fiber_classification
#print axioms SedenionicHopf.FiberProjective.collinear_fiber_classification

-- CriticalLocus
#print axioms SedenionicHopf.CriticalLocus.criticalPlane
#print axioms SedenionicHopf.CriticalLocus.mem_criticalPlane
#print axioms SedenionicHopf.CriticalLocus.criticalPlaneEquiv
#print axioms SedenionicHopf.CriticalLocus.criticalPlane_finrank
#print axioms SedenionicHopf.CriticalLocus.rankF_lt_15_iff_A_eq_zero
#print axioms SedenionicHopf.CriticalLocus.mem_criticalPlane_iff_A_eq_zero
#print axioms SedenionicHopf.CriticalLocus.criticalLocus
#print axioms SedenionicHopf.CriticalLocus.criticalLocus_eq_unitIn
#print axioms SedenionicHopf.CriticalLocus.criticalLocusHomeomorph
