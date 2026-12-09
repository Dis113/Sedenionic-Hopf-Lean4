import SedenionicHopf.SupportedDensity

/-! Axiom audit for every public theorem in the new density-face modules. -/

-- DensityGeometry
#print axioms SedenionicHopf.DensityGeometry.realPart_selfAdjoint
#print axioms SedenionicHopf.DensityGeometry.imaginaryPart_selfAdjoint
#print axioms SedenionicHopf.DensityGeometry.hermitian_finrank
#print axioms SedenionicHopf.DensityGeometry.realTrace_apply
#print axioms SedenionicHopf.DensityGeometry.trace_eq_realTrace
#print axioms SedenionicHopf.DensityGeometry.posSemidef_real_smul
#print axioms SedenionicHopf.DensityGeometry.realTrace_identity
#print axioms SedenionicHopf.DensityGeometry.realTrace_ne_zero
#print axioms SedenionicHopf.DensityGeometry.trace_kernel_finrank
#print axioms SedenionicHopf.DensityGeometry.gramMatrix_val
#print axioms SedenionicHopf.DensityGeometry.realTrace_gram_nonneg
#print axioms SedenionicHopf.DensityGeometry.traceless_as_density_difference
#print axioms SedenionicHopf.DensityGeometry.densitySet_nonempty
#print axioms SedenionicHopf.DensityGeometry.density_direction
#print axioms SedenionicHopf.DensityGeometry.density_finrank
#print axioms SedenionicHopf.DensityGeometry.matrixDensitySet_eq_image
#print axioms SedenionicHopf.DensityGeometry.matrix_density_finrank

-- KernelEmbedding
#print axioms SedenionicHopf.KernelEmbedding.euclideanSubspace_finrank
#print axioms SedenionicHopf.KernelEmbedding.columnMatrix_gram
#print axioms SedenionicHopf.KernelEmbedding.columnMatrix_range
#print axioms SedenionicHopf.KernelEmbedding.exists_orthonormal_columns

-- DensityCompression
#print axioms SedenionicHopf.DensityCompression.expand_apply
#print axioms SedenionicHopf.DensityCompression.compress_apply
#print axioms SedenionicHopf.DensityCompression.compress_expand
#print axioms SedenionicHopf.DensityCompression.expand_injective
#print axioms SedenionicHopf.DensityCompression.trace_expand
#print axioms SedenionicHopf.DensityCompression.expand_psd
#print axioms SedenionicHopf.DensityCompression.compress_psd
#print axioms SedenionicHopf.DensityCompression.expand_range_le
#print axioms SedenionicHopf.DensityCompression.projection_mul_eq
#print axioms SedenionicHopf.DensityCompression.expand_compress
#print axioms SedenionicHopf.DensityCompression.density_image
#print axioms SedenionicHopf.DensityCompression.affineSpan_finrank_image

-- SupportedDensity
#print axioms SedenionicHopf.DensityCompression.supported_density_finrank
