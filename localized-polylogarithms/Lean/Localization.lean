import Arcs
import ArcHeight
import Autocorrelation
import AverageSpectrum
import BlockSplit
import ChartVolume
import ChordLift
import CollisionMultiplicity
import DensityValue
import DyadicBins
import DyadicDecay
import EuclideanTransfer
import FiberCount
import FirstDecay
import FrozenSize
import FullFrequency
import GaussianEnergy
import HeadCompact
import HeadGeometry
import HeadSpectrum
import HeadSplit
import HeadTransform
import HitTransport
import ImageBins
import ImagePacking
import MainMass
import MeanBounds
import Midpoint
import PacketCount
import PacketCover
import PacketDistance
import PacketEnergy
import PacketFar
import PacketHits
import PacketPair
import PacketRatio
import PacketRegions
import PairedOne
import PhysicalValue
import Pointwise
import ProductBilinear
import ProductCount
import ProductPacking
import ProductTests
import ProductWindow
import RemainderBound
import SliceSpectrum
import SliceValue
import SlopeHeight
import SlopeLocal
import SlopePacking
import SpectralTail
import SpectrumExchange
import TargetIntegral
import TargetValue
import TraceCenter
import TraceLift
import TraceLower
import TraceSeparation
import TraceTransport
import TripleTail
import TruncatedCount
import WeightedDensity

/-!
# Audit of the localized count, Fourier estimates and density formula
-/

#print axioms ArcHeight.volume_one
#print axioms ArcHeight.size_one
#print axioms ArcHeight.height_factor
#print axioms ArcHeight.reduced_ne
#print axioms ArcHeight.lift_le
#print axioms ArcHeight.norm_le
#print axioms ArcHeight.rescale
#print axioms ArcHeight.local_error
#print axioms ArcHeight.scaled_error
#print axioms ArcHeight.pack
#print axioms Autocorrelation.fourier_convolution
#print axioms Autocorrelation.fourier_reflection
#print axioms Autocorrelation.fourier_continuous
#print axioms Autocorrelation.exists_convolution
#print axioms Autocorrelation.energy
#print axioms AverageSpectrum.bound
#print axioms BlockSplit.polynomial
#print axioms BlockSplit.Product.factors
#print axioms BlockSplit.of_factors
#print axioms BlockSplit.split
#print axioms ChartVolume.covolume
#print axioms ChartVolume.pos
#print axioms ChartVolume.parallelepiped
#print axioms ChartVolume.basis
#print axioms ChartVolume.image
#print axioms ChartVolume.preserving
#print axioms ChartVolume.integral_smul
#print axioms ChartVolume.integral
#print axioms ChordLift.representative_coe
#print axioms ChordLift.representative_abs
#print axioms ChordLift.chord
#print axioms ChordLift.round_bound
#print axioms ChordLift.maximizer
#print axioms ChordLift.defect_eq
#print axioms ChordLift.real_lift
#print axioms ChordLift.coe_sum
#print axioms ChordLift.coe_transpose
#print axioms ChordLift.coordinates
#print axioms ChordLift.rounded_mem
#print axioms ChordLift.place_bound
#print axioms ChordLift.approximate
#print axioms ChordLift.cutoff
#print axioms CollisionMultiplicity.kills
#print axioms CollisionMultiplicity.card
#print axioms CollisionMultiplicity.finite
#print axioms CollisionMultiplicity.collision
#print axioms CollisionMultiplicity.bound
#print axioms CollisionMultiplicity.fiber
#print axioms CollisionMultiplicity.centers
#print axioms DensityValue.iterated
#print axioms DensityValue.iterated_zero
#print axioms DensityValue.transform
#print axioms DensityValue.of_integrable
#print axioms DensityValue.at_zero
#print axioms DensityValue.paired
#print axioms DensityValue.inner_transpose
#print axioms DensityValue.transpose_symm
#print axioms DensityValue.continuous_transport
#print axioms DensityValue.support_transport
#print axioms DensityValue.integral_transport
#print axioms DensityValue.fourier_transport
#print axioms DensityValue.pair_transport
#print axioms DensityValue.distinct
#print axioms DensityValue.det_transpose
#print axioms DyadicBins.volume_one
#print axioms DyadicBins.volume_zero
#print axioms DyadicBins.bin
#print axioms DyadicBins.cover
#print axioms DyadicBins.cost
#print axioms DyadicDecay.uniform
#print axioms EuclideanTransfer.norm_le
#print axioms EuclideanTransfer.integral
#print axioms EuclideanTransfer.integrable
#print axioms EuclideanTransfer.decay
#print axioms EuclideanTransfer.bound
#print axioms FiberCount.count
#print axioms FiberCount.bound
#print axioms FirstDecay.sharp
#print axioms FirstDecay.bound
#print axioms FirstDecay.support
#print axioms FrozenSize.coefficient
#print axioms FrozenSize.gcd_bound
#print axioms FrozenSize.uniform
#print axioms FrozenSize.eventual
#print axioms FullFrequency.absorb
#print axioms FullFrequency.uniform
#print axioms FullFrequency.laws
#print axioms GaussianEnergy.gaussian
#print axioms GaussianEnergy.integral
#print axioms HeadCompact.uniform
#print axioms HeadGeometry.action_apply
#print axioms HeadGeometry.continuous_action
#print axioms HeadGeometry.continuous_frequency
#print axioms HeadGeometry.pairing
#print axioms HeadGeometry.reciprocal_mul
#print axioms HeadGeometry.continuousOn_reciprocal
#print axioms HeadGeometry.automorphism
#print axioms HeadGeometry.uniform
#print axioms HeadSpectrum.map_volume
#print axioms HeadSpectrum.integrable_comp
#print axioms HeadSpectrum.integral_comp
#print axioms HeadSpectrum.energy_bound
#print axioms HeadSpectrum.decay
#print axioms HeadSpectrum.bound
#print axioms HeadSplit.test_integrable
#print axioms HeadSplit.integrable
#print axioms HeadSplit.split
#print axioms HeadSplit.joint
#print axioms HeadTransform.norm_ofLp_le
#print axioms HeadTransform.norm_bound
#print axioms HeadTransform.slice
#print axioms HeadTransform.support
#print axioms HeadTransform.compact
#print axioms HeadTransform.norm
#print axioms HeadTransform.continuous
#print axioms HeadTransform.lip
#print axioms HeadTransform.integrable
#print axioms HitTransport.Bound.nonneg
#print axioms HitTransport.Bound.mono
#print axioms HitTransport.Bound.hits
#print axioms HitTransport.integral
#print axioms HitTransport.energy
#print axioms HitTransport.evaluate
#print axioms HitTransport.polynomial
#print axioms ImageBins.positive
#print axioms ImageBins.nonneg
#print axioms ImageBins.bound
#print axioms ImagePacking.positive
#print axioms ImagePacking.nonneg
#print axioms ImagePacking.separation
#print axioms ImagePacking.bound
#print axioms MainMass.uniform
#print axioms MainMass.series_pos
#print axioms MainMass.nonneg
#print axioms MainMass.one_re
#print axioms MeanBounds.slice_norm
#print axioms MeanBounds.uniform
#print axioms Midpoint.coeff
#print axioms Midpoint.equation
#print axioms Midpoint.positive
#print axioms PacketCount.bin
#print axioms PacketCount.mem_of_dvd
#print axioms PacketCount.divisors
#print axioms PacketCount.uniform
#print axioms PacketCount.mem
#print axioms PacketCount.card
#print axioms PacketCover.uniform
#print axioms PacketDistance.one_le
#print axioms PacketDistance.uniform
#print axioms PacketEnergy.norm_lower
#print axioms PacketEnergy.unscaled
#print axioms PacketEnergy.global_bound
#print axioms PacketEnergy.uniform
#print axioms PacketFar.factor
#print axioms PacketFar.reduced_le
#print axioms PacketFar.coprime
#print axioms PacketFar.small
#print axioms PacketFar.bound
#print axioms PacketHits.bound
#print axioms PacketPair.divisors
#print axioms PacketPair.reduced
#print axioms PacketPair.uniform
#print axioms PacketRatio.finite
#print axioms PacketRatio.uniform
#print axioms PacketRegions.continuous_size
#print axioms PacketRegions.measurable
#print axioms PairedOne.paired
#print axioms PairedOne.laws
#print axioms PairedOne.five
#print axioms PhysicalValue.uniform
#print axioms Pointwise.above
#print axioms Pointwise.restore
#print axioms Pointwise.uniform
#print axioms ProductBilinear.sum
#print axioms ProductBilinear.energy
#print axioms ProductBilinear.regroup
#print axioms ProductBilinear.finite
#print axioms ProductBilinear.common
#print axioms ProductBilinear.uniform
#print axioms ProductCount.positive
#print axioms ProductCount.fixed
#print axioms ProductCount.uniform
#print axioms ProductCount.paired
#print axioms ProductCount.laws
#print axioms ProductPacking.max_bound
#print axioms ProductPacking.bound
#print axioms ProductPacking.indexed
#print axioms ProductTests.difference
#print axioms ProductTests.productAt
#print axioms ProductTests.test_Z
#print axioms ProductTests.product
#print axioms ProductTests.one_Z
#print axioms ProductTests.one_product
#print axioms ProductWindow.conjugate
#print axioms ProductWindow.product
#print axioms ProductWindow.coordinates
#print axioms ProductWindow.difference
#print axioms ProductWindow.ceil_le
#print axioms ProductWindow.cost
#print axioms ProductWindow.uniform
#print axioms RemainderBound.uniform
#print axioms SliceSpectrum.bound
#print axioms SliceValue.spectra
#print axioms SliceValue.inversion
#print axioms SliceValue.frequency_eq
#print axioms SliceValue.integrable
#print axioms SliceValue.identity
#print axioms SlopeHeight.identity
#print axioms SlopeHeight.above
#print axioms SlopeHeight.cost
#print axioms SlopeHeight.upper
#print axioms SlopeLocal.loss
#print axioms SlopeLocal.uniform
#print axioms SlopePacking.dyadic
#print axioms SlopePacking.box
#print axioms SlopePacking.scale
#print axioms SlopePacking.bound
#print axioms SpectralTail.growth
#print axioms SpectralTail.uniform
#print axioms SpectrumExchange.exchange
#print axioms TargetIntegral.box_eq
#print axioms TargetIntegral.radial
#print axioms TargetIntegral.tail
#print axioms TargetIntegral.mean_norm
#print axioms TargetIntegral.mean_cont
#print axioms TargetIntegral.target_cont
#print axioms TargetIntegral.cost
#print axioms TargetIntegral.uniform
#print axioms TargetValue.norm_char
#print axioms TargetValue.char_add
#print axioms TargetValue.inversion
#print axioms TargetValue.full
#print axioms TargetValue.block_char
#print axioms TargetValue.push_char
#print axioms TargetValue.of_tests
#print axioms TraceCenter.trace_phase
#print axioms TraceCenter.trivial_iff
#print axioms TraceCenter.mem
#print axioms TraceCenter.nonzero
#print axioms TraceCenter.mem_reduced
#print axioms TraceCenter.translate
#print axioms TraceLift.width_nonneg
#print axioms TraceLift.trace_coord
#print axioms TraceLift.basis_mem
#print axioms TraceLift.lattice_mem
#print axioms TraceLift.embedding_lattice
#print axioms TraceLift.eval
#print axioms TraceLift.lift_transpose
#print axioms TraceLift.lip
#print axioms TraceLift.norm_full
#print axioms TraceLift.pairing
#print axioms TraceLift.recover
#print axioms TraceLift.lowerWidth_nonneg
#print axioms TraceLift.lower
#print axioms TraceSeparation.positive
#print axioms TraceSeparation.integral
#print axioms TraceSeparation.dual
#print axioms TraceSeparation.bound
#print axioms TraceSeparation.ratio
#print axioms TraceTransport.injective
#print axioms TraceTransport.coord_mul
#print axioms TraceTransport.center_mul
#print axioms TraceTransport.rational
#print axioms TraceTransport.exists_lift
#print axioms TraceTransport.unique
#print axioms TripleTail.product
#print axioms TripleTail.outside
#print axioms TripleTail.truncate
#print axioms TripleTail.of_energy
#print axioms TripleTail.functional_from
#print axioms TripleTail.functional
#print axioms TripleTail.quarter
#print axioms TripleTail.bound
#print axioms TripleTail.support
#print axioms TruncatedCount.compare
#print axioms TruncatedCount.uniform
#print axioms TruncatedCount.laws
#print axioms WeightedDensity.rho_integrable
#print axioms WeightedDensity.nonneg
#print axioms WeightedDensity.measure_eq
#print axioms WeightedDensity.integrate
#print axioms WeightedDensity.rho_bound
#print axioms WeightedDensity.off
#print axioms WeightedDensity.support
#print axioms WeightedDensity.compact
#print axioms WeightedDensity.integral
#print axioms WeightedDensity.norm
#print axioms WeightedDensity.lip
#print axioms WeightedDensity.lipschitz
#print axioms WeightedDensity.continuous
#print axioms WeightedDensity.integrable
#print axioms WeightedDensity.integrable_test
