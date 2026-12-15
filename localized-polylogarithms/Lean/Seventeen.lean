import AllCandidates
import AmbientTile
import ArcCompare
import ArcCutoff
import ArcFamily
import ArcLaws
import ArcReplace
import ArcTest
import BlockIntegral
import BoxLoss
import CandidateCount
import CellCoercivity
import CenterBudget
import CenterFamily
import CenterIntegral
import CenterMain
import CenterVariance
import ConductorFiber
import ConductorImage
import ConductorSplit
import ContinuousCenter
import DisplacedPhase
import ExactMix
import ExceptionalIntegral
import FirstSlice
import FreeCancellation
import FreeEnergy
import FreeUnits
import FrozenBudget
import FrozenCoefficients
import FrozenFrame
import FrozenLaws
import FrozenMix
import FrozenNorm
import FrozenRatio
import FrozenUnitAverage
import GeneratorBound
import GlobalPruning
import GlobalRectangle
import GlobalSieve
import GluingScreen
import GridIntegral
import GroupedEnergy
import LabelGrid
import LargeDivisors
import LargeLevel
import MainData
import MixDecay
import ModeLift
import NetPrune
import NumberFieldScreen
import PairRange
import PhaseBlock
import PhaseCurve
import PrimeIncidence
import PrimeSieve
import PrimitiveFlags
import PrimitiveOrthogonality
import ProductCube
import ProductFibers
import ProductIntegral
import ProductLaw
import ProductPhase
import RatioDecay
import RectangleNet
import ResidueCancellation
import ResidueEvaluation
import ResidueProduct
import RoughAsymptotic
import RoughCube
import RoughPrime
import ScreenDecay
import ScreenedLaws
import SieveTail
import SiftedLaws
import SimultaneousMix
import SmallMode
import SupportWindow
import TileAbundance
import TileApprox
import TileBridge
import TileDecay
import TileIndex
import TileLaws
import TilePartition
import TileProgression
import TileScales
import TileSieve
import TileStatement
import TileWindow
import TorusCharacter
import TorusExact
import TorusMain
import TorusSum
import TriangleApprox
import TriangleSum
import UniformIntegral
import UnitDescent
import UnitRatio
import ArcAssembly
import BernsteinCount
import BernsteinSmooth
import Bilinear
import CellTransport
import CountDeterminant
import CountRestriction
import FourierCount
import FourierTail
import FrozenCount
import IdealPacking
import KernelAssembly
import LocalEuler
import MixingTransfer
import PacketMultiplicity
import ScreenPrune
import SingularProduct
import PeriodCriterion
import MonodromyDegree
import ColorVariance
import PowerIsolation
import IntegralCycles
import CommonSlope
import DepthLift
import SymbolRows
import MarginalCriterion
import MarginalControl
import RestrictionRank
import PairTransfer
import GramWitness
import GramRank
import RankTower
import Coercivity
import OverlapControl
import BinaryFive
import EdgeCancellation
import RelativeDetection
import ExactLevel
import ResidueEnergy
import ExactCenters
import AlmostBessel
import Amplification
import UnitMixing
import PrimitiveBlock
import ArcTransport
import UniformPruning
import ArcBudget

#print axioms AlmostBessel.card_bound
#print axioms Amplification.power
#print axioms Amplification.card_bound
#print axioms UnitMixing.mixing_bound
#print axioms WeightFive.PrimitiveBlock.gaussSum_norm_sq
#print axioms WeightFive.PrimitiveBlock.primitive_family_bessel
#print axioms ArcTransport.packet_parseval
#print axioms ArcTransport.ball_parseval
#print axioms ArcTransport.torus_orthonormal
#print axioms WeightFive.UniformPruning.uniform_pruning
#print axioms WeightFive.UniformPruning.condition_product
#print axioms WeightFive.UniformPruning.product_incidence
#print axioms ArcBudget.mixed
#print axioms ArcBudget.arc
#print axioms ArcBudget.seventeen
#print axioms ResidueEnergy.additive_parseval
#print axioms ResidueEnergy.convolution_energy
#print axioms ExactCenters.pullback
#print axioms ExactCenters.cancellation
#print axioms ExactCenters.paired_budget
#print axioms ExactCenters.seventeen

#print axioms UnitShift.change_card
#print axioms ShiftEnergy.doubled_unit_average_energy
#print axioms ShiftEnergy.convolution_energy
#print axioms ExactLevel.vanish
#print axioms ExactLevel.large_atom
#print axioms ExactLevel.unit_energy
#print axioms ExactLevel.convolution_energy

#print axioms EdgeCancellation.equal_specializations
#print axioms EdgeCancellation.sum_eq_zero
#print axioms RelativeDetection.Data.joint
#print axioms RelativeDetection.Data.detection

#print axioms BinaryFive.probe_independent
#print axioms BinaryFive.witness_surjective
#print axioms BinaryFive.kernel_eq_span

#print axioms PairTransfer.disintegrate
#print axioms PairTransfer.push_error
#print axioms PairTransfer.conditional
#print axioms GramWitness.onto
#print axioms GramWitness.coefficients
#print axioms GramWitness.witness
#print axioms GramRank.full_rank
#print axioms RankTower.split
#print axioms RankTower.detect
#print axioms RankTower.descent
#print axioms RankTower.interval
#print axioms RankTower.attainable
#print axioms Coercivity.telescope
#print axioms Coercivity.no_minimizer
#print axioms Coercivity.coercive
#print axioms Coercivity.from_cross
#print axioms OverlapControl.ratio
#print axioms OverlapControl.errors
#print axioms OverlapControl.energy
#print axioms OverlapControl.absolute_arc

#print axioms RestrictionRank.positive
#print axioms RestrictionRank.rank_of_restriction

#print axioms MarginalControl.discrepancy
#print axioms MarginalControl.transport_error
#print axioms MarginalControl.disintegrate
#print axioms MarginalControl.transfer
#print axioms MarginalControl.reweight
#print axioms MarginalControl.trivial_kernel

#print axioms MarginalCriterion.restrict

#print axioms SymbolRows.constant
#print axioms SymbolRows.absorb
#print axioms SymbolRows.diagonal
#print axioms SymbolRows.affine
#print axioms SymbolRows.symbol_rank

#print axioms DepthLift.gradedEquiv
#print axioms DepthLift.expand_slots
#print axioms DepthLift.diagonal_span
#print axioms DepthLift.image_lifts
#print axioms DepthLift.filtered_descent
#print axioms DepthLift.depth_eq_kernel

#print axioms CommonSlope.det_injective
#print axioms CommonSlope.collinear
#print axioms CommonSlope.unique_slope
#print axioms CommonSlope.count_gap
#print axioms CommonSlope.determinant_bound
#print axioms CommonSlope.common_center

#print axioms IntegralCycles.compare_borel
#print axioms IntegralCycles.of_rank_basis
#print axioms IntegralCycles.rational_basis
#print axioms IntegralCycles.clear_cycle
#print axioms IntegralCycles.of_rank

#print axioms PowerIsolation.test_top
#print axioms PowerIsolation.leading_mem
#print axioms PowerIsolation.all_pieces_mem

#print axioms ColorVariance.multiplier_eq
#print axioms ColorVariance.first_moment
#print axioms ColorVariance.covariance
#print axioms ColorVariance.color_variance
#print axioms ColorVariance.simultaneous

#print axioms MonodromyDegree.commutator_formula
#print axioms MonodromyDegree.natDegree_row
#print axioms MonodromyDegree.independent
#print axioms MonodromyDegree.eval_response
#print axioms MonodromyDegree.all_places
#print axioms MonodromyDegree.log_returns
#print axioms MonodromyDegree.zagier_degree
#print axioms MonodromyDegree.row_top_ne
#print axioms MonodromyDegree.grid_zero

#print axioms PeriodCriterion.local_period
#print axioms PeriodCriterion.card_places
#print axioms PeriodCriterion.ofReal_zeta
#print axioms PeriodCriterion.spans
#print axioms PeriodCriterion.matrix_eq
#print axioms PeriodCriterion.determinant

#print axioms ArcAssembly.Packet.charge
#print axioms ArcAssembly.Exceptional.charge
#print axioms ArcAssembly.cover_sum
#print axioms ArcAssembly.estimate
#print axioms ArcAssembly.frozen_bound
#print axioms BernsteinCount.total
#print axioms BernsteinCount.variance
#print axioms BernsteinCount.sample
#print axioms BernsteinCount.approximation
#print axioms BernsteinCount.transfer
#print axioms BernsteinCount.mass
#print axioms BernsteinCount.precision
#print axioms BernsteinSmooth.basis_bound
#print axioms BernsteinSmooth.derivative_bound
#print axioms BernsteinSmooth.iteratedDeriv_eval
#print axioms BernsteinSmooth.iteratedDeriv_bound
#print axioms Bilinear.correlation
#print axioms Bilinear.square_energy
#print axioms Bilinear.bilinear_energy
#print axioms Bilinear.lattice_energy
#print axioms Bilinear.tail
#print axioms Bilinear.mass
#print axioms Bilinear.many
#print axioms Bilinear.center
#print axioms Bilinear.lattice_center
#print axioms CellTransport.corrected_transport
#print axioms CellTransport.product_transport
#print axioms CellTransport.eventually_transport
#print axioms CellTransport.kernel_discrepancy
#print axioms CountRestriction.determinant
#print axioms CountRestriction.Fibre.identity
#print axioms CountRestriction.Fibre.estimate
#print axioms CountRestriction.Input.pairing
#print axioms CountRestriction.Input.comparison
#print axioms CountRestriction.Input.restriction
#print axioms WeightFive.FourierCount.frozen
#print axioms WeightFive.FourierCount.free_products
#print axioms WeightFive.FourierCount.grouped_energy
#print axioms WeightFive.FourierCount.lattice_decay
#print axioms WeightFive.FourierCount.count
#print axioms WeightFive.FourierCount.parseval
#print axioms FourierTail.trace_box
#print axioms FourierTail.trace_phase
#print axioms FourierTail.trace_det
#print axioms FourierTail.trace_expands
#print axioms FourierTail.trace_scaled
#print axioms FourierTail.at_zero
#print axioms FourierTail.paired
#print axioms FourierTail.scaled
#print axioms FourierTail.radial
#print axioms FourierTail.transform_tail
#print axioms FourierTail.inversion
#print axioms FrozenCount.ArchInput.error
#print axioms FrozenCount.count_positive
#print axioms FrozenCount.Budgets.bound
#print axioms FrozenCount.product
#print axioms FrozenCount.factorize
#print axioms FrozenCount.uniform
#print axioms IdealPacking.norm_tail
#print axioms IdealPacking.support_bound
#print axioms IdealPacking.simultaneous_large
#print axioms IdealPacking.mixing
#print axioms IdealPacking.residue_energy
#print axioms IdealPacking.simultaneous
#print axioms IdealPacking.coset_box_set
#print axioms IdealPacking.boxpack
#print axioms IdealPacking.coset_box
#print axioms IdealPacking.count
#print axioms KernelAssembly.Data.assemble
#print axioms KernelAssembly.Data.restrict
#print axioms KernelAssembly.Data.assemble_paired
#print axioms KernelAssembly.Data.restrict_paired
#print axioms KernelAssembly.Data.quantitative
#print axioms KernelAssembly.cylinder_ratio
#print axioms KernelAssembly.full_ratio
#print axioms KernelAssembly.support_sum
#print axioms KernelAssembly.sampled_modulus
#print axioms LocalEuler.prime_power
#print axioms LocalEuler.field_term
#print axioms LocalEuler.squarefree
#print axioms LocalEuler.ideal_hasSum
#print axioms LocalEuler.ideal_weighted
#print axioms LocalEuler.cutoff_error
#print axioms LocalEuler.singular_series
#print axioms LocalEuler.ideal_error
#print axioms LocalEuler.ideal_prime_power
#print axioms MixingTransfer.step_bound
#print axioms MixingTransfer.error_bound
#print axioms MixingTransfer.lipschitz_mixing
#print axioms MixingTransfer.unrestricted
#print axioms MixingTransfer.lipschitz_exact
#print axioms MixingTransfer.independent_exact
#print axioms MixingTransfer.slice_mixing
#print axioms MixingTransfer.slice_exact
#print axioms PacketMultiplicity.hits_le
#print axioms PacketMultiplicity.geometry_hits
#print axioms PacketMultiplicity.subgroup_hits
#print axioms PacketMultiplicity.integral
#print axioms PacketMultiplicity.energy
#print axioms PacketMultiplicity.parseval
#print axioms PacketMultiplicity.scaled
#print axioms PacketMultiplicity.boxes
#print axioms PacketMultiplicity.dyadic
#print axioms PacketMultiplicity.grid
#print axioms PacketMultiplicity.packed
#print axioms PacketMultiplicity.dyadic_packing
#print axioms ScreenPrune.flags_bound
#print axioms ScreenPrune.blacklist_size
#print axioms ScreenPrune.loss
#print axioms ScreenPrune.survives
#print axioms ScreenPrune.unflagged
#print axioms ScreenPrune.preserve
#print axioms ScreenPrune.screen
#print axioms ScreenPrune.retained_unit
#print axioms ScreenPrune.grid_error
#print axioms ScreenPrune.rectangles
#print axioms SingularProduct.ideal_series
#print axioms SingularProduct.estimates
#print axioms SingularProduct.numberField
#print axioms SingularProduct.Estimates.tail
#print axioms SingularProduct.Estimates.truncation
#print axioms SingularProduct.prime_error
#print axioms SingularProduct.conductor_error

#print axioms AllCandidates.mem
#print axioms AllCandidates.cover
#print axioms AllCandidates.frozen_ne
#print axioms AllCandidates.full
#print axioms AllCandidates.mem_full
#print axioms AllCandidates.exists_choice
#print axioms AllCandidates.maximal
#print axioms AllCandidates.nonempty_iff
#print axioms AmbientTile.mem_cell
#print axioms AmbientTile.partition
#print axioms AmbientTile.disjoint
#print axioms AmbientTile.scaled_mem
#print axioms AmbientTile.measurable_cell
#print axioms AmbientTile.volume
#print axioms AmbientTile.distance
#print axioms AmbientTile.diameter
#print axioms AmbientTile.mem_centers
#print axioms AmbientTile.cap
#print axioms AmbientTile.total
#print axioms AmbientTile.weights
#print axioms ArcCompare.prediction_eq
#print axioms ArcCompare.image_control
#print axioms ArcCompare.packet
#print axioms ArcCompare.full
#print axioms ArcCutoff.of_norm
#print axioms ArcCutoff.coprime
#print axioms ArcCutoff.unit
#print axioms ArcCutoff.tail
#print axioms ArcFamily.explicit
#print axioms ArcFamily.uniform
#print axioms ArcLaws.laws
#print axioms ArcLaws.decay
#print axioms ArcReplace.large_of_hit
#print axioms ArcReplace.eq
#print axioms ArcReplace.sum_principal
#print axioms ArcReplace.tail
#print axioms ArcTest.wave_eq
#print axioms ArcTest.control
#print axioms BlockIntegral.mean_eq
#print axioms BlockIntegral.wave_eq
#print axioms BlockIntegral.integral_le_one
#print axioms BlockIntegral.mean_le_one
#print axioms BlockIntegral.approximate
#print axioms BlockIntegral.admissible
#print axioms BlockIntegral.uniform
#print axioms BoxLoss.omitted
#print axioms BoxLoss.retained
#print axioms BoxLoss.cube_volume
#print axioms BoxLoss.diameter
#print axioms BoxLoss.cube_mass
#print axioms BoxLoss.slab_volume
#print axioms BoxLoss.boundary_volume
#print axioms BoxLoss.Rectangle.near
#print axioms BoxLoss.crossing
#print axioms BoxLoss.strip
#print axioms CandidateCount.bound
#print axioms CandidateCount.moduli
#print axioms CandidateCount.uniform
#print axioms CellCoercivity.centered_cell
#print axioms CellCoercivity.cancel_prod
#print axioms CellCoercivity.discrepancy
#print axioms CellCoercivity.Chart.frozen_zero
#print axioms CellCoercivity.Chart.cross
#print axioms CellCoercivity.Chart.high
#print axioms CellCoercivity.from_cells
#print axioms CellCoercivity.oscillation
#print axioms CellCoercivity.uniform
#print axioms CellCoercivity.base
#print axioms CellCoercivity.finite_rank
#print axioms CellCoercivity.uniform_cells
#print axioms CellCoercivity.partition
#print axioms CellCoercivity.continuous_integrable
#print axioms CellCoercivity.union_bound
#print axioms CellCoercivity.from_general_cells
#print axioms CenterBudget.bound
#print axioms CenterBudget.decay
#print axioms CenterFamily.charge_le
#print axioms CenterFamily.aggregate
#print axioms CenterFamily.uniform
#print axioms CenterIntegral.volume_box
#print axioms CenterIntegral.cost
#print axioms CenterIntegral.norm_at
#print axioms CenterIntegral.norm_bound
#print axioms CenterIntegral.bound
#print axioms CenterMain.uniform
#print axioms CenterMain.laws
#print axioms CenterMain.integrated
#print axioms CenterVariance.variance
#print axioms CenterVariance.identity
#print axioms CenterVariance.total
#print axioms CenterVariance.error
#print axioms CenterVariance.main
#print axioms ConductorFiber.triangle
#print axioms ConductorFiber.count
#print axioms ConductorFiber.gcd_inter
#print axioms ConductorFiber.varying
#print axioms ConductorFiber.bound
#print axioms ConductorFiber.descend_bound
#print axioms ConductorFiber.indexed
#print axioms ConductorFiber.triangle_descend
#print axioms ConductorImage.mul_mem_iff
#print axioms ConductorImage.descend_apply
#print axioms ConductorImage.exact_descend
#print axioms ConductorImage.factor
#print axioms ConductorImage.canonical
#print axioms ConductorImage.exact_iff_primitive
#print axioms ConductorImage.annihilator
#print axioms ConductorSplit.split
#print axioms ConductorSplit.shared
#print axioms ConductorSplit.reduced
#print axioms ConductorSplit.reduced_mem
#print axioms ConductorSplit.divides
#print axioms ConductorSplit.allowed
#print axioms ContinuousCenter.average_cont
#print axioms ContinuousCenter.wave_cont
#print axioms ContinuousCenter.sum_cont
#print axioms ContinuousCenter.integrated
#print axioms DisplacedPhase.norm_phase
#print axioms DisplacedPhase.phase_lip
#print axioms DisplacedPhase.mixed_mul
#print axioms DisplacedPhase.mixed_prod
#print axioms DisplacedPhase.point_prod
#print axioms DisplacedPhase.factor
#print axioms DisplacedPhase.norm_weight
#print axioms DisplacedPhase.point_dist
#print axioms DisplacedPhase.weight_lip
#print axioms DisplacedPhase.eventual
#print axioms DisplacedPhase.phase_add
#print axioms DisplacedPhase.phase_smul
#print axioms DisplacedPhase.translated_factor
#print axioms ExactMix.decay
#print axioms ExactMix.bound
#print axioms ExceptionalIntegral.integrate
#print axioms ExceptionalIntegral.masked
#print axioms ExceptionalIntegral.uniform
#print axioms FirstSlice.law
#print axioms FirstSlice.mix
#print axioms FirstSlice.mass_le_one
#print axioms FreeCancellation.bound
#print axioms FreeCancellation.cells
#print axioms FreeEnergy.uniform
#print axioms FreeEnergy.scaled
#print axioms FreeUnits.meeting
#print axioms FreeUnits.hits
#print axioms FreeUnits.coprime_small
#print axioms FreeUnits.unit
#print axioms FrozenBudget.bound
#print axioms FrozenCoefficients.span
#print axioms FrozenCoefficients.pair
#print axioms FrozenCoefficients.shared
#print axioms FrozenCoefficients.nonzero
#print axioms FrozenCoefficients.coprime
#print axioms FrozenCoefficients.large
#print axioms FrozenFrame.level
#print axioms FrozenFrame.frame
#print axioms FrozenLaws.laws
#print axioms FrozenMix.uniform
#print axioms FrozenNorm.finite
#print axioms FrozenNorm.bound
#print axioms FrozenRatio.uniform
#print axioms FrozenUnitAverage.eq
#print axioms FrozenUnitAverage.term
#print axioms GeneratorBound.quotient
#print axioms GeneratorBound.count
#print axioms GeneratorBound.bounds
#print axioms GeneratorBound.scaled_bounds
#print axioms GeneratorBound.compact_bound
#print axioms GlobalPruning.event
#print axioms GlobalPruning.complex_test
#print axioms GlobalPruning.trim
#print axioms GlobalPruning.delete
#print axioms GlobalPruning.stable
#print axioms GlobalPruning.laws
#print axioms GlobalRectangle.estimate
#print axioms GlobalSieve.finite
#print axioms GlobalSieve.laws
#print axioms GluingScreen.mem
#print axioms GluingScreen.prob
#print axioms GluingScreen.loss
#print axioms GluingScreen.sum_eq
#print axioms GridIntegral.ae_support
#print axioms GridIntegral.integrable
#print axioms GridIntegral.rectangle
#print axioms GridIntegral.approximate
#print axioms GroupedEnergy.grouped
#print axioms GroupedEnergy.of_atom
#print axioms GroupedEnergy.atom
#print axioms GroupedEnergy.box
#print axioms LabelGrid.card_code
#print axioms LabelGrid.rectangle
#print axioms LabelGrid.measurable
#print axioms LabelGrid.connected
#print axioms LabelGrid.mem_iff
#print axioms LabelGrid.index_eq
#print axioms LabelGrid.unique
#print axioms LabelGrid.near
#print axioms LabelGrid.diam
#print axioms LabelGrid.approximate
#print axioms LargeDivisors.mem
#print axioms LargeDivisors.norm_power
#print axioms LargeDivisors.count_exact
#print axioms LargeDivisors.count
#print axioms LargeLevel.either
#print axioms MainData.usable
#print axioms MainData.avg_norm
#print axioms MainData.moment_nonneg
#print axioms MixDecay.bounds
#print axioms ModeLift.principal
#print axioms ModeLift.inducing_mk
#print axioms ModeLift.conductor_top
#print axioms ModeLift.numberField_conductor
#print axioms ModeLift.law
#print axioms ModeLift.original
#print axioms ModeLift.induced
#print axioms NetPrune.cut
#print axioms NumberFieldScreen.one_scale
#print axioms NumberFieldScreen.fixed
#print axioms PairRange.fits_iff
#print axioms PairRange.centers_iff
#print axioms PairRange.split_iff
#print axioms PairRange.split_implies_centers
#print axioms PairRange.five
#print axioms PhaseBlock.tail_bound
#print axioms PhaseBlock.wave_eq
#print axioms PhaseBlock.mean_eq
#print axioms PhaseBlock.admissible
#print axioms PhaseCurve.clip_continuous
#print axioms PhaseCurve.clip_mem
#print axioms PhaseCurve.clip_eq
#print axioms PhaseCurve.phase_continuous
#print axioms PhaseCurve.eventual
#print axioms PhaseCurve.on_box
#print axioms PhaseCurve.linear_bound
#print axioms PhaseCurve.linear_box
#print axioms PrimeIncidence.bound
#print axioms PrimeSieve.zeta_ideal_sum
#print axioms PrimeSieve.euler_le_zeta
#print axioms PrimeSieve.zeta_bound
#print axioms PrimeSieve.sum_le_log_zeta
#print axioms PrimeSieve.log_bound_explicit
#print axioms PrimeSieve.log_bound
#print axioms PrimeSieve.density
#print axioms PrimeSieve.density_log
#print axioms PrimeSieve.density_exp
#print axioms PrimitiveFlags.norm_le
#print axioms PrimitiveFlags.size
#print axioms PrimitiveOrthogonality.lift_pair
#print axioms PrimitiveOrthogonality.lift_units
#print axioms PrimitiveOrthogonality.twist
#print axioms PrimitiveOrthogonality.orthogonal
#print axioms PrimitiveOrthogonality.pair_norm_le
#print axioms PrimitiveOrthogonality.units_surjective
#print axioms PrimitiveOrthogonality.primitive_iff
#print axioms PrimitiveOrthogonality.least
#print axioms PrimitiveOrthogonality.unique_character
#print axioms PrimitiveOrthogonality.conductor
#print axioms PrimitiveOrthogonality.common_orthogonal
#print axioms PrimitiveOrthogonality.numberField_conductor
#print axioms ProductCube.coordinate
#print axioms ProductCube.factor_ge
#print axioms ProductCube.containing
#print axioms ProductCube.bound
#print axioms ProductFibers.norm_le
#print axioms ProductFibers.omega_le
#print axioms ProductFibers.omega_prod
#print axioms ProductFibers.divisors
#print axioms ProductFibers.count
#print axioms ProductFibers.total
#print axioms ProductFibers.total_le
#print axioms ProductFibers.mass_le
#print axioms ProductFibers.box
#print axioms ProductIntegral.telescope
#print axioms ProductIntegral.points_integral
#print axioms ProductIntegral.atomic_pi
#print axioms ProductIntegral.approximate
#print axioms ProductLaw.units
#print axioms ProductLaw.total
#print axioms ProductLaw.law
#print axioms ProductLaw.residue
#print axioms ProductLaw.cap
#print axioms ProductPhase.product_lip
#print axioms ProductPhase.phase_dist
#print axioms ProductPhase.eventual
#print axioms RatioDecay.bound
#print axioms RectangleNet.card_code
#print axioms RectangleNet.nested
#print axioms RectangleNet.union_bound
#print axioms RectangleNet.net
#print axioms RectangleNet.cover
#print axioms ResidueCancellation.twisted
#print axioms ResidueCancellation.compare_shift
#print axioms ResidueCancellation.cube
#print axioms ResidueCancellation.lcm_bound
#print axioms ResidueCancellation.pair_bound
#print axioms ResidueCancellation.offdiag
#print axioms ResidueEvaluation.push
#print axioms ResidueEvaluation.total
#print axioms ResidueEvaluation.transform
#print axioms ResidueEvaluation.mass_le_one
#print axioms ResidueProduct.radius
#print axioms ResidueProduct.tuple
#print axioms ResidueProduct.box
#print axioms RoughCube.uniform
#print axioms RoughCube.mass
#print axioms RoughCube.local_bound
#print axioms RoughCube.finite_bound
#print axioms RoughCube.unit_ideal
#print axioms RoughPrime.unit_of_rough
#print axioms RoughPrime.rough_iff
#print axioms RoughPrime.sieve_eq
#print axioms RoughPrime.coprime
#print axioms RoughPrime.mem_modulus
#print axioms RoughPrime.norm_le
#print axioms ScreenDecay.bounds
#print axioms ScreenedLaws.laws
#print axioms SieveTail.generating
#print axioms SieveTail.eventually_log_le
#print axioms SieveTail.negligible
#print axioms SieveTail.growth
#print axioms SieveTail.discrepancy
#print axioms SieveTail.tile_error
#print axioms SiftedLaws.eventually_nonzero
#print axioms SiftedLaws.fixed
#print axioms SiftedLaws.tiles
#print axioms SiftedLaws.representatives
#print axioms SimultaneousMix.laws
#print axioms SmallMode.weighted
#print axioms SmallMode.bound
#print axioms SmallMode.closed_box
#print axioms SmallMode.box
#print axioms SupportWindow.bounds
#print axioms TileAbundance.valid
#print axioms TileAbundance.coprime
#print axioms TileAbundance.finite_lower
#print axioms TileAbundance.totient_bound
#print axioms TileAbundance.abundant
#print axioms TileApprox.chart_scaled
#print axioms TileApprox.cover
#print axioms TileApprox.resolution
#print axioms TileApprox.mesh_bound
#print axioms TileApprox.hits
#print axioms TileApprox.approximation
#print axioms TileBridge.build
#print axioms TileDecay.bounds
#print axioms TileIndex.mem
#print axioms TileIndex.card_le
#print axioms TileIndex.zeta_eq
#print axioms TileIndex.count
#print axioms TileIndex.prime
#print axioms TileIndex.tests
#print axioms TileLaws.centered
#print axioms TileLaws.total_lower
#print axioms TileLaws.ratio
#print axioms TileLaws.law_sum
#print axioms TileLaws.law_atom
#print axioms TileLaws.support_lower
#print axioms TileLaws.coprime
#print axioms TileLaws.colored
#print axioms TileLaws.construct
#print axioms TileLaws.eventual
#print axioms TilePartition.unique
#print axioms TilePartition.disjoint
#print axioms TilePartition.scaled_distance
#print axioms TilePartition.scaled_diameter
#print axioms TilePartition.mix_mass
#print axioms TilePartition.mix_atoms
#print axioms TilePartition.mix_test
#print axioms TilePartition.mix_lipschitz
#print axioms TilePartition.rectangle
#print axioms TilePartition.good_rectangle
#print axioms TilePartition.good_mass
#print axioms TilePartition.good_atoms
#print axioms TilePartition.good_coprime
#print axioms TileProgression.card_points
#print axioms TileProgression.mem_points
#print axioms TileProgression.representative
#print axioms TileProgression.compare
#print axioms TileProgression.shell
#print axioms TileProgression.discrepancy
#print axioms TileProgression.intersection
#print axioms TileScales.tests
#print axioms TileScales.tau_eq
#print axioms TileScales.tau_small
#print axioms TileScales.tau_large
#print axioms TileScales.side_bounds
#print axioms TileScales.abundance
#print axioms TileScales.of_mass
#print axioms TileScales.support
#print axioms TileScales.strong_support
#print axioms TileSieve.elem_insert
#print axioms TileSieve.sift
#print axioms TileSieve.sift_card
#print axioms TileSieve.diagonal
#print axioms TileStatement.Good.mono
#print axioms TileWindow.finite
#print axioms TileWindow.packing
#print axioms TileWindow.count
#print axioms TileWindow.point
#print axioms TileWindow.points
#print axioms TorusCharacter.phase_basis
#print axioms TorusCharacter.phase_ext
#print axioms TorusCharacter.phase_center
#print axioms TorusCharacter.exists_unique
#print axioms TorusCharacter.center_injective
#print axioms TorusCharacter.phase_add_right
#print axioms TorusCharacter.phase_nsmul
#print axioms TorusCharacter.torsion
#print axioms TorusCharacter.exact_mem
#print axioms TorusCharacter.eq_conductor
#print axioms TorusExact.conductor_center
#print axioms TorusExact.le_conductor_iff
#print axioms TorusExact.character_apply
#print axioms TorusExact.center_character
#print axioms TorusExact.exact_character
#print axioms TorusExact.exactEquiv
#print axioms TorusExact.natCast_mem
#print axioms TorusExact.torsion_iff
#print axioms TorusExact.torsionEquiv
#print axioms TorusExact.levelEquiv
#print axioms TorusExact.level_card
#print axioms TorusExact.exact_card_le
#print axioms TorusExact.torsionEquiv_apply
#print axioms TorusExact.of_torsion
#print axioms TorusMain.centerSum_eq
#print axioms TorusMain.uniform_iff
#print axioms TorusMain.uniform
#print axioms TorusMain.laws
#print axioms TorusMain.integrated
#print axioms TorusSum.mem_finiteCenters
#print axioms TorusSum.card_le
#print axioms TorusSum.sum
#print axioms TorusSum.wave_eq
#print axioms TorusSum.wave_shift
#print axioms TorusSum.block_eq
#print axioms TorusSum.block_shift
#print axioms TriangleApprox.triple
#print axioms TriangleApprox.compare
#print axioms TriangleApprox.arithmetic
#print axioms TriangleSum.fibers
#print axioms TriangleSum.bound
#print axioms UniformIntegral.approximate
#print axioms UnitDescent.pullback
#print axioms UnitDescent.eq
#print axioms UnitDescent.average_eq
#print axioms UnitDescent.block
#print axioms UnitRatio.fiber_count
#print axioms UnitRatio.fiber
#print axioms UnitRatio.bad_card
#print axioms UnitRatio.cover
#print axioms UnitRatio.estimate
#print axioms UnitRatio.bound
