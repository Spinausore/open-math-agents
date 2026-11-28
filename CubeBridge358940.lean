import CubeRadii358940
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Convex.Basic

/-!
# Reduction of the corrected MO-358940 to the geometry of cube sections

Spinausore, assisted by Codex (gpt-6.2-sol).
-/

open MeasureTheory Set

namespace CubeRadii358940

private abbrev coordinates := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 10 => ℝ)

private def box : Set (Fin 10 → ℝ) := Icc (fun _ => -1 / 2) (fun _ => 1 / 2)

def unitCube : Set (EuclideanSpace ℝ (Fin 10)) := coordinates ⁻¹' box

theorem unitCube_isCompact : IsCompact unitCube :=
  coordinates.toHomeomorph.isCompact_preimage.2 isCompact_Icc

theorem unitCube_convex : Convex ℝ unitCube :=
  (convex_Icc _ _).linear_preimage coordinates.toLinearMap

theorem unitCube_interior_nonempty : (interior unitCube).Nonempty := by
  refine ⟨0, preimage_interior_subset_interior_preimage coordinates.continuous ?_⟩
  change coordinates 0 ∈ interior box
  rw [map_zero, box, ← pi_univ_Icc, interior_pi_set finite_univ]
  exact fun _ _ => by rw [interior_Icc]; norm_num

theorem unitCube_volume : volume unitCube = 1 := by
  have hMeasurable : MeasurableSet box := measurableSet_Icc
  rw [unitCube, PiLp.coe_continuousLinearEquiv,
    (PiLp.volume_preserving_ofLp (Fin 10)).measure_preimage hMeasurable.nullMeasurableSet,
    box, Real.volume_Icc_pi]
  have h : ENNReal.ofReal ((1 : ℝ) / 2 - -1 / 2) = 1 := by norm_num
  simp only [h, Finset.prod_const_one]

/-- The effective radius of an `n`-dimensional set of volume `v`. -/
noncomputable def effectiveRadius (n : ℕ) (v : ℝ) : ℝ :=
  (v / unitBallVolume n) ^ ((1 : ℝ) / n)

/-- Intrinsic volume of an affine hyperplane section of the cube. -/
noncomputable def sectionVolume (u : EuclideanSpace ℝ (Fin 10)) (t : ℝ) : ℝ :=
  (μHE[9] (unitCube ∩ {x | inner ℝ u x = t})).toReal

/-- The cube gives a counterexample once the two geometric inputs about slicing it are known. -/
theorem counterexample_of_cube_slicing
    (bound : ∀ u t, ‖u‖ = 1 → sectionVolume u t ≤ Real.sqrt 2)
    (attains : ∃ u t, ‖u‖ = 1 ∧ sectionVolume u t = Real.sqrt 2) :
    ∃ u t, ‖u‖ = 1 ∧ (∀ v s, ‖v‖ = 1 → sectionVolume v s ≤ sectionVolume u t) ∧
      effectiveRadius 9 (sectionVolume u t) < effectiveRadius 10 (volume unitCube).toReal := by
  obtain ⟨u, t, hu, hEq⟩ := attains
  refine ⟨u, t, hu, ?_, ?_⟩
  · intro v s hv
    rw [hEq]
    exact bound v s hv
  · rw [hEq, unitCube_volume, ENNReal.toReal_one]
    exact maximalSliceRadius_lt_cubeRadius

end CubeRadii358940
