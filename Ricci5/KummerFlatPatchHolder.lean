import Ricci5.KummerSourceCover
import Ricci5.KummerPatchLength

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A flat patch is a translated window on the torus cover. Translating
back and recovering the two complex components keeps the neighbourhood
and the Hölder constants common to the entire family. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight Schauder Localize
open Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem flat_patch_holder {P : BackgroundScale} {y : Resolved} {ν α : ℝ}
    {u : ℕ → OneForm} {x : E} (ha : 0 ≤ α) (_hb : α ≤ 1)
    (h : FlatSite P y (wrap x))
    (hu : UniformHolderNear α (fun n => (SchauderPatch.flat x).read P ν (u n))
      (SchauderPatch.flat x).center) :
    ∃ G : SurfaceFrame y,
      UniformHolderNear α (fun n => representative (u n) G.index) G.parameter.val := by
  obtain ⟨ey,reg,_⟩ := h
  let q := Physical.center (wrap x) reg
  have site : windowParam (wrap x) q = y :=
    eq_of_regular_blowdown ((center_eq (wrap x) reg).symm ▸ reg) ((center_eq (wrap x) reg).trans ey)
  refine ⟨⟨.window (wrap x),q,site⟩,?_⟩
  change UniformHolderNear α (fun n => representative (u n) (.window (wrap x))) (0:C2)
  let φ (z : C2) := x + complexCoordinates.symm z
  have hφ : ContDiff ℝ 1 φ := contDiff_const.add complex_coordinates_symm_c1
  have zero : complexCoordinates.symm (0:C2) = 0 := by
    apply complexCoordinates.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  have lift : UniformHolderNear α (fun n => onCover (u n)) (φ 0) := by
    rw [show φ 0 = x by simp only [φ,zero,add_zero]]
    exact hu
  apply ((lift.precomp ha hφ.contDiffAt).postcomp covector_of_components_c1).congr
  filter_upwards [(windowDomain_open _).mem_nhds (window_origin reg)] with z hz n
  change representative (u n) (.window (wrap x)) z =
    covectorOfComponents (coneComponent (torusCoeffs (u n) (wrap (x + complexCoordinates.symm z))))
  rw [FlatHodge.wrap_add,show wrap (complexCoordinates.symm z) = periods z from rfl,
    torusCoeffs_translated (u n) (wrap x) hz,covector_of_components]

end Ricci5.Kummer.RealGeometry
