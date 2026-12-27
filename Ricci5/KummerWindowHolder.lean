import Ricci5.KummerTestHolder
import Ricci5.KummerDecodeHolder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In a torus window the test rows are the four real covector
components. The inverse coordinate map and the reconstruction of the
complex components preserve the local Hölder estimate. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight Schauder
open Concentration Concentration.Physical

theorem window_rep_holder {P : BackgroundScale} {u : OneForm} {ν α F h : ℝ}
    {x : E} {t : Torus} (ha : 0 < α) (_hb : α < 1)
    (src : SourceCharts P ν α u F) (hh : 0 < h) (h1 : h ≤ 1)
    (ad : Admissible P h (.window t)) (hx : x ∈ ball (0:E) h) :
    UniformHolderNear α (fun _ => representative u (.window t)) (complexCoordinates x) := by
  have rows : UniformHolderNear α (fun _ => patchForm P (.window t) (-(ν+2)) u)
      (complexCoordinates.symm (complexCoordinates x)) := by
    rw [Homeomorph.symm_apply_apply]
    exact test_holder src hh h1 ad hx
  have field := rows.precomp ha.le complex_coordinates_symm_c1.contDiffAt
  apply (field.postcomp covector_of_components_c1).congr
  refine Eventually.of_forall fun z _ => ?_
  change representative u (.window t) z = covectorOfComponents
    (coneComponent (representative u (.window t) (complexCoordinates (complexCoordinates.symm z))))
  rw [Homeomorph.apply_symm_apply,covector_of_components]

end Ricci5.Kummer.RealGeometry.Localize
