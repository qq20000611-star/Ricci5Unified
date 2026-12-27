import Ricci5.KummerBundledMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The smooth tangent field obtained from a constant coordinate
vector in a real chart of the resolution. The total field is used
only over the source of the partial chart. -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm
variable (i : ChartIndex) [Nonempty i.domain]

def coordinateField (v : C2) (x : Resolved) : TangentSpace realModel x := by
  classical
  exact if h : x ∈ i.chart.source then
    (i.chart.left_inv h) ▸ mfderiv complexCoordinatesModel realModel i.chart.symm (i.chart x) v
    else 0

theorem coordinateField_eq (v : C2) {x : Resolved} (hx : x ∈ i.chart.source) :
    (⟨x,coordinateField i v x⟩ : TangentBundle realModel Resolved) =
      tangentMap complexCoordinatesModel realModel i.chart.symm
        (⟨i.chart x,v⟩ : TangentBundle complexCoordinatesModel C2) := by
  rw [coordinateField,dite_eq_left hx]
  exact (show ∀ (p : Resolved) (a : TangentSpace realModel p) (e : p=x),
      (⟨x,e ▸ a⟩ : TangentBundle realModel Resolved) = ⟨p,a⟩ by
    rintro p a rfl; rfl) _ _ _

theorem coordinateField_value (v : C2) (p : i.domain) :
    coordinateField i v (i.param p) = (realFrame (i.atParam p)).symm v := by
  rw [coordinateField,dite_eq_left (i.param_mem_source p)]
  change _ = mfderiv complexCoordinatesModel realModel i.chart.symm (i.chart (i.param p)) v
  exact (show ∀ (x : Resolved) (a : TangentSpace realModel x) (e : x=i.param p),
      (e ▸ a : TangentSpace realModel (i.param p)) =
        (show TangentSpace realModel (i.param p) from a) by
    intro x a e
    subst x
    rfl) _ _ _

theorem coordinateField_smooth (v : C2) (p : i.domain) :
    ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun x => (⟨x,coordinateField i v x⟩ : TangentBundle realModel Resolved)) (i.param p) := by
  let F := i.atParam p
  have cm : ContMDiffAt realModel complexCoordinatesModel (⊤ : ℕ∞) i.chart (i.param p) :=
    (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  let t : Resolved → TangentBundle complexCoordinatesModel C2 := fun x => ⟨i.chart x,v⟩
  have dt : ContMDiffAt realModel complexCoordinatesModel.tangent (⊤ : ℕ∞) t (i.param p) := by
    have pair : ContMDiffAt realModel (complexCoordinatesModel.prod complexCoordinatesModel) ∞
        (fun y => (i.chart y,v)) (i.param p) := cm.prodMk contMDiffAt_const
    unfold complexCoordinatesModel at pair
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at pair
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I:=𝓘(ℝ,C2))).contMDiffAt.comp _ pair
  have h := (realChart_symm_smooth F).contMDiffOn_tangentMapWithin (m:=(⊤ : ℕ∞))
    (by simp) F.chart.open_target.uniqueMDiffOn
  have o : IsOpen ((fun p : TangentBundle complexCoordinatesModel C2 => p.1) ⁻¹' F.chart.target) :=
    F.chart.open_target.preimage (FiberBundle.continuous_proj (F:=C2) (E:=TangentSpace complexCoordinatesModel))
  have a := (h.contMDiffAt (o.mem_nhds (show t (i.param p) ∈ _ from
    F.chart.map_source F.in_source))).comp _ dt
  apply a.congr_of_eventuallyEq
  filter_upwards [i.chart.open_source.mem_nhds (i.param_mem_source p)] with x hx
  rw [coordinateField_eq i v hx]
  exact (tangentMapWithin_eq_tangentMap (p:=t x)
    (F.chart.open_target.uniqueMDiffOn _ (i.chart.map_source hx))
    (((realChart_symm_smooth F).contMDiffAt
      (F.chart.open_target.mem_nhds (i.chart.map_source hx))).mdifferentiableAt (by simp))).symm

end Ricci5.Kummer.RealGeometry
