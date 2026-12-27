import Ricci5.KummerPhysicalHomogeneity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Every surface point has either an active cap coordinate or a
regular lift. The same scalar normalizes the intrinsic size in both. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
variable {D : Geometry} {u f : OneForm} {t ν M : ℝ}


theorem size_nonneg (D : Geometry) (ν : ℝ) (w : OneForm) (y : Resolved) :
    0 ≤ size D.scale ν D.energy w y :=
  mul_nonneg (Real.rpow_nonneg (fourth_pos D.scale.ha y).le _) (Real.sqrt_nonneg _)

private theorem dual_scale (A : Mat) (v : R) (ht : 0≤t) :
    Dilation.dualLength A (t • v) = t * Dilation.dualLength A v :=
  Dilation.dualLength_mul A v ht

theorem Equations.size_smul (h : Equations D u f) (ht : 0≤t) (w : OneForm) (y : Resolved) :
    size D.scale ν D.energy (t • w) y = t * size D.scale ν D.energy w y := by
  obtain ⟨i,q,eq,hq⟩ := active_charts_cover D.scale.fit y
  cases i with
  | window z =>
    change y ∈ Ricci5.Kummer.exterior D.scale.S at hq
    obtain ⟨p,hp⟩ := Quotient.exists_rep (blowdown y)
    change quotientPoint p = blowdown y at hp
    have site : FlatSite D.scale y (wrap (Exterior.rep p)) := by
      rw [Exterior.wrap_rep]
      exact ⟨hp,hp.symm ▸ exterior_regular D.scale.hS hq,hq⟩
    rw [h.exterior.size_eq _ site,h.exterior.size_eq w site,cover_smul,
      Pi.smul_apply,dual_scale _ _ ht,mul_left_comm]
  | cap b i =>
    change chartParam b i q = y at eq
    rw [← eq,cap_size (h.cap.metric b i q),cap_size (u:=w) (h.cap.metric b i q)]
    simp only [CapBlowup.weighted,original_smul,Pi.smul_apply,dual_scale _ _ ht]
    ring

theorem Equations.scale_bound (h : Equations D u f) (ht : 0≤t) {w : OneForm}
    (hw : atWeight D ν w M) : atWeight D ν (t • w) (t * M) := by
  intro y
  rw [h.size_smul ht]
  exact mul_le_mul_of_nonneg_left (hw y) ht

def supSize (D : Geometry) (ν : ℝ) (w : OneForm) :=
  sSup (range (size D.scale ν D.energy w))

theorem sup_bound {w : OneForm} (b : ∃ M, atWeight D ν w M) :
    atWeight D ν w (supSize D ν w) := by
  obtain ⟨M,hM⟩ := b
  intro y
  exact le_csSup (show BddAbove (range (size D.scale ν D.energy w)) from ⟨M,forall_mem_range.mpr hM⟩) (mem_range_self y)

theorem near_sup {w : OneForm} {y : Resolved} (hy : 0 < size D.scale ν D.energy w y) :
    ∃ z, supSize D ν w / 2 < size D.scale ν D.energy w z := by
  by_contra! no
  have h : supSize D ν w ≤ supSize D ν w / 2 :=
    csSup_le ⟨_,mem_range_self y⟩ (forall_mem_range.mpr no)
  linarith [no y]

end Physical
end Ricci5.Kummer.Concentration
