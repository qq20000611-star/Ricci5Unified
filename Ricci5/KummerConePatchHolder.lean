import Ricci5.KummerSourceCover
import Ricci5.KummerPatchLength

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover uniform local Hölder control in a surface chart from the
weighted real coefficients of a cone patch. The same branch of the
punctured lift is used for the entire family. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Localize Schauder

theorem cone_patch_holder {P : BackgroundScale} {y : Resolved} {ν α r : ℝ}
    {u : ℕ → OneForm} {b : Tip} {i : Bool} {z : C2}
    (ha : 0 ≤ α) (hb : α ≤ 1) (h : ConeSite y b i r z)
    (hu : UniformHolderNear α (fun n => (SchauderPatch.cone b i r z).read P ν (u n))
      (SchauderPatch.cone b i r z).center) :
    ∃ G : SurfaceFrame y, UniformHolderNear α (fun n => representative (u n) G.index)
      G.parameter.val := by
  obtain ⟨hr,_,leadB,q,site,eq⟩ := h
  have hl : lead i (r • z) ≠ 0 := by
    rw [show lead i (r • z) = r • lead i z by cases i <;> rfl]
    exact smul_ne_zero hr.ne' (norm_pos_iff.mp (by linarith : 0 < ‖lead i z‖))
  have dom : encodeFlat i (r • z) ∈ affineDomain := eq.symm ▸ q.property
  refine ⟨⟨.cap b i,q,site⟩,?_⟩
  change UniformHolderNear α (fun n => representative (u n) (.cap b i)) q.val
  rw [← eq]
  apply lift_family_holder_recover ha hb hl dom
  let φ (p : C2) : E := r⁻¹ • coord p
  have sm : ContDiff ℝ 1 φ := (contDiff_const (c:=r⁻¹)).smul coord.contDiff
  have hit : φ (r • z) = (SchauderPatch.cone b i r z).center := by
    unfold φ
    rw [map_smul,inv_smul_smul₀ hr.ne']
    rfl
  rw [← hit] at hu
  have decode : ContDiff ℝ 1 (fun v : E => covectorOfComponents ((r^ν)⁻¹ • v)) :=
    covector_of_components_c1.comp ((contDiff_const (c:=(r^ν)⁻¹)).smul contDiff_id)
  apply ((hu.precomp ha (sm.contDiffAt (x:=r • z))).postcomp decode).congr
  have lc : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
  filter_upwards [lc.continuousAt.eventually_ne hl,
    (encode_analytic i hl).continuousAt.eventually (affineDomain_open.mem_nhds dom)] with p hp hd n
  change inLift (u n) b i p = covectorOfComponents
    ((r^ν)⁻¹ • (r^ν • lifted (u n) b (0 + r • (r⁻¹ • coord p))))
  rw [zero_add,smul_inv_smul₀ hr.ne',inv_smul_smul₀ (Real.rpow_pos_of_pos hr ν).ne',
    lifted_at (u n) b i hp hd]
  exact (covector_of_components _).symm

end Ricci5.Kummer.RealGeometry
