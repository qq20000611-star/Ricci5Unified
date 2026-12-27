import Ricci5.KummerInsertionDilation

/-! # Exact weight of the inserted tensor in the rescaled product frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Insertion

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt Kummer.CapScale
open PeriodFrame (lift magnitude)
open ALE (Spin)
open CapWrite (put axes emission)
variable [FlatShape] {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

open ProductAtlas Kummer.AxisHeat Parametrix AtlasHeat
open BaseMetric (lateral height)
open CapLens (frame)
open CapWrite (column embed send)
variable {t l : ℝ} {x y : E} {i₀ : Tip} {f : BaseMetric.Path} {V : Tip → BaseMetric.Path}

omit [FlatShape] in
theorem lateral_scale (h : 0 < r) (x : E) :
    lateral (frame r x) = r⁻¹ • dilate r (lateral x) := by
  change (flat.symm (flat ((r⁻¹ • (lateral x).1,r • (lateral x).2),height x))).1 = _
  rw [flat.symm_apply_apply,dilate,Prod.smul_mk,smul_smul,_root_.sq,
    inv_mul_cancel_left₀ h.ne' r]

theorem fibre (h : 0 < r) (k : Mark.Band v) (d : Bool) (u : Spin) (p : C2) :
    (r^2:ℝ) • assign (frame r) (embed (put (r^2 • v) u d (dilate r p))) =
      embed (put v u d p) := by
  funext j
  have t (v : Spin) (q : C2) : Mark.Symm (put v u d q) := CapWrite.symmetric _ _ _ _
  rw [Pi.smul_apply,smul_eq_mul]
  have e (a : Fibre) : a j = value a (e j.val.1) (e j.val.2) := by simp
  rw [e (assign (frame r) _),e (embed (put v u d p)),assign_value,CapWrite.embed_value (t _ _),CapWrite.embed_value (t _ _),
    lateral_scale h,lateral_scale h,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    put_eq h k]
  field_simp

end Ricci5.Insertion
