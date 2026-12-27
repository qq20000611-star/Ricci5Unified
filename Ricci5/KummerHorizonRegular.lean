import Ricci5.KummerHorizonExterior

/-! # Regular centers of positive limiting radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Outside (ρ Above component close)
open Upgrade Cylinder Tracking
open Lens (inspectAll)
variable {d : Bool} {b₀ : Tip} {s : Fits S} {m : E} {Z : Y}

variable {I : Type*} {l : Filter I} {σ δ : I → ℝ} {V : I → Y → Spin}
  {X X' : I → E} {q₀ : I → C2}

namespace Zone
variable (zone : Zone l T α δ V z)
include zone

omit zone in
theorem change_center (h : Above x b₀ q) (e : 0 < r) (y : E) :
    Above y b₀ (r • r⁻¹ • (q+lateral (y-x))) := by
  rw [smul_inv_smul₀ e.ne']
  simpa only [add_sub_cancel] using h.add (y-x)

omit zone [FlatShape] in
theorem unwind (e : 0 < r) (x y : E) (q : C2) :
    r⁻¹ • (q+lateral (x-(x+r • y))) + lateral y = r⁻¹ • q := by
  rw [show x-(x+r • y) = -(r • y) by abel]
  simp only [lateral,map_neg,map_smul,Prod.fst_neg,Prod.smul_fst,smul_add,smul_neg,
    inv_smul_smul₀ e.ne']
  abel

theorem regular (s : Fits S) (σ : I → ℝ) (k : Tendsto X l (𝓝 x))
    (j : Tendsto δ l (𝓝 r)) (e : 0 < r) (w : 0 < ρ (x+r • z.2)) :
    Track l T α (fieldJet s V σ δ X) z frozen := by
  have f : Tendsto (fun p : I × Y => X p.1+δ p.1 • p.2.2) (joint l T z) (𝓝 (x+r • z.2)) :=
    (k.comp joint_fst).add ((j.comp joint_fst).smul (continuous_snd.continuousAt.tendsto.comp
      (joint_snd.mono_right nhdsWithin_le_nhds)))
  have g := f.eventually (Outer.physical.radius.cont.continuousAt.eventually (lt_mem_nhds w))
  rcases Outside.everywhere s w with h|⟨b₀,q,d,h⟩
  · exact zone.away s σ g (f.eventually ((regular_project w).fst.eventually
      ((Kummer.exterior_open S).eventually_mem h)))
  let q₀ := fun n => (δ n)⁻¹ • (q+lateral (X n - (x+r • z.2)))
  have t : Tendsto q₀ l (𝓝 (r⁻¹ • (q+lateral (x-(x+r • z.2))))) := by
    have c : Continuous fun y => q + lateral (y-(x+r • z.2)) := by unfold lateral; fun_prop
    exact (j.inv₀ e.ne').smul (c.continuousAt.tendsto.comp k)
  apply zone.chart s σ g (zone.pos.mono fun n a =>
    ⟨b₀,change_center (show Above _ _ _ from h.shift) a (X n)⟩) j t
  · rw [unwind e,Annular.flatNorm_scale]; exact mul_pos (sq_pos_of_pos (inv_pos.mpr e)) h.nonzero
  rw [unwind e,Annular.flatNorm_scale,←mul_assoc,←mul_pow,mul_inv_cancel₀ e.ne',one_pow,one_mul]
  exact h.small

end Zone

end Ricci5.Horizon
