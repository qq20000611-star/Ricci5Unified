import Ricci5.KummerRenderDirection

/-! # Differentiating the trace of a connection with a separate first slot -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame V Ix} {g f : Jet V} {b d : ℝ → Sharp V} {x : V} {L : ℝ → Tri V ℝ}
  {H : Quad V ℝ}

theorem christ_rate (db : HasDerivAt b (derivInv (b 0) (g.d x)) 0)
    (dl : HasDerivAt L (H x) 0) (y : V) :
    HasDerivAt (fun t => christ (b t) (L t) y) (variation g (b 0) (L 0) H x y) 0 := by
  have k := (koszulL (V:=V)).hasFDerivAt.comp_hasDerivAt 0 dl
  have e := db.clm_comp (evald k y)
  change HasDerivAt (fun t => (b t).comp (koszulL (L t) y)) _ 0
  convert e using 1 <;> try rfl
  ext z
  simp only [variation,bundle3_apply,Function.comp_apply,add_apply,ContinuousLinearMap.comp_apply,
    derivInv_apply,map_sub,christ_apply]
  rw [sub_eq_neg_add]
  rfl

theorem traced (a : Frame V Ix)
    (db : HasDerivAt b (derivInv (b 0) (g.d x)) 0)
    (dl : HasDerivAt L (H x) 0) (dd : HasDerivAt d (derivInv (d 0) (f.d x)) 0) :
    HasDerivAt (fun t => Adjust.velocity a (d t) (b t) (L t))
      (Adjust.velocityD a f (d 0) g (b 0) (L 0) H x) 0 := by
  have t := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (christ_rate db dl (a.e i)).clm_apply (evald dd (a.l i)))
  simpa only [Adjust.velocity,Adjust.velocityD,Frame.trace,Finset.sum_add_distrib] using! t

end Ricci5.Render
