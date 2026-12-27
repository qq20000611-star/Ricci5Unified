import Ricci5.KummerJunctionPrices

/-! # Vanishing of every open-time cap observation after recentering -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

open BaseMetric (height lateral)
variable {A : ∀ i, Core (w.index i)} {D : Core a}

theorem resize (D : Core a) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (c : ℝ) (U : Tensor) (j : J) :
    (D.reader c).view U j z =
    (multiplier c D h • assign (CapLens.frame (D.mass / (visit D h).mass))
      (BoltSample.coeff c (visit D h) D.b U D.d
        (CapScale.dilate (D.mass / (visit D h).mass) (site D z)))) j := by
  have k : 0 < SpanGauge.price c (visit D h) (visit D h).mass :=
    div_pos (visit D h).positive (Real.rpow_pos_of_pos (visit D h).pos _)
  rw [core_read D h,Reframe.resize (visit D h).positive (site_ok D d) rfl,
    BoltSample.coeff,map_smul,smul_smul,multiplier,div_mul_cancel₀ _ k.ne']
  rfl

theorem cores (w : Batch (L:=L) e p n) (A : ∀ i, Core (w.index i))
    (h : z.1 ∈ Ioo (0:ℝ) 1) (d : ‖z.2‖ ≤ 2) (j : J) :
    Tendsto (fun i => ((A i).reader c).view (w.U i) j z) p (𝓝 0) := by
  have m : z ∈ slab 1 := Ioo_subset_Icc_self h
  obtain ⟨r,a,l⟩ := ratio A m d
  obtain ⟨_,g⟩ := cost A m d
  obtain ⟨b,y⟩ := finite (p:=p) (fun i => (A i).b)
  obtain ⟨u,k⟩ := finite (p:=p) (fun i => (A i).d)
  obtain ⟨q,_,t⟩ := ultra_compact (p:=p) (u:=fun i => site (A i) z)
    (isCompact_closedBall (0:C2) 5) (Eventually.of_forall fun i => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact CapLens.moved L (A i).bound d)
  have e₀ : Continuous (fun w : ℝ × C2 => CapScale.dilate w.1 w.2) := by
    unfold CapScale.dilate; fun_prop
  have v := sample (room A h d) (e₀.continuousAt.tendsto.comp (l.prodMk_nhds t)) b u
  have n := move ((CapLens.frame_cont a).tendsto.comp l) v g
  apply (tendsto_pi_nhds.mp n j).congr'
  filter_upwards [y,k] with i h₁ h₂
  rw [resize (A i) m d,h₁,h₂]
  rfl

end Ricci5.Junction
