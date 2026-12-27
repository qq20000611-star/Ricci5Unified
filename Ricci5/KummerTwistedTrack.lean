import Ricci5.KummerTwistedPacket
import Ricci5.KummerHorizonAnnulus
import Ricci5.KummerMicroscopeTurning

/-! # Joint control and the non-flat limit at the two inner radii -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Twisted

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open Mark Collar
variable [FlatShape] {x y : E} {t r a b S T α η : ℝ} {q w : C2} {v u : Spin} {z : Y}

variable {p : Rotation} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → Rotation} {c : V → ℝ} {A B : V → C2} {l : V}

open ProductAtlas
open BaseMetric (stack lateral)
open Horizon (State packet pair)
open Outside (Above ρ)
open AtlasHeat Parametrix Cylinder Upgrade
variable {b₀ : Tip} {m : E}

open Microscope Panel
open Kummer.Main (Setup)
open Tracking (Track)
variable {I : Type*} {l₀ : Filter I} {L : Setup} {A₀ : I → Stage L}
    {f₀ : ∀ n, Focus (A₀ n)} {σ δ : I → ℝ} {τ : ℝ} {X : I → E} {q₀ : I → C2}

theorem track (s : Fits S) (h : Turning l₀ f₀ δ v η τ)
    (g : Grid l₀ f₀ σ δ T z)
    (j : ∀ᶠ y in joint l₀ T z, 0 < ρ (X y.1 + δ y.1 • y.2.2))
    (a : ∀ᶠ n in l₀, ∃ i, Above (X n) i (δ n • q₀ n))
    (k : Tendsto q₀ l₀ (𝓝 q)) (d : 0 < flatNorm (q+lateral z.2)) :
    Track l₀ T L.p.α (Horizon.fieldJet s
      (fun n => actual (f₀ n) (σ n) (δ n)) σ δ X) z (fixed ((v,η),τ,q) z) := by
  have u := ((g.track h.central).prod (Tracking.const h.outer T L.p.α z)).prod
    (Tracking.const (h.inner.prodMk_nhds k) T L.p.α z)
  apply Tracking.profile (m:=shape) L.p.holder u (regular_shape h.band d η τ)
    (definite h.band d η τ)
  have b := ((h.collapse.comp (joint_fst (T:=T) (z:=z))).pow 2).mul
    (Horizon.chart_coord k T z)
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_mul] at b
  filter_upwards [j,joint_fst.eventually a,joint_fst.eventually h.pos,
    b.eventually (gt_mem_nhds s.pos),b.eventually (gt_mem_nhds (sq_pos_of_pos coreRadius_pos))]
    with y w e r u₁ u₂
  obtain ⟨i,e⟩ := e
  apply packet_actual s ((A₀ y.1).valid.ready.band _ _) r (f₀ y.1).positive e w
  · rw [Annular.flatNorm_scale]; exact u₁
  rw [Annular.flatNorm_scale]; exact u₂

end Ricci5.Twisted
