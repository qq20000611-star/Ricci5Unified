import Ricci5.KummerHorizonZone

/-! # Convergence to the Euclidean two-jet in exterior and punctured annulus windows -/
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

theorem away (s : Fits S) (σ : I → ℝ)
    (g : ∀ᶠ v in joint l T z, 0 < ρ (X v.1 + δ v.1 • v.2.2))
    (a : ∀ᶠ v in joint l T z,
      (Outside.project (X v.1 + δ v.1 • v.2.2)).1 ∈ Kummer.exterior S) :
    Track l T α (fieldJet s V σ δ X) z frozen := by
  apply (Tracking.const (v:=frozen) (a:=fun _ : I => frozen)
    (l:=l) tendsto_const_nhds T α z).congr _ rfl
  filter_upwards [g,a,zone.band] with v e m k
  exact (free_packet s k e m _).symm

theorem chart (s : Fits S) (σ : I → ℝ)
    (g : ∀ᶠ v in joint l T z, 0 < ρ (X v.1 + δ v.1 • v.2.2))
    (a : ∀ᶠ n in l, ∃ i, Above (X n) i (δ n • q₀ n))
    (j : Tendsto δ l (𝓝 r)) (k : Tendsto q₀ l (𝓝 q))
    (d : 0 < flatNorm (q+lateral z.2))
    (e : r^2*flatNorm (q+lateral z.2) < coreRadius^2) :
    Track l T α (fieldJet s V σ δ X) z frozen := by
  have v : (ProductAtlas.sq (landscape S (0,r,q) z.2)).PosDef := by
    rw [zero_landscape]; exact definite
  have r₀ : pair (landscape S (0,r,q)) z.2 = frozen := by rw [zero_landscape,pair_const]
  rw [←r₀]
  apply Tracking.profile (m:=landscape S) zone.fraction
    (zone.tracked.prod (Tracking.const (j.prodMk_nhds k) T α z)) (landscape_smooth S r d) v
  have h := chart_coord k T z
  have u := (j.comp (joint_fst (T:=T) (z:=z))).pow 2
  have f := zone.small.const_mul 128
  rw [mul_zero] at f
  filter_upwards [g,joint_fst.eventually a,zone.band,joint_fst.eventually zone.pos,
    f.eventually_lt h d,(u.mul h).eventually (gt_mem_nhds e)] with w p m j₀ h₀ d₁ e₁
  obtain ⟨i,m⟩ := m
  apply far_packet s j₀ h₀ m p
  · rw [Annular.flatNorm_scale,mul_comm ((δ w.1)^2)]
    rw [←mul_div_assoc] at d₁
    exact (div_lt_iff₀ (sq_pos_of_pos h₀)).mp d₁
  rw [Annular.flatNorm_scale]
  exact e₁

end Zone

end Ricci5.Horizon
