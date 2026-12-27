import Ricci5.KummerHeartJets

/-! # Convergence of the full spatial operator in each core chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

def state (v : Spin) (z : Y) := Horizon.pair (metric 1 (v,0)) z.2

def packet (f : ∀ i, Focus (A i)) (σ : ℕ → ℝ) (z : Y) (i₀ : Tip) (d₀ : Bool) (i : ℕ) :=
  CapLens.data (view 1 (σ i) (scale f i) (base f i) i₀ d₀
    (Frozen.model fits (actual (f i) (σ i) (scale f i) z))) z

namespace Stamp
variable (m : Stamp w σ f v z)
include m

theorem law (i₀ : Tip) (d₀ : Bool) :
    Tendsto (packet f σ z i₀ d₀) p (𝓝 (state v z)) := by
  let q := (0:C2) + (1:ℝ) • lateral z.2
  have d := ((small w f).pow 2).mul_const (radiusSq q)
  have r := (small w f).mul_const (radiusSq q)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at d
  rw [zero_mul] at r
  have e := (m.band.smooth.continuousAt.tendsto.comp m.current).const_mul 64
  have u : Tendsto (fun i => (phase (f i) (σ i) (scale f i) z,(0:C2))) p (𝓝 (v,0)) :=
    m.current.prodMk_nhds tendsto_const_nhds
  have k := (Horizon.pair_smooth (CapLens.regular m.band 1 0 z.2)
    (CapLens.definite m.band 1 0 z.2)).continuousAt.tendsto.comp
      (u.prodMk_nhds tendsto_const_nhds)
  refine k.congr' ?_
  filter_upwards [d.eventually (gt_mem_nhds fits.pos),
      r.eventually_lt e (mul_pos (by norm_num) m.band.scale_pos)] with i a b
  have h : Mark.Band (actual (f i) (σ i) (scale f i) z) := (w.index i).valid.ready.band _ _
  have v₁ := scaled (p:=0) (x:=z.2) (R:=1) fits (positive (F₀:=f) i)
    h a b i₀ d₀ (σ i) (base f i) z.1
  rw [draw,one_mul] at v₁
  exact v₁.symm

end Stamp

end Ricci5.Heart
