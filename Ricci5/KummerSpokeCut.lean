import Ricci5.KummerSpokeVanish

/-! # The physical cutoff on every sufficiently wide observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spoke

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}
open Dial.Annulus (time place plane)
open BaseMetric (lateral)
open Reading (reach)
variable {F G : Focus a} {P : ∀ i, Probe (B i)} {Q : Probe a}
   {y : Y} {K h : ℝ} {q : C2} {X : ℕ → C2}

def Beyond (Q : Probe a) := exposure Q < 1/(128:ℝ)^2

theorem away (e : L.p.m = 1000) (m : z ∈ Convey.Zone) (d : Beyond Q) :
    128 * (atPoint Q m).mass < Q.radius^2 := by
  have k := paid e Q m
  have u : (atPoint Q m).mass^2 ≤ envelope Q :=
    k.trans (mul_le_of_le_one_right (envelope_pos Q).le
      (pow_le_one₀ (atPoint Q m).long.le (unit _)))
  have g := (div_lt_div_iff₀ (pow_pos Q.positive 4)
    (by norm_num : (0:ℝ)<128^2)).mp (show envelope Q / Q.radius^4 < 1/(128:ℝ)^2 from d)
  apply lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _)
  rw [mul_pow,←pow_mul,show 2*2=4 by norm_num]
  linarith only [g,u]

theorem distance {b₀ : Tip} (m : z ∈ Convey.Zone) (h : Outside.Above (place Q z) b₀ q) :
    Q.radius^2 ≤ flatNorm q := by
  have v := (Q.place m.2.le).trans h.rho.1
  exact (pow_le_pow_left₀ Q.positive.le v 2).trans_eq
    (Real.sq_sqrt (by rw [←Outside.norm q 0]; exact sq_nonneg _))

theorem Wide.beyond (d : Wide p P) (l : Tendsto (fun i => (B i).l) p (𝓝[>] 0)) :
    ∀ᶠ i in p, Beyond (P i) :=
  (d.thin l).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/128^2))

end Ricci5.Spoke
