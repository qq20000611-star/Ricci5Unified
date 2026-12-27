import Ricci5.KummerVoyageBound

/-! # Vanishing along every path staying away from the orbifold locus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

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
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}
namespace Path
variable (k : Path w σ g X)
include k

theorem exterior (a : Scene L c n) (v : Tendsto (rad X) p (𝓝 r)) (d : 0 < r) :
    Vanish w σ g X := by
  obtain ⟨t,_,u⟩ := ultra_compact (p:=p) (u:=σ) (isCompact_Icc (a:=0) (b:=duration L))
    (Eventually.of_forall fun i => Ico_subset_Icc_self (k.marked i))
  choose x₀ q h using fun i => Outside.reduce (X i)
  obtain ⟨x,_,f⟩ := ultra_compact (p:=p) (u:=x₀) (isCompact_closedBall _ _) (Eventually.of_forall q)
  have l : 0 < ρ x := by
    have b := (physical.radius.cont.tendsto x).comp f
    have e : ρ x = r := tendsto_nhds_unique b (v.congr' (Eventually.of_forall
      fun i => Outside.same_radius (h i).1))
    exact e.symm ▸ d
  obtain ⟨ε,m,b⟩ := k.margin
  have y : t ∈ Ioo 0 (duration L) := by
    have g := (v.pow 2).const_mul ε
    have q := le_of_tendsto_of_tendsto g u (Eventually.of_forall fun i => (b i).1)
    have s := le_of_tendsto_of_tendsto (u.add g) (tendsto_nhdsWithin_iff.mp w.time).1
      (Eventually.of_forall fun i => (b i).2)
    exact ⟨(mul_pos m (sq_pos_of_pos d)).trans_le q,(lt_add_of_pos_right _
      (mul_pos m (sq_pos_of_pos d))).trans_le s⟩
  obtain ⟨g₀,j⟩ := k.gain v d
  intro i
  have a₀ := j.mul ((Reading.detect w (CapLens.covers e) a i (u.prodMk_nhds f)
    ⟨y,l⟩).tends L.p.holder)
  rw [mul_zero] at a₀
  apply a₀.congr'
  filter_upwards with b
  exact congrArg (g b * ·) (Outside.agree (h b) (w.U b) (σ b) i).symm

end Path

end Ricci5.Voyage
