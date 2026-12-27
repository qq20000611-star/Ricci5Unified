import Ricci5.KummerVoyageExterior

/-! # Observations which approach the terminal event on the radial scale -/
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
structure Touch (w : Batch (L:=L) e p n) (σ g : ℕ → ℝ) (X : ℕ → E)
    (δ : ℕ → ℝ) (r l : ℝ) : Prop extends Path w σ g X where
  collapse : Event.EndScale w δ l
  scale : ∀ i, 0 < δ i
  ratio : Tendsto (fun i => rad X i / δ i) p (𝓝 r)
  positive : 0 < r
  bound : ∃ C > 0, ∀ᶠ i in p, size L σ X i ≤ C * δ i

namespace Touch
variable (k : Touch w σ g X δ r l)
include k

theorem timing : ∃ t, t < -l^2 ∧
    Tendsto (fun i => (σ i - duration L) / δ i ^ 2) p (𝓝 t) := by
  obtain ⟨C,u,h⟩ := k.bound
  obtain ⟨t,_,v⟩ := ultra_compact (p:=p) (u:=fun i => (σ i - duration L) / δ i ^ 2)
    (isCompact_Icc (a:=-C^2) (b:=0)) (by
      filter_upwards [h] with i b
      have a := pow_le_pow_left₀ (k.slow i).le b 2
      rw [size,base_sq (k.marked i),mul_pow] at a
      rw [mem_Icc,le_div_iff₀ (sq_pos_of_pos (k.scale i)),div_le_iff₀ (sq_pos_of_pos (k.scale i))]
      constructor <;> linarith [(k.marked i).2,sq_nonneg (Mirror.q L.z (X i 0))])
  obtain ⟨ε,j,b⟩ := k.margin
  have a : t + ε*r^2 ≤ -l^2 := by
    apply le_of_tendsto_of_tendsto (v.add ((k.ratio.pow 2).const_mul ε)) (k.collapse.ratio.pow 2).neg
    filter_upwards with i
    rw [div_pow,div_pow,←neg_div,←mul_div_assoc,←add_div,(w.index i).squared]
    exact div_le_div_of_nonneg_right (by linarith [(b i).2]) (sq_nonneg _)
  exact ⟨t,(lt_add_of_pos_right _ (mul_pos j (sq_pos_of_pos k.positive))).trans_le a,v⟩

end Touch

end Ricci5.Voyage
