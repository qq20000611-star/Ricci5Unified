import Ricci5.KummerVoyageTouch

/-! # Compactness of the normal and axial offsets at the terminal event -/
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
namespace Touch
variable (k : Touch w σ g X δ r l)
include k

theorem angle : ∃ u, Tendsto (fun i => (fold (X i 0) - L.z) / δ i) p (𝓝 u) := by
  obtain ⟨C,_,b⟩ := k.bound
  have a := k.collapse.small.const_mul C
  rw [mul_zero] at a
  have h : Tendsto (size L σ X) p (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => (k.slow i).le) b a
  obtain ⟨M,d,l⟩ := proximity h k.marked
  refine ⟨_,ultra_bdd (M:=M*C) ?_⟩
  filter_upwards [b,l] with i m y
  rw [abs_div,abs_of_pos (k.scale i),div_le_iff₀ (k.scale i),mul_assoc]
  exact y.trans (mul_le_mul_of_nonneg_left m d.le)

theorem transverse :
    ∃ H : ℕ → C2, ∃ q : C2, Tendsto H p (𝓝 q) ∧ (∀ i, ∃ b, Above (X i) b (δ i • H i)) ∧
      0 < flatNorm q := by
  obtain ⟨H,q,h,v⟩ := Horizon.axis_limit p X δ k.pos k.scale
    ((k.ratio.eventually (ge_mem_nhds (lt_add_one r))).mono fun i a =>
      (div_le_iff₀ (k.scale i)).mp a)
  refine ⟨H,q,h,v,Real.sqrt_pos.mp (k.positive.trans_le ?_)⟩
  have a : Continuous (fun x : C2 => Real.sqrt (flatNorm x)) := by
    unfold flatNorm; fun_prop
  apply le_of_tendsto_of_tendsto k.ratio (a.continuousAt.tendsto.comp h)
  filter_upwards with i
  obtain ⟨_,f⟩ := v i
  have m := f.rho.1
  rw [Horizon.sqrt_scale (k.scale i),mul_comm] at m
  exact (div_le_iff₀ (k.scale i)).mpr m

end Touch

end Ricci5.Voyage
