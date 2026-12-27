import Ricci5.KummerFluxAlgebra

/-! # Convergence of bilinear forms detected on any finite frame -/
set_option maxHeartbeats 180000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)
open Pencil (Sheet Stroke Input Positive)
variable {G H : Input C2} {g h : Jet Room} {b : Sharp Room} {s r : ℝ}
    {u w : Stroke} {K : Sheet C2} {p : C2} {x y : Room}
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {M : Reduction.Model D} {e : D} {c : D × ℝ}
    {I : Type} {f : Filter I} {P : I → D × ℝ} {V : I → Jet Room} {ε : I → ℝ}

variable {F : I → Form Room} {A : I → Sharp Room}
open Filter

theorem apply_frame {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : I → Room →L[ℝ] W} (d : ∀ i, ∃ v, Tendsto (fun n => U n (frame.e i)) f (𝓝 v)) :
    ∃ v, Tendsto U f (𝓝 v) := by
  choose b h using d
  let q := fun k : Ix → W => ∑ i, (frame.l i).smulRight (k i)
  have c : Continuous q := by
    exact continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ Room W (frame.l i)).continuous.comp (continuous_apply _)
  have j : Tendsto (fun n i => U n (frame.e i)) f (𝓝 b) := tendsto_pi_nhds.mpr h
  refine ⟨q b,(c.continuousAt.tendsto.comp j).congr' ?_⟩
  filter_upwards with n
  apply ContinuousLinearMap.ext
  intro v
  simpa only [Function.comp_apply,q,sum_apply,ContinuousLinearMap.smulRight_apply,map_sum,map_smul]
    using congrArg (U n) (frame.expand v)

theorem contraction (d : ∀ x y, ∃ v, Tendsto (fun n => F n x y) f (𝓝 v))
    (a : Tendsto A f (𝓝 b)) :
    ∃ v, Tendsto (fun n => ∑ i, ∑ j, F n (A n (frame.l i)) (A n (frame.l j)) *
      F n (frame.e i) (frame.e j)) f (𝓝 v) := by
  obtain ⟨P,t⟩ := apply_frame (U:=F) (fun i =>
    apply_frame (U:=fun n => F n (frame.e i)) fun j => d _ _)
  let k (p : Form Room × Sharp Room) := ∑ i, ∑ j,
      p.1 (p.2 (frame.l i)) (p.2 (frame.l j)) * p.1 (frame.e i) (frame.e j)
  have c : Continuous k := by
    unfold k
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)).clm_apply
        (continuous_snd.clm_apply continuous_const)).mul
        ((continuous_fst.clm_apply continuous_const).clm_apply continuous_const)
  have l := (c.continuousAt (x:=(P,b))).tendsto.comp (t.prodMk_nhds a)
  exact ⟨k (P,b),l⟩

end Ricci5.Flux
