import Ricci5.KummerBoltSampleWeight

/-! # The physical focus is evaluated at its actual time, before taking the limit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltPass

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas (J Fibre Tensor live assign)
open EguchiHanson EguchiHanson.Link PeriodMoments.QuaternionFrame
open Microscope (Focus atTime angle)
open BoltSample (draw coeff weight)
open AxialFamily (patch fits)
open CapLimit (place)
open Heart (field solution ancient scale gain Run)
open scoped RealInnerProductSpace
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f : ∀ i, Focus (w.index i)}
    {T t M : ℝ} {V : ALE.Spin} {b : Bool} {i₀ : Tip} {d : Bool} {q : C2}
    {I : Type*} {l : Filter I} {ι : I → ℕ} {Y₀ : I → Y} {z : Y}

def spot (w : Optics.Batch (L:=L) e p n) (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i)) (i : ℕ) :=
  ((f i).t-σ i)/(scale f i)^2

theorem read (w : Optics.Batch (L:=L) e p n) (σ : ℕ → ℝ)
    (f : ∀ i, Focus (w.index i)) (i : ℕ) (i₀ : Tip) (d : Bool) (q : C2) :
    live (fun j => field w σ f i₀ d j i) (place (spot w σ f i) 0 q) =
      coeff c (f i) i₀ (w.U i) d q := by
  rw [CapLimit.read,spot,mul_div_cancel₀ _ (pow_ne_zero 2 (Heart.positive i).ne'),
    add_sub_cancel,mul_zero,add_zero]
  rfl

variable (k : Run w σ f V b T t)
include k

theorem limit (a : Tendsto ι l p) (v : Tendsto Y₀ l (𝓝 z))
    (r : z.1 ∈ Heart.timeSet b T) (i₀ : Tip) (d : Bool) :
    Tendsto (fun x => live (fun j => field w σ f i₀ d j (ι x)) (Y₀ x)) l
      (𝓝 (live (ancient w σ f b i₀ d) z)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have h : ancient w σ f b i₀ d j z = solution w σ f i₀ d j z := by
    cases b
    · rfl
    exact ite_eq_left (r.2 rfl).le
  change Tendsto (fun x => field w σ f i₀ d j (ι x) (Y₀ x)) l (𝓝 (ancient w σ f b i₀ d j z))
  rw [h,solution]
  have b₀ : Tendsto (fun x => (ι x,Y₀ x)) l ((p : Filter ℕ) ×ˢ 𝓝 z) := a.prodMk v
  have τ := ((k.control (z:=z) r i₀ d j).germ L.p.holder).comp b₀
  simpa only [Function.comp_def,Function.uncurry] using τ

theorem joint (a : Tendsto ι l p) {Q : I → C2} (v : Tendsto Q l (𝓝 q)) (i₀ : Tip) (d : Bool) :
    Tendsto (fun x => coeff c (f (ι x)) i₀ (w.U (ι x)) d (Q x)) l
      (𝓝 (live (ancient w σ f b i₀ d) (place t 0 q))) := by
  have u : Tendsto (fun x => place (spot w σ f (ι x)) 0 (Q x)) l (𝓝 (place t 0 q)) :=
    (k.age.spot.comp a).prodMk_nhds (ProductAtlas.flat.continuous.continuousAt.tendsto.comp
      (v.prodMk_nhds tendsto_const_nhds))
  exact (limit k a u k.member i₀ d).congr (fun x => read w σ f (ι x) i₀ d (Q x))

end Ricci5.BoltPass
