import Ricci5.KummerBoltPassMoment

/-! # The actual marked blow-up has zero value at every point of the terminal slice -/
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

variable (k : Run w σ f V b T t)
include k

theorem vanished (i₀ : Tip) (d : Bool) (u : ℝ) (q : C2) :
    live (ancient w σ f b i₀ d) (place t u q) = 0 := by
  obtain ⟨M,g⟩ := CapLimit.models k
  exact BoltProfile.vanish (g i₀) k.age.member (moment k i₀).some u d q

theorem terminal (a : z.1 = t) (i₀ : Tip) (d : Bool) :
    live (ancient w σ f b i₀ d) z = 0 := by
  obtain ⟨r,x⟩ := z
  obtain ⟨⟨q,u⟩,rfl⟩ := ProductAtlas.flat.surjective x
  change r = t at a
  subst r
  exact vanished k i₀ d u q

theorem zero (v : Tendsto Y₀ l (𝓝 z)) (a : z.1 = t)
    (h : Tendsto ι l p) (i₀ : Tip) (d : Bool) :
    Tendsto (fun x => live (fun j => field w σ f i₀ d j (ι x)) (Y₀ x)) l (𝓝 0) := by
  rw [←terminal k (z:=z) a i₀ d]
  exact limit k h v (a.symm ▸ k.member) i₀ d

theorem samples {Q : ℕ → C2} (v : Tendsto Q p (𝓝 q)) (i₀ : Tip) (d : Bool) :
    Tendsto (fun i => coeff c (f i) i₀ (w.U i) d (Q i)) p (𝓝 0) := by
  have l := joint k (ι:=id) tendsto_id v i₀ d
  rw [vanished k] at l
  exact l

end Ricci5.BoltPass
