import Ricci5.KummerCapLimitRead

/-! # Passing the affine overlap law to the ancient tensor -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLimit

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack)
open AxialRate (velocity accel first)
open Reframe (lift)
variable {U : Bool → J → Field} {F : J → Field} {x : E} {z : Y} {p₁ q : C2}
    {t r s u T M : ℝ} {V : ALE.Spin} {j : J} {d : Bool}

open Kummer.Main Heart Microscope
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f : ∀ i, Focus (w.index i)}
    {i₀ : Tip} {b : Bool} {t₀ : ℝ}

theorem convergence (k : Run w σ f V b T t₀)
    (h : t ∈ timeSet b T) (i₀ : Tip) (d : Bool) (u : ℝ) (q : C2) :
    Tendsto (fun i => live (fun j => Heart.field w σ f i₀ d j i) (place t u q)) p
      (𝓝 (live (solution w σ f i₀ d) (place t u q))) :=
  tendsto_pi_nhds.mpr fun j => (k.converges (z:=place t u q) h i₀ d j).value

theorem change (k : Run w σ f V b T t₀) (h : t ∈ timeSet b T)
    (i₀ : Tip) (d : Bool) (u : ℝ) (a : q.1 ≠ 0) :
    live (solution w σ f i₀ d) (place t u q) = assign (jac q)
      (live (solution w σ f i₀ (!d)) (place t u (affineChange q))) := by
  have l := (assign (jac q)).continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (convergence k h i₀ (!d) u (affineChange q))
  refine tendsto_nhds_unique (convergence k h i₀ d u q) (l.congr' ?_)
  filter_upwards [Heart.entry w f q] with i m
  rw [Function.comp_apply,read,read,map_smul,Reframe.switch (Heart.positive i) m.1 a]
  rfl

theorem glued (k : Run w σ f V b T t₀) (i₀ : Tip) :
    Glued T (ancient w σ f b i₀) := by
  intro t l u d q h
  cases b
  · exact change k ⟨l,by simp⟩ _ _ _ h
  rcases lt_trichotomy t 0 with a|a|a
  · have g (d : Bool) (p : C2) : live (ancient w σ f true i₀ d) (place t u p) = 0 := by
      ext j; simp [live,ancient,Heart.extend,Heart.past,place,a.not_ge]
    rw [g,g,map_zero]
  · subst t
    have g (d : Bool) (p : C2) : live (ancient w σ f true i₀ d) (place 0 u p) = 0 := by
      ext j; simp [live,ancient,Heart.extend,Heart.past,place,k.trace rfl]
    rw [g,g,map_zero]
  have g (d : Bool) (p : C2) : live (ancient w σ f true i₀ d) (place t u p) =
      live (solution w σ f i₀ d) (place t u p) := by
    ext j; simp [live,ancient,Heart.extend,Heart.past,place,a.le]
  rw [g,g]
  exact change k ⟨l,fun _ => a⟩ _ _ _ h

end Ricci5.CapLimit
