import Ricci5.KummerScaledInterior
import Ricci5.KummerUniformInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform local bounds on compact subsets of each of the three limit
models. The same radius works at every centre of the compact set and for
all sufficiently small parameters. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric.ShiftedSlice
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric

theorem shrinking_of_small {P : ℕ → BackgroundScale} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, SmallScale (P n) (e n)) :
    Shrinking (geometry ∘ P) := by
  refine ⟨squeeze_zero (fun n => (P n).ha.le) (fun n => (h n).1.le) he,
    squeeze_zero (fun n => (P n).hS.le) (fun n => (h n).2.1.le) he,?_⟩
  exact squeeze_zero (fun n => div_nonneg (sq_nonneg _) (P n).hS.le)
    (fun n => (h n).2.2.le) he

private structure Sample where
  P : BackgroundScale
  u : OneForm
  f : OneForm

private def admissible (ν α δ : ℝ) (a : Sample) : Prop :=
  SmallScale a.P δ ∧ Normalized a.P ν α a.u a.f

variable {ν α : ℝ} {K : Set E}

theorem uniform_cap (ha : 0<α) (hb : α<1) (lo : 0<ν) (hK : IsCompact K)
    (b : Tip) (i : Bool) :
    ∃ δ : ℝ, 0<δ ∧ ∀ P : BackgroundScale, SmallScale P δ →
      ∀ u f : OneForm, Normalized P ν α u f →
      ∀ p∈K, OnBall (realCap P (-ν) u b i) p δ α δ⁻¹ := by
  obtain ⟨δ,hδ,H⟩ := uniform_interior (α:=α) (admissible ν α)
    (fun a => realCap a.P (-ν) a.u b i) hK (by
      intro a e he _ h p _
      have shr := shrinking_of_small (P:=fun n => (a n).P) he (fun n => (h n).1)
      exact cap_interior (u:=fun n => (a n).u) (f:=fun n => (a n).f)
        ha hb lo shr (fun n => (h n).2) b i p)
  exact ⟨δ,hδ,fun P hP u f h => H ⟨P,u,f⟩ ⟨hP,h⟩⟩

theorem uniform_flat (ha : 0<α) (hb : α<1) (lo : 0<ν) (hK : IsCompact K)
    (sub : K ⊆ Exterior.domain) :
    ∃ δ : ℝ, 0<δ ∧ ∀ P : BackgroundScale, SmallScale P δ →
      ∀ u f : OneForm, Normalized P ν α u f →
      ∀ p∈K, OnBall (onCover u) p δ α δ⁻¹ := by
  obtain ⟨δ,hδ,H⟩ := uniform_interior (α:=α) (admissible ν α)
    (fun a => onCover a.u) hK (by
      intro a e he _ h p hp
      have shr := shrinking_of_small (P:=fun n => (a n).P) he (fun n => (h n).1)
      exact flat_interior (u:=fun n => (a n).u) (f:=fun n => (a n).f)
        ha hb lo shr (fun n => (h n).2) p (sub hp))
  exact ⟨δ,hδ,fun P hP u f h => H ⟨P,u,f⟩ ⟨hP,h⟩⟩

theorem uniform_cone (ha : 0<α) (hb : α<1) (lo : 0<ν) (hK : IsCompact K)
    (sub : K ⊆ punctured) (b : Tip) :
    ∃ δ : ℝ, 0<δ ∧ ∀ P : BackgroundScale, SmallScale P δ →
      ∀ u f : OneForm, Normalized P ν α u f →
      ∀ r : ℝ, 0<r → r<δ → P.a/r<δ →
      ∀ p∈K, OnBall (Dilation.form 0 r (lifted u b) (r ^ ν)) p δ α δ⁻¹ := by
  let ok (δ : ℝ) (a : Sample × ℝ) : Prop :=
    admissible ν α δ a.1 ∧ 0<a.2 ∧ a.2<δ ∧ a.1.P.a/a.2<δ
  obtain ⟨δ,hδ,H⟩ := uniform_interior (α:=α) ok
    (fun a => Dilation.form 0 a.2 (lifted a.1.u b) (a.2 ^ ν)) hK (by
      intro a e he _ h p hp
      have shr := shrinking_of_small (P:=fun n => (a n).1.P) he (fun n => (h n).1.1)
      have pos := fun n => (h n).2.1
      have hr : Tendsto (fun n => (a n).2) atTop (𝓝 0) :=
        squeeze_zero (fun n => (pos n).le) (fun n => (h n).2.2.1.le) he
      have ht : Tendsto (fun n => (a n).1.P.a/(a n).2) atTop (𝓝 0) :=
        squeeze_zero (fun n => (div_pos (a n).1.P.ha (pos n)).le) (fun n => (h n).2.2.2.le) he
      exact cone_interior (u:=fun n => (a n).1.u) (f:=fun n => (a n).1.f)
        ha hb lo shr (fun n => (h n).1.2) b _ hr pos ht p (sub hp))
  exact ⟨δ,hδ,fun P hP u f h r rp hr ht => H (⟨P,u,f⟩,r) ⟨⟨hP,h⟩,rp,hr,ht⟩⟩

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
