import Ricci5.KummerTips
import Ricci5.ProjectedForcing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Transport from one cap into a measured fibre. The insertion or the field
being tested may be supported on the caps while the test itself has a tail. -/
noncomputable section
open Set Function MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator
namespace Ricci5.Kummer
open PeriodMoments

structure CapOrbit {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  prototype : Set X
  measurable : MeasurableSet prototype
  translate : Tip → X ≃ᵐ X
  preserving : ∀ b, MeasurePreserving (translate b) μ μ
  disjoint : Pairwise (Disjoint on (fun b => translate b '' prototype))

namespace CapOrbit
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (C : CapOrbit μ)
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def caps : Set X := ⋃ b, C.translate b '' C.prototype

def Supported {V : Type*} [Zero V] (f : X → V) : Prop :=
  ∀ᵐ x ∂μ.restrict C.capsᶜ, f x = 0

/-- Pointwise changes of orthonormal frame are allowed on the copies. -/
def Transported (J : Tip → X → H →ₗᵢ[ℝ] E) (q : X → E) (u : X → H) : Prop :=
  ∀ b, ∀ᵐ x ∂μ.restrict C.prototype, q (C.translate b x) = J b x (u x)

theorem integral_copies {f g : X → ℝ} (hf : Integrable f μ) (hs : C.Supported f)
    (ht : ∀ b, ∀ᵐ x ∂μ.restrict C.prototype, f (C.translate b x) = g x) :
    ∫ x, f x ∂μ = 16 * ∫ x in C.prototype, g x ∂μ := by
  have meas (b : Tip) : MeasurableSet (C.translate b '' C.prototype) :=
    (C.translate b).measurableEmbedding.measurableSet_image' C.measurable
  have each (b : Tip) : ∫ x in C.translate b '' C.prototype, f x ∂μ =
      ∫ x in C.prototype, g x ∂μ :=
    ((C.preserving b).setIntegral_image_emb (C.translate b).measurableEmbedding f C.prototype).trans
      (integral_congr_ae (ht b))
  rw [← integral_add_compl (s := C.caps) (MeasurableSet.iUnion meas) hf,
    integral_eq_zero_of_ae hs, add_zero, caps, integral_iUnion_fintype meas C.disjoint (fun _ => hf.integrableOn)]
  simp only [each, Finset.sum_const, Finset.card_univ, card_tip, nsmul_eq_mul, Nat.cast_ofNat]

theorem inner_copies (J : Tip → X → H →ₗᵢ[ℝ] E)
    (q w : Lp E 2 μ) (u v : Lp H 2 (μ.restrict C.prototype))
    (hq : C.Transported J q u) (hw : C.Transported J w v) (hs : C.Supported w) :
    ⟪q,w⟫_ℝ = 16*⟪u,v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply C.integral_copies (L2.integrable_inner q w)
  · filter_upwards [hs] with x hx
    simp [hx]
  · intro b
    filter_upwards [hq b, hw b] with x hx hy
    rw [hx,hy,(J b x).inner_map_map]

theorem test_copies (J : Tip → X → H →ₗᵢ[ℝ] E) (q : Fin 3 → Lp E 2 μ) (w : Lp E 2 μ)
    (u : Fin 3 → Lp H 2 (μ.restrict C.prototype)) (v : Lp H 2 (μ.restrict C.prototype))
    (hq : ∀ i, C.Transported J (q i) (u i)) (hw : C.Transported J w v) (hs : C.Supported w) :
    testMap q w = (16:ℝ) • testMap u v := by
  funext i
  exact C.inner_copies J (q i) w (u i) v (hq i) hw hs

theorem gram_copies (J : Tip → X → H →ₗᵢ[ℝ] E) (q m : Fin 3 → Lp E 2 μ)
    (u v : Fin 3 → Lp H 2 (μ.restrict C.prototype))
    (hq : ∀ i, C.Transported J (q i) (u i)) (hm : ∀ j, C.Transported J (m j) (v j))
    (hs : ∀ j, C.Supported (m j)) : pairingMatrix q m = (16:ℝ) • pairingMatrix u v := by
  ext i j
  exact C.inner_copies J (q i) (m j) (u i) (v j) (hq i) (hm j) (hs j)

end CapOrbit
end Ricci5.Kummer
