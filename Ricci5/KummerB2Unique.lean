import Ricci5.KummerB2Bianchi
import Ricci5.KummerB2Gap

/-! # Intrinsic uniqueness on the marked compact surface -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m} {u v : Ω → Param m → V}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

variable [shape : FlatShape]

theorem separated (H : PhysicalAtlas A) (M : Marking A Ω m) : M.Separated := by
  intro w v e
  let u := M.idx w 0
  have k : H.weighted u 1 v 0 := by
    obtain ⟨C,_,b⟩ := H.source 1
    have a : A.Test 1 u v 0 := by
      have t (i x) (hx : x ∈ closedBall (0:X) (A.R/2)) : A.W 1 u i v x = 0 := by
        unfold u
        rw [M.weighted,W,Real.rpow_one]
        exact e i x (closedBall_subset_ball (half_lt_self A.pos) hx)
      refine ⟨le_rfl,fun j => ⟨le_rfl,fun i x hx => ?_,fun i x hx y hy => ?_⟩⟩
      · simp [t i x hx]
      simp [t i x hx,t i y hy]
    simpa only [mul_zero] using b u v 0 a
  exact H.faithful u (((H.realizes u v).eq_zero k).trans (map_zero _).symm)

omit shape in
theorem Separated.ext (s : M.Separated) (w) {v u : V}
    (e : ∀ i x, x ∈ ball (0:X) A.R → M.cov w i v x = M.cov w i u x) : v = u := by
  apply sub_eq_zero.mp
  apply s w
  intro i x hx
  rw [map_sub,Pi.sub_apply,e i x hx,sub_self]

omit shape in
theorem Correction.injective_lap (B : M.Correction U) (b : Scalar U a c)
    (w p) (hp : p ∈ U.dom w) : Function.Injective (M.lap c w p) := by
  intro x y e
  exact B.injective w p hp (smul_right_injective V (inv_pos.mpr (b.pos w p hp)).ne' e)

theorem intrinsic_ext (B : M.Correction U) (s : M.Separated)
    (b : Scalar U a c) (w p) (hp : p ∈ U.dom w) {u v : V}
    (d : ∀ i x, x ∈ ball (0:X) A.R →
      roughOne (M.fibre c w i p) (M.cov w i u) x =
      roughOne (M.fibre c w i p) (M.cov w i v) x) : u = v := by
  apply B.injective_lap b w p hp
  apply s.ext w
  intro i x hx
  rw [← b.rough M w p hp i u x hx,← b.rough M w p hp i v x hx]
  exact d i x hx

theorem Correction.unique (B : M.Correction U) (s : M.Separated) (b : Scalar U a c)
    (h : M.SmoothMetric U) (w p) (hp : p ∈ U.dom w) (l) (v : V) :
    M.Intrinsic c l w p v ↔ v = c w p • B.b l w p := by
  constructor
  · intro e
    exact intrinsic_ext B s b w p hp fun i x hx => (e i x hx).trans
      (B.intrinsic b h l w p hp i x hx).symm
  rintro rfl
  exact B.intrinsic b h l w p hp

theorem Correction.exists_unique (B : M.Correction U) (s : M.Separated) (b : Scalar U a c)
    (h : M.SmoothMetric U) (w p) (hp : p ∈ U.dom w) (l) :
    ∃! v, M.Intrinsic c l w p v :=
  ⟨_,B.intrinsic b h l w p hp,fun v => (B.unique s b h w p hp l v).mp⟩

end Marking
end Ricci5.Kummer.AxialGauge
