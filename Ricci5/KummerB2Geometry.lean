import Ricci5.KummerB2Infinitesimal
import Ricci5.KummerB2Stokes

/-! # Realization of a marking by ordinary fixed charts and the volume density -/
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

open MeasureTheory
open Schauder.SecondOrder.Change
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ρ : Radii a M.s}
  {P : M.Volumes U ρ Y}

def raw (M : Marking A Ω m) (w p i x) := M.s w i ^ 2 • M.G w p i x

/-- The marking represents the physical metric, volume and one-forms in a
fixed smooth atlas. The last two conditions describe extension of values
at one or two distinct points by smooth sections. -/
structure Geometry (P : M.Volumes U ρ Y) where
  cover : ∀ w, Cover A.R (P.site w)
  metric : ∀ w i k x, x ∈ ball (0:X) A.R →
    (cover w).chart i x ∈ (cover w).patch k → ∀ p ∈ U.dom w,
      M.raw w p i x =
        Local.pb ((cover w).Tr i k) (M.raw w p k) x
  form : ∀ w i k x, x ∈ ball (0:X) A.R →
    (cover w).chart i x ∈ (cover w).patch k → ∀ v,
      M.cov w i v x = pullForm ((cover w).Tr i k) (M.cov w k v) x
  volume : ∀ w p, p ∈ U.dom w →
    (cover w).Volume (M.raw w p) (P.μ w) (M.jac P.site w p)
  onto : ∀ w i x, x ∈ ball (0:X) A.R → ∀ b, ∃ v, M.cov w i v x = b
  separate : ∀ w i x, x ∈ ball (0:X) A.R → ∀ k y, y ∈ ball (0:X) A.R →
    (cover w).chart i x ≠ (cover w).chart k y → ∀ b d, M.Pair w i x k y b d

namespace Geometry
variable (Q : Geometry P)
include Q

theorem changes : M.Changes U := by
  intro w i x hx k y hy
  by_cases e : (Q.cover w).chart i x = (Q.cover w).chart k y
  · have o : (Q.cover w).chart i x ∈ (Q.cover w).patch k := ⟨_,hy,e.symm⟩
    have t : (Q.cover w).Tr i k x = y := by
      rw [Cover.Tr,Function.comp_apply,e,
        ((Q.cover w).chart k).left_inv ((Q.cover w).source _ hy)]
    right
    refine ⟨(Q.cover w).Tr i k,t,
      ((Q.cover w).transition i k x hx o).of_le (by simp),?_,?_⟩
    · filter_upwards [(Q.cover w).switch hx o] with z hz
      exact Q.metric w i k z hz.1 ⟨_,hz.2.1,hz.2.2.1⟩
    intro d
    obtain ⟨v,b⟩ := Q.onto w k y hy d
    have a := Q.form w i k x hx o v
    rw [pullForm,t,b] at a
    have r j : M.W 1 w j = M.cov w j := by rw [W,Real.rpow_one,cov]
    exact ⟨v,by rw [r,a]; rfl,by rw [r,b]⟩
  exact Or.inl (Q.separate w i x hx k y hy e)

theorem metric_law (c : Ω → Param m → ℝ) (w i k x) (h : x ∈ ball (0:X) A.R)
    (e : (Q.cover w).chart i x ∈ (Q.cover w).patch k) (p) (hp : p ∈ U.dom w) :
    M.fibre c w i p x =
      Local.pb ((Q.cover w).Tr i k) (M.fibre c w k p) x := by
  have f i z : M.fibre c w i p z = c w p • M.raw w p i z :=
    smul_comm _ _ _
  rw [f,Q.metric w _ _ _ h e p hp,Local.pb,Local.pb,f,Matrix.mul_smul,Matrix.smul_mul]

end Geometry
end Marking
end Ricci5.Kummer.AxialGauge
