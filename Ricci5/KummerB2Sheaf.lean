import Ricci5.KummerB2Marking

/-! # Gluing a differentiated section

A smooth array gives a section when its readings agree in every two
charts representing the same point. For a derivative we verify this
by closedness in a pair of finite-dimensional fibres. -/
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

def Glue (M : Marking A Ω m) :=
  ∀ (w : Ω) (b : ι → X → X),
    (∀ i j x, x ∈ ball (0:X) A.R → ContDiffAt ℝ ∞ (fun y => b i y j) x) →
    (∀ i x, x ∈ ball (0:X) A.R → ∀ k y, y ∈ ball (0:X) A.R →
      ∃ v, M.read w i v x = b i x ∧ M.read w k v y = b k y) →
    ∃ v, ∀ i x, x ∈ ball (0:X) A.R → M.read w i v x = b i x

theorem Glue.weighted (a : M.Glue) (w : Ω) (δ : ℝ) (b : ι → X → X)
    (sm : ∀ i j x, x ∈ ball (0:X) A.R → ContDiffAt ℝ ∞ (fun y => b i y j) x)
    (pair : ∀ i x, x ∈ ball (0:X) A.R → ∀ k y, y ∈ ball (0:X) A.R →
      ∃ v, M.W δ w i v x = b i x ∧ M.W δ w k v y = b k y) :
    ∃ v, ∀ i x, x ∈ ball (0:X) A.R → M.W δ w i v x = b i x := by
  let b' := fun i x => (M.s w i ^ δ)⁻¹ • b i x
  have e (i v x) : M.W δ w i v x = b i x ↔ M.read w i v x = b' i x :=
    (eq_inv_smul_iff₀ (Real.rpow_pos_of_pos (M.radius w i) δ).ne').symm
  simp_rw [e] at pair ⊢
  exact a w b' (fun i j x hx => contDiffAt_const.mul (sm i j x hx)) pair

def atPair (M : Marking A Ω m) (w : Ω) (δ : ℝ) (i : ι) (x : X) (k : ι) (y : X) :
    V →ₗ[ℝ] X × X where
  toFun v := (M.W δ w i v x, M.W δ w k v y)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem Glue.limit (a : M.Glue) (w : Ω) (δ : ℝ) (b : ι → X → X) (seq : ℕ → V)
    (sm : ∀ i j x, x ∈ ball (0:X) A.R → ContDiffAt ℝ ∞ (fun y => b i y j) x)
    (t : ∀ i x, x ∈ ball (0:X) A.R →
      Tendsto (fun n => M.W δ w i (seq n) x) atTop (𝓝 (b i x))) :
    ∃ v, ∀ i x, x ∈ ball (0:X) A.R → M.W δ w i v x = b i x := by
  apply a.weighted w δ b sm
  intro i x hx k y hy
  let T := M.atPair w δ i x k y
  have h : (b i x,b k y) ∈ LinearMap.range T :=
    (LinearMap.range T).closed_of_finiteDimensional.mem_of_tendsto
      ((t _ _ hx).prodMk_nhds (t _ _ hy)) (Eventually.of_forall fun n => ⟨seq n,rfl⟩)
  obtain ⟨v,hv⟩ := h
  exact ⟨v,congrArg Prod.fst hv,congrArg Prod.snd hv⟩

theorem Glue.differentiate (a : M.Glue) (w : Ω) (δ : ℝ) (p : Param m) (l : Fin m)
    (b : ι → X → X) (z : Param m → V)
    (sm : ∀ i j x, x ∈ ball (0:X) A.R → ContDiffAt ℝ ∞ (fun y => b i y j) x)
    (d : ∀ i j x, x ∈ ball (0:X) A.R →
      DifferentiableAt ℝ (fun q => M.W δ w i (z q) x j) p ∧
      D (fun q => M.W δ w i (z q) x j) l p = b i x j) :
    ∃ v, ∀ i x, x ∈ ball (0:X) A.R → M.W δ w i v x = b i x := by
  apply a.limit w δ b (fun n => (n:ℝ) • (z (p+(n:ℝ)⁻¹ • Pi.single l 1)-z p)) sm
  intro i x hx
  rw [tendsto_pi_nhds]
  intro j
  obtain ⟨k,hk⟩ := d i j x hx
  rw [← hk]
  simp only [map_smul,map_sub,Pi.smul_apply,Pi.sub_apply]
  exact k.hasFDerivAt.lim (Pi.single l 1) (c:=fun n : ℕ => (n:ℝ))
    (by simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)))

end Marking
end Ricci5.Kummer.AxialGauge
