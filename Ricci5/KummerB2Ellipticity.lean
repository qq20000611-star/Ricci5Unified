import Ricci5.KummerB2Differentiate
import Mathlib.Topology.Instances.Matrix

/-! # Limits of normalized chart metrics stay positive definite -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

variable {G : Ω → X → Mx} {A : Ω → X → Coeff} {u v F : Ω → X → X}

theorem matrix_subseq (g : ℕ → Mx) (K : ℝ) (h : ∀ n i j, |g n i j| ≤ K) :
    ∃ B : Mx, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 B) := by
  let b : IX → IX → ℝ := fun _ _ => K
  let k (n) (i j : IX) := g n i j
  have mem (n) : k n ∈ Icc (-b) b :=
    ⟨fun i j => (abs_le.mp (h n i j)).1,fun i j => (abs_le.mp (h n i j)).2⟩
  obtain ⟨B,_,φ,inc,lim⟩ := isCompact_Icc.tendsto_subseq mem
  exact ⟨.of B,φ,inc,lim⟩

theorem positive_limit {A B : Mx} {g : ℕ → Mx}
    (h : ∀ n, (g n).PosDef) (a : Tendsto g atTop (𝓝 A))
    (b : Tendsto (fun n => (g n)⁻¹) atTop (𝓝 B)) : A.PosDef := by
  have inv : A * B = 1 := by
    refine tendsto_nhds_unique (a.mul b) ?_
    apply tendsto_const_nhds.congr
    exact fun n => (Matrix.mul_nonsing_inv (g n) (isUnit_iff_ne_zero.mpr (h n).det_pos.ne')).symm
  have sym : A.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    refine tendsto_nhds_unique ((continuous_id.matrix_transpose.tendsto A).comp a) ?_
    apply a.congr
    exact fun n => (Matrix.isHermitian_iff_isSymm.mp (h n).isHermitian).symm
  have pos : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg sym ?_
    intro x
    have c : Continuous (fun C : Mx => star x ⬝ᵥ C *ᵥ x) := by
      unfold dotProduct; simp only [Matrix.mulVec,dotProduct]; fun_prop
    exact ge_of_tendsto ((c.tendsto A).comp a)
      (Eventually.of_forall (fun n => (h n).posSemidef.dotProduct_mulVec_nonneg x))
  exact pos.posDef_iff_isUnit.mpr ⟨⟨A,B,inv,mul_eq_one_comm.mp inv⟩,rfl⟩

theorem ChartMetric.cluster (h : ChartMetric R G) (v : ℕ → Ω) {p}
    (hp : p ∈ ball (0:X) R) :
    ∃ A : Mx, A.PosDef ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => G (v (φ n)) p) atTop (𝓝 A) := by
  obtain ⟨r,hr,k⟩ := exists_between (mem_ball.mp hp)
  have fit : r ∈ Ioo (0:ℝ) R := ⟨dist_nonneg.trans_lt hr,k⟩
  have rp := mem_closedBall.mpr hr.le
  obtain ⟨K,_,e⟩ := Val.finite (fun ij : IX × IX => (h.entries ij.1 ij.2).val) fit
  obtain ⟨L,_,b⟩ := Val.finite (fun ij : IX × IX => (h.inverse ij.1 ij.2).val) fit
  obtain ⟨A,φ,f,a⟩ := matrix_subseq (fun n => G (v n) p) K
    (fun n i j => e (i,j) _ _ rp)
  obtain ⟨B,ψ,g,t⟩ := matrix_subseq (fun n => (G (v (φ n)) p)⁻¹) L
    (fun n i j => b (i,j) _ _ rp)
  have l : Tendsto (fun n => G (v (φ (ψ n))) p) atTop (𝓝 A) := a.comp g.tendsto_atTop
  exact ⟨A,positive_limit (B:=B) (fun _ => h.positive _ p hp) l t,
    φ ∘ ψ,f.comp g,l⟩

end Ricci5.Kummer.AxialGauge
