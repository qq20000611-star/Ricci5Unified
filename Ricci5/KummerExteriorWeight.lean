import Ricci5.KummerExteriorCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The same fourth-power radius on the regular quotient and its lift
to a punctured neighbourhood of each half period. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone LocalMetric LocalMetric.ShiftedSlice ChartCompactness
namespace Exterior

open FibreWeight
def factor (a ν : ℝ) (t : Torus) := (a^4 + base (quotientPoint t)^2) ^ (ν/4)

theorem factor_limit {a : ℕ → ℝ} {t : ℕ → Torus} {p : Torus}
    (ha : Tendsto a atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 p)) (hp : p∈regularPart) (ν : ℝ) :
    Tendsto (fun n => factor (a n) ν (t n)) atTop (𝓝 (base (quotientPoint p) ^ (ν/2))) := by
  have pos := base_pos_regular (regular_of_not_half hp)
  have qcont : Continuous quotientPoint := continuous_quotient_mk'
  have q := (base_continuous.comp qcont).continuousAt.tendsto.comp ht
  have l := (ha.pow 4).add (q.pow 2)
  have h : Tendsto (fun n => factor (a n) ν (t n)) atTop
      (𝓝 ((0^4 + base (quotientPoint p)^2)^(ν/4))) :=
    l.rpow_const (Or.inl (add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos pos)).ne')
  rw [zero_pow (by decide : 4≠0),zero_add,← Real.rpow_natCast_mul pos.le] at h
  norm_num at h
  rwa [show (2:ℝ)*(ν/4)=ν/2 by ring] at h

theorem factor_pos {p : Torus} (hp : p ∈ regularPart) (a ν : ℝ) : 0<factor a ν p :=
  Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (by positivity)
    (sq_pos_of_pos (base_pos_regular (regular_of_not_half hp)))) _

def Bounds (a : ℕ → ℝ) (ν M : ℝ) (e : ℕ → ℝ) (m : ℕ → Source → Mat)
    (u : ℕ → Torus → Source) : Prop :=
  ∀ x ∈ domain, ∀ᶠ n in atTop,
    factor (a n) ν (wrap x) * Dilation.dualLength (m n x) ((fun n x => u n (wrap x)) n x) ≤ M ∧
    factor (a n) (ν+2) (wrap x) *
      Dilation.dualLength (m n x) (roughOne (m n) ((fun n x => u n (wrap x)) n) x) ≤ e n

variable {a e : ℕ → ℝ} {ν M c : ℝ} {m : ℕ → Source → Mat} {u : ℕ → Torus → Source}

theorem Bounds.subseq (h : Bounds a ν M e m u) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    Bounds (a ∘ φ) ν M (e ∘ φ) (m ∘ φ) (u ∘ φ) :=
  fun x hx => hm.tendsto_atTop.eventually (h x hx)

theorem Bounds.data (h : Bounds a ν M e m u)
    (ha : Tendsto a atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (flat : FlatControl domain c m) (reg : OpenC2Bounds domain ((fun n x => u n (wrap x)))) :
    FlatRoughData domain c m ((fun n x => u n (wrap x))) := by
  refine ⟨reg,flat,?_⟩
  intro x hx
  have w := factor_limit ha (t:=fun _ => wrap x) tendsto_const_nhds hx (ν+2)
  have t := he.div w (Real.rpow_pos_of_pos (base_pos_regular (regular_of_not_half hx)) _).ne'
  rw [zero_div] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ t
  filter_upwards [h x hx] with n hn
  exact (le_div_iff₀ (factor_pos hx _ _)).mpr ((mul_comm _ _).le.trans hn.2)

end Exterior
end Ricci5.Kummer.FlatHodge
