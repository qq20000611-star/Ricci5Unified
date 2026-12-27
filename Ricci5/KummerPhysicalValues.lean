import Ricci5.KummerValueAt

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local component estimates on each of the three rescalings, obtained
from a single global bound on the weighted dual norm. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

variable {c d : Tip → ℝ} {C : ℝ}

theorem reindex_flat {Ω : Set R} {g : ℕ → R → Mat} {φ : ℕ → ℕ}
    (h : FlatCone.FlatControl Ω C g) (hφ : Tendsto φ atTop atTop) :
    FlatCone.FlatControl Ω C (g ∘ φ) := by
  intro K compact sub
  obtain ⟨t,ht,H⟩ := h K compact sub
  exact ⟨t ∘ φ,ht.comp hφ,hφ.eventually H⟩

theorem cap_values (L : Limits D c d C) (h : Shrinking D) (lo : 0<ν)
    (E : ∀ n, Equations (D n) (u n) (f n)) (B : ∀ n, atWeight (D n) ν (u n) 1)
    (b : Tip) (i : Bool) (p : R) :
    ValueAt p (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i))
      (fun n => realCap (D n).scale (-ν) (u n) b i) := by
  apply value_at
  intro φ hφ x hx
  have small : CapBlowup.SmallCorrection (fun n => (D (φ n)).scale) (c b)
      (fun n => (D (φ n)).cap b) := by
    intro j K compact
    obtain ⟨t,ht,H⟩ := L.cap b j K compact
    exact ⟨t ∘ φ,ht.comp hφ,hφ.eventually H⟩
  refine metric_value (v:=fun n => realCap (D (φ n)).scale (-ν) (u (φ n)) b i)
    (w:=fun _ => 1) (small.metric (h.ratio.comp hφ) i x p hx)
    tendsto_const_nhds one_pos ?_
  filter_upwards [small_radius (h.cap.comp hφ) hx] with n hn
  let P := (D (φ n)).scale
  let q : affineDomain := ⟨CapHodgeScale.linear P.a (coord.symm (x n)),hn⟩
  have val := (E (φ n)).cap.bound (B (φ n)) b i q
  rw [CapBlowup.weighted_eq P ν (u (φ n)) b i _ q (coord.symm (x n)) rfl,
    ContinuousLinearEquiv.apply_symm_apply] at val
  have fac : 1≤(1+fibreSquare (coord.symm (x n)))^(ν/4) :=
    Real.one_le_rpow (le_add_of_nonneg_right (fibreSquare_nonneg _)) (by positivity)
  exact (mul_le_mul_of_nonneg_right fac (Real.sqrt_nonneg _)).trans val

theorem cone_values (b : Tip) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n, 0<r n)
    (ratio : Tendsto (fun n => (D n).scale.a/r n) atTop (𝓝 0))
    (L : FlatCone.FlatControl punctured C (zoom r (fun n => (D n).cone b)))
    (E : ∀ n, Equations (D n) (u n) (f n)) (B : ∀ n, atWeight (D n) ν (u n) 1)
    (hp : p∈punctured) :
    ValueAt p (zoom r (fun n => (D n).cone b))
      (pull r ν (fun n => lifted (u n) b)) := by
  apply value_at
  intro φ hφ x hx
  refine metric_value (v:=pull r ν (fun n => lifted (u n) b) ∘ φ)
    ((reindex_flat L hφ).jets punctured_open hp hx)
    (FlatCone.Blowup.weight_limit (ratio.comp hφ) hp hx ν)
    (Real.rpow_pos_of_pos (FlatCone.mass_pos hp) _) ?_
  filter_upwards [shell_radius (hr.comp hφ) hx,hx.eventually (punctured_open.mem_nhds hp)] with n hn ne
  simp only [Function.comp_apply,zoom,pull,FlatCone.Blowup.length_scale (rp (φ n))]
  exact (E (φ n)).cone.pointwise (u (φ n)) (B (φ n)) b
    (smul_ne_zero (rp (φ n)).ne' (show x n≠0 from ne)) hn

theorem outer_values (L : Limits D c d C) (h : Shrinking D)
    (E : ∀ n, Equations (D n) (u n) (f n)) (B : ∀ n, atWeight (D n) ν (u n) 1)
    (hp : p∈Exterior.domain) :
    ValueAt p (fun n => (D n).flat) (fun n => onCover (u n)) := by
  classical
  apply value_at
  intro φ hφ x hx
  refine metric_value (v:=fun n => onCover (u (φ n)))
    ((reindex_flat L.flat hφ).jets Exterior.domain_open hp hx)
    (Exterior.factor_limit (h.cap.comp hφ) (continuous_wrap.continuousAt.tendsto.comp hx) hp ν)
    (Real.rpow_pos_of_pos (base_pos_regular (regular_of_not_half hp)) _) ?_
  have reg : quotientPoint (wrap p)∈regular := regular_of_not_half hp
  have hc : Continuous quotientPoint := continuous_quotient_mk'
  have lim := (hc.comp continuous_wrap).continuousAt.tendsto.comp hx
  let y (n : ℕ) := if hn : quotientPoint (wrap (x n))∈regular then
      windowParam (wrap (x n)) (center (wrap (x n)) hn) else windowParam (wrap p) (center (wrap p) reg)
  have hr : ∀ᶠ n in atTop, quotientPoint (wrap (x n))∈regular :=
    (hx.eventually (Exterior.domain_open.mem_nhds hp)).mono fun _ hv => regular_of_not_half hv
  have bl : Tendsto (fun n => blowdown (y n)) atTop (𝓝 (quotientPoint (wrap p))) := by
    apply lim.congr'
    filter_upwards [hr] with n hn
    rw [show y n = windowParam (wrap (x n)) (center (wrap (x n)) hn) by simp only [y,dif_pos hn]]
    exact (center_eq _ hn).symm
  filter_upwards [hr,exterior_of_regular_limit (P:=fun n => (D (φ n)).scale) (y:=y)
    (h.cut.comp hφ) reg bl] with n hn ext
  have site : FlatSite (D (φ n)).scale (y n) (wrap (x n)) := by
    refine ⟨?_,hn,ext⟩
    simp only [y,dif_pos hn]
    exact (center_eq _ hn).symm
  have v := B (φ n) (y n)
  rw [(E (φ n)).exterior.size_eq _ site] at v
  exact v

end Physical
end Ricci5.Kummer.Concentration
