import Ricci5.KummerA3Liouville

/-! # Moment transport under local charts with escaping transverse shells -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace
open Function
variable {a : End N} {Z : N → E} {σ : ℝ}
variable {D : ℕ → Type*}

/-- Every fixed shell has a compatible chart eventually. Outside the
    comparison region only the original fibre mass estimate is used.
    The fields on N may be extended by zero, and the density factor
    is included in the test. -/
structure Transport (a : End N) (Z : N → E) (σ : ℝ)
    (f : ∀ n, D n → N → E) (free : ∀ n, D n → Prop) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  ν : ℕ → Measure Ω
  S : ℕ → ℕ → Set Ω
  sets : ∀ n j, MeasurableSet (S n j)
  disjoint : ∀ n, Pairwise (Disjoint on S n)
  q : ℕ → Ω → E
  w : ∀ n, D n → Ω → E
  Q : ℝ
  U : ℝ
  V : ℝ
  test : 0 ≤ Q
  field : 0 ≤ U
  bound : ∀ n d, ShellBounds (ν n) (S n) (q n) (w n d) σ Q U V
  constraint : ∀ n d, free n d → ∫ x in ⋃ j, S n j, ⟪q n x,w n d x⟫ ∂ν n = 0
  partition : Pairwise (Disjoint on a.S)
  pull : ℕ → N → E
  pull_bound : ∀ n d, ShellBounds a.μ a.S (pull n) (f n d) σ Q U a.V
  convergence : ∀ j, ∀ᵐ x ∂a.μ.restrict (a.S j), Tendsto (fun n => pull n x) atTop (𝓝 (Z x))
  chart : ∀ j, ∀ᶠ n in atTop, ∀ d,
    ∫ x in S n j, ⟪q n x,w n d x⟫ ∂ν n = ∫ x in a.S j, ⟪pull n x,f n d x⟫ ∂a.μ

theorem Transport.orthogonal {f : ∀ n, D n → N → E} {free : ∀ n, D n → Prop}
    (p : Transport a Z σ f free) (pos : 0 < σ)
    {d : ∀ n, D n} (h : ∀ n, free n (d n)) {φ : ℕ → ℕ} (hm : StrictMono φ)
    {u : N → E} (lim : ∀ x, Tendsto (fun n => f (φ n) (d (φ n)) x) atTop (𝓝 (u x))) :
    Orthogonal a Z u := by
  let := p.meas
  have bd (n) := p.pull_bound (φ n) (d (φ n))
  have hd (j) : ∀ᵐ x ∂a.μ.restrict (a.S j),
      Tendsto (fun n => p.pull (φ n) x) atTop (𝓝 (Z x)) :=
    (p.convergence j).mono fun _ hx => hx.comp hm.tendsto_atTop
  have hu (j) : ∀ᵐ x ∂a.μ.restrict (a.S j),
      Tendsto (fun n => f (φ n) (d (φ n)) x) atTop (𝓝 (u x)) := .of_forall lim
  have master := bounds_of_local_convergence bd hd hu
  have integ := master.integrable_union pos p.test p.field
  rw [a.cover,integrableOn_univ] at integ
  let mass := fun n j => ∫ x in p.S n j, ⟪p.q n x,p.w n (d n) x⟫ ∂p.ν n
  have zero (n) : ∑' j, mass n j = 0 :=
    (hasSum_integral_iUnion (p.sets n) (p.disjoint n)
      ((p.bound n (d n)).integrable_union pos p.test p.field)).tsum_eq.trans
        (p.constraint n (d n) (h n))
  have test (j) : Tendsto (fun n => mass (φ n) j) atTop
      (𝓝 (∫ x in a.S j, ⟪Z x,u x⟫ ∂a.μ)) := by
    have limj : Tendsto (fun n => ∫ x in a.S j, ⟪p.pull (φ n) x,f (φ n) (d (φ n)) x⟫ ∂a.μ)
        atTop (𝓝 (∫ x in a.S j, ⟪Z x,u x⟫ ∂a.μ)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun _ => p.Q / ((2:ℝ)^j)^4 * (p.U * ratio σ ^ j))
        (fun n => (bd n).measurable j) (integrableOn_const (a.finite j))
        (fun n => (bd n).pointwise p.test j)
      filter_upwards [hd j,hu j] with x ht hv using ht.inner hv
    exact limj.congr' ((hm.tendsto_atTop.eventually (p.chart j)).mono fun n hn =>
      (hn (d (φ n))).symm)
  have pass := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (ratio_pos σ).le (ratio_lt_one pos)).mul_left (p.Q*p.U*p.V))
    test (.of_forall fun n j => (norm_integral_le_integral_norm _).trans
      ((p.bound (φ n) (d (φ n))).norm_mass p.test p.field j))
  have whole := (hasSum_integral_iUnion a.sets p.partition
    (master.integrable_union pos p.test p.field)).tsum_eq
  rw [a.cover,setIntegral_univ] at whole
  simp only [whole,zero] at pass
  exact ⟨integ,tendsto_nhds_unique pass tendsto_const_nhds⟩

end Core
end Ricci5.Kummer.MovingCap
