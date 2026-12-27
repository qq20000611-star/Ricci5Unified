import Ricci5.KummerA3BlockEnd
import Ricci5.KummerA3Liouville

/-! # The alternative stationary hypothesis from the parallel Hodge factorization -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace N] [BorelSpace N] [SecondCountableTopology N]
variable {a : End N} {T t c : ℝ}
variable {M : Operator a E}
variable {ι : Type*} [Fintype ι] {σ : ℝ} {u : N → E}

/-- The ordinary, square-integrable kernel condition. -/
structure Modes (M : Operator a E) (ι : Type*) [Fintype ι] where
  Z : ι → N → E
  regular : ∀ i, Continuous (Z i)
  spans : ∀ v : Lp E 2 a.μ, Graph (a:=a) M.L v 0 →
    ∃ r : ι → ℝ, ∀ᵐ x ∂a.μ, v x = ∑ i, r i • Z i x

/-- Coordinate form of the sufficient model hypotheses. H accommodates
    all first-order outputs. The chart and the constants can be chosen
    separately for each stationary field. -/
inductive Factorization (a : End N) (u : N → E) : Prop
  | data {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {W : N → H} {K : ℝ} (cont : Continuous W)
      (test : Green a u W) (chart : Blocks a u W F K)

variable [a.μ.IsOpenPosMeasure]

theorem Factorization.square (b : Factorization a u) (con : Continuous u)
    (bd : ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C * a.R x ^ (-σ)) : MemLp u 2 a.μ := by
  obtain ⟨C,hC⟩ := bd
  have core (x) (hx : a.R x = 1) : ‖u x‖ ≤ |C| := by
    simpa only [hx,Real.one_rpow,mul_one] using (hC x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (one_pos.le.trans (a.core x)) _))
  cases b with
  | @data H F _ _ _ _ W K cont test chart =>
    have hk := chart.positive
    have zero := test.vanish (by positivity) (chart.square (abs_nonneg _) core) cont
    have bound := chart.cube (abs_nonneg _) core zero
    let D := |C| + K*(16*(1024*(K+6*K^2))/3)
    apply (envelope_integrable a (σ:=1) one_pos (show 0 ≤ D by unfold D; positivity)).of_le
      con.aestronglyMeasurable
    refine ae_of_all _ fun x => (bound x).trans ?_
    change D / a.R x ^ 3 ≤ ‖D * a.R x ^ (-((1:ℝ)+2))‖
    rw [Real.rpow_neg (one_pos.le.trans (a.core x)),show (1:ℝ)+2 = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast,div_eq_mul_inv]
    exact le_abs_self _

theorem Modes.stationary (b : Modes M ι) (con : Continuous u)
    (bd : ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C * a.R x ^ (-σ))
    (eq : M.slice u 0) (factor : Factorization a u) :
    ∃ r : ι → ℝ, ∀ x, u x = ∑ i, r i • b.Z i x := by
  have mem := factor.square con bd
  have v : u =ᵐ[a.μ] mem.toLp u := mem.coeFn_toLp.symm
  have zero : (0 : N → E) =ᵐ[a.μ] ((0 : Lp E 2 a.μ) : N → E) := (Lp.coeFn_zero _ _ _).symm
  obtain ⟨r,hr⟩ := b.spans _ (M.graph eq v zero)
  have c : Continuous (fun x => ∑ i, r i • b.Z i x) :=
    continuous_finsetSum _ fun i _ => (b.regular i).const_smul _
  exact ⟨r,congrFun (Measure.eq_of_ae_eq (v.trans hr) con c)⟩

def Modes.kernel (b : Modes M ι) (σ : ℝ)
    (factor : ∀ f, Continuous f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * a.R x ^ (-σ)) →
      M.slice f 0 → Factorization a f) : Kernel M σ ι where
  Z := b.Z
  stationary f c h e := b.stationary c h e (factor f c h e)

end Core
end Ricci5.Kummer.MovingCap
