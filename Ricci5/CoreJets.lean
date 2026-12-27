import Ricci5.CurvatureJets
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Quantitative bounds on two perturbations of a coordinate metric imply
convergence of its actual second jet at a fixed point in a rescaled chart.
The assembly identity need only hold in a spatial neighborhood of that point
for each sufficiently late time. -/

noncomputable section
open Filter Topology
namespace Ricci5

inductive SpatialJet (d : ℕ) where
  | value
  | first (i : Fin d)
  | second (i j : Fin d)

namespace SpatialJet
variable {d : ℕ}
local notation "D" => LocalMetric.partialDeriv

def eval (op : SpatialJet d) (f : CoordinateSpace d → ℝ) (p : CoordinateSpace d) : ℝ :=
  match op with
  | .value => f p
  | .first i => D f i p
  | .second i j => D (D f i) j p

private theorem partial_germ {f g : CoordinateSpace d → ℝ} {p : CoordinateSpace d}
    (i : Fin d) (h : f =ᶠ[𝓝 p] g) : D f i =ᶠ[𝓝 p] D g i :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ he => congrArg (fun A => A (Pi.single i 1)) he

theorem eval_congr (op : SpatialJet d) {f g : CoordinateSpace d → ℝ} {p : CoordinateSpace d}
    (h : f =ᶠ[𝓝 p] g) : op.eval f p = op.eval g p := by
  cases op with
  | value => exact h.eq_of_nhds
  | first i => exact (partial_germ i h).eq_of_nhds
  | second i j => exact (partial_germ j (partial_germ i h)).eq_of_nhds

theorem partial_differentiable {f : CoordinateSpace d → ℝ} {p : CoordinateSpace d}
    (h : ContDiffAt ℝ 2 f p) (i : Fin d) : DifferentiableAt ℝ (D f i) p :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (Pi.single i 1))

private theorem partial_add {f g : CoordinateSpace d → ℝ} {p : CoordinateSpace d}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin d) :
    D (fun y => f y + g y) i p = D f i p + D g i p := by
  simp only [LocalMetric.partialDeriv, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

theorem eval_add (op : SpatialJet d) {f g : CoordinateSpace d → ℝ} {p : CoordinateSpace d}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    op.eval (fun y => f y + g y) p = op.eval f p + op.eval g p := by
  cases op with
  | value => rfl
  | first i => exact partial_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)) i
  | second i j =>
    have he : D (fun y => f y + g y) i =ᶠ[𝓝 p] (fun y => D f i y + D g i y) := by
      filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hz
      exact partial_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)) i
    exact ((partial_germ j he).eq_of_nhds).trans
      (partial_add (partial_differentiable hf i) (partial_differentiable hg i) j)

end SpatialJet

/-- A pointwise consequence of a scaled coordinate C² estimate. All derivatives
are taken on the given error tensor in the unit chart. -/
structure JetBoundAt {d : ℕ} (p : CoordinateSpace d)
    (err : CoordinateSpace d → CoordinateMatrix d) (b : ℝ) : Prop where
  smooth : ∀ i j, ContDiffAt ℝ 2 (fun y => err y i j) p
  bound : ∀ (op : SpatialJet d) i j, |op.eval (fun y => err y i j) p| ≤ b

theorem MetricTwoJetLimit.of_weighted_assembly {d : ℕ} {ι : Type*} {l : Filter ι}
    {p : CoordinateSpace d} {g e h : ι → CoordinateSpace d → CoordinateMatrix d}
    {model : CoordinateSpace d → CoordinateMatrix d} {b c : ι → ℝ}
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun y => model y i j) p)
    (assembly : ∀ᶠ t in l, g t =ᶠ[𝓝 p] fun y => model y + e t y + h t y)
    (he : ∀ᶠ t in l, JetBoundAt p (e t) (b t)) (hh : ∀ᶠ t in l, JetBoundAt p (h t) (c t))
    (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0)) :
    MetricTwoJetLimit l (fun _ => p) p g model := by
  have component (i j : Fin d) :
      ∀ᶠ t in l, (fun y => g t y i j) =ᶠ[𝓝 p] fun y => model y i j + e t y i j + h t y i j :=
    assembly.mono fun _ ht => ht.mono fun _ hy => congrArg (fun A : CoordinateMatrix d => A i j) hy
  have reg (i j : Fin d) : ∀ᶠ t in l, ContDiffAt ℝ 2 (fun y => g t y i j) p := by
    filter_upwards [component i j, he, hh] with t ht hu hv
    exact (((hm i j).add (hu.smooth i j)).add (hv.smooth i j)).congr_of_eventuallyEq ht
  have lim (op : SpatialJet d) (i j : Fin d) :
      Tendsto (fun t => op.eval (fun y => g t y i j) p) l (𝓝 (op.eval (fun y => model y i j) p)) := by
    have hze : Tendsto (fun t => op.eval (fun y => e t y i j) p) l (𝓝 0) :=
      squeeze_zero_norm' (he.mono fun _ u => u.bound op i j) hb
    have hzh : Tendsto (fun t => op.eval (fun y => h t y i j) p) l (𝓝 0) :=
      squeeze_zero_norm' (hh.mono fun _ u => u.bound op i j) hc
    have hmconst : Tendsto (fun _ : ι => op.eval (fun y => model y i j) p) l
        (𝓝 (op.eval (fun y => model y i j) p)) := tendsto_const_nhds
    have hl := (hmconst.add hze).add hzh
    simp only [add_zero] at hl
    apply hl.congr'
    filter_upwards [component i j, he, hh] with t ht hu hv
    rw [op.eval_congr ht, op.eval_add ((hm i j).add (hu.smooth i j)) (hv.smooth i j),
      op.eval_add (hm i j) (hu.smooth i j)]
  constructor
  · intro i j
    exact ⟨lim .value i j, (reg i j).mono fun _ ht => ht.differentiableAt (by norm_num),
      (hm i j).differentiableAt (by norm_num), fun k => lim (.first k) i j⟩
  · intro k i j
    exact ⟨lim (.first k) i j, (reg i j).mono fun _ ht => SpatialJet.partial_differentiable ht k,
      SpatialJet.partial_differentiable (hm i j) k, fun m => lim (.second k m) i j⟩

end Ricci5
