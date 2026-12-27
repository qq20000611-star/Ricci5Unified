import Ricci5.KummerB3ActionEnergy

/-! # Uniform data and the energy bound in central units -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

variable {Ω : Type*} {a : Central Ω X} {i : ι} {β : κ → ℝ}
  {p : Axial → Matrix ι κ ℝ} {z : Ω → Axial} {c d : Ω → ℝ}
  {u : Ω → X → Point} {Z : Ω → X → Test}

/-- Ω indexes observations. For the scalar estimate Ω can be the
strip. For the scaled Hölder estimate take all pairs (centre,point in
its cylinder), with the fixed central frame on each cylinder. -/
structure Strip (a : Central Ω X) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : Axial → Matrix ι κ ℝ) (z : Ω → Axial) (i : ι) (β : κ → ℝ)
    (c d : Ω → ℝ) (u : Ω → X → Point) (Z : Ω → X → Test) where
  atPoint : ∀ n, Fibre (a.μ n) H p (z n) i β (c n) (d n) (u n) (Z n)
  data : Data a.domain (fun nx => u nx.1 nx.2)
  test : TestBound a.domain (fun nx => Z nx.1 nx.2)
  finite : ∀ n, IsFiniteMeasure (a.μ n)
  support : ∀ n, (a.μ n).IsOpenPosMeasure
  volume : ∃ V > 0, ∀ n, V ≤ (a.μ n).real univ
  compact : ∃ S, Chart S ∧ ∀ n, p (z n) ∈ S

namespace Strip
open Entries
variable (b : Strip a H p z i β c d u Z)

def speedDensity (n : Ω) (l : ι) (x : X) :=
  let h := b.atPoint n
  let f := action (h.dz.U 0 x) (rightQuaternion ((h.m.plus l).a x))
  pair f f

theorem normal_speed :
    ∃ B ≥ 0, ∀ n x, Size ((b.atPoint n).dz.U 0 x)
      (B * ((a.w n).M (a.s n x) / a.s n x)) := by
  have k : MatBig a.domain.z 1 (fun nx => (u nx.1 nx.2).m.b) :=
    fun l j => (b.data.background.inverse l j).big
  have g : MatBig a.domain.z (fun nx => a.domain.M nx / a.domain.s nx^1)
      (fun nx => (u nx.1 nx.2).m.S) := b.data.background.speed
  obtain ⟨K,hK,r⟩ := k.uniform
  obtain ⟨L,hL,t⟩ := g.uniform
  refine ⟨16*K*L,by positivity,?_⟩
  intro n x
  have bk : Size (u n x).m.b K := fun l j => by simpa using (r l j).value (n,x)
  have sl : Size (u n x).m.S (L*((a.w n).M (a.s n x)/a.s n x)) :=
    fun l j => by simpa only [pow_one] using! (t l j).value (n,x)
  have nn := (a.w n).M_nn ((a.shells n).range x)
  have sp := (a.w n).spos ((a.shells n).range x)
  rw [(b.atPoint n).z₁,mul_assoc (16*K)]
  exact pull_size ((b.atPoint n).test.normal x).frame bk (zero_le_one.trans hK) (by positivity) sl

variable [CompactSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X]

theorem energy_density :
    ∃ K ≥ 0, ∀ n l x, |a.ρ n x * b.speedDensity n l x| ≤
      K*((a.w n).M (a.s n x)/a.s n x)^2 := by
  obtain ⟨V,v,vol⟩ := b.volume
  obtain ⟨B,hB,k⟩ := b.normal_speed
  obtain ⟨D,r⟩ := a.density
  have hd := r.nonneg
  refine ⟨D*(512*(Real.sqrt (2/V))^2*B^2),by positivity,?_⟩
  intro n l x
  let := b.finite n
  let := b.support n
  have nn := (a.w n).M_nn ((a.shells n).range x)
  have sp := (a.w n).spos ((a.shells n).range x)
  have s := action_energy ((b.atPoint n).positive_size v (vol n) l x)
    (k n x) (Real.sqrt_nonneg _) (by positivity)
  rw [abs_mul]
  have q : |a.ρ n x| ≤ D := by simpa using r.value (n,x)
  exact (mul_le_mul q s (abs_nonneg _) hd).trans_eq (by ring)

theorem kinetic :
    ∃ K ≥ 0, ∀ n l, ‖(b.atPoint n).dz.C 0 ((b.atPoint n).m.A l)‖^2 ≤
      K*(a.rate n)^2 := by
  obtain ⟨K,k,r⟩ := b.energy_density
  have sh := shellConstant_pos (lt_min zero_lt_one a.positive)
  have hc := a.nn
  refine ⟨K*a.C*shellConstant (min 1 a.σ),by positivity,?_⟩
  intro n l
  let := a.finite n
  have j := (a.w n).integrate_energy (a.shells n) k (r n l)
  rw [Scales.δ,a.common n,← a.volume_integral (b.speedDensity n l)] at j
  rw [(b.atPoint n).energy,a.rate_square]
  exact (le_abs_self _).trans j

end Strip
end Ricci5.Kummer.Projection.Tensor
