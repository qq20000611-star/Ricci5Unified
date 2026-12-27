import Ricci5.KummerGlobalQuadraticForcing
import Ricci5.KummerScalarForcingAlgebra
import Ricci5.KummerHessianEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Polarization with one rescaled input gives a genuine Lipschitz
estimate for the nonlinear determinant in the same all-chart norm.
The full variation retains the mixed term. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

theorem nonlinear_increment_bound {P : BackgroundScale} {δ α K : ℝ}
    (quad : ∀ {v : Resolved → ℝ}, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) v → ∀ {B : ℝ}, 0≤B →
      ScalarForcingBound P δ α (mongeLinear P v) B → ScalarForcingBound P δ α (mongeDensity P v 0) (K*B^2))
    {f u : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f)
    (hu : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) u) {S D : ℝ} (hS : 0<S) (hD : 0<D)
    (fb : ScalarForcingBound P δ α (mongeLinear P f) S) (ub : ScalarForcingBound P δ α (mongeLinear P u) D) :
    ScalarForcingBound P δ α (fun x => mongeDensity P (fun y => f y+u y) 0 x-mongeDensity P f 0 x)
      (K*(4*S+D)*D) := by
  let t := D/S
  have tp : 0<t := div_pos hD hS
  have ts : t*S=D := div_mul_cancel₀ D hS.ne'
  let v (s : ℝ) := fun y => t*f y+s*u y
  have smooth (s : ℝ) : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (v s) :=
    ((show ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ => t*z) by fun_prop).contMDiff.comp hf).add
      ((show ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ => s*z) by fun_prop).contMDiff.comp hu)
  have estimate (s : ℝ) (unit : |s|=1) :
      ScalarForcingBound P δ α (mongeDensity P (v s) 0) (K*(2*D)^2) := by
    apply quad (smooth s) (by positivity)
    have leq : mongeLinear P (v s)=(fun y => t*mongeLinear P f y+s*mongeLinear P u y) :=
      funext (mongeLinear_combine P hf hu t s)
    rw [leq]
    simpa only [abs_of_pos tp,unit,one_mul,ts,two_mul] using fb.combine ub t s
  have b := (estimate 1 abs_one).difference (estimate (-1) (by norm_num))
  have fact : (fun y => 1/(2*t)*(mongeDensity P (v 1) 0 y-mongeDensity P (v (-1)) 0 y))=
      mixedDensity P f u := by
    funext y
    change 1/(2*t)*(mongeDensity P (fun z => t*f z+1*u z) 0 y-
      mongeDensity P (fun z => t*f z+(-1)*u z) 0 y)=_
    rw [monge_two_potentials P hf hu,monge_two_potentials P hf hu]
    field_simp [tp.ne'] <;> ring
  have mixedBd := b.rescale (1/(2*t))
  change ScalarForcingBound P δ α _ (|1/(2*t)| *(K*(2*D)^2+K*(2*D)^2)) at mixedBd
  rw [fact] at mixedBd
  have rate : |1/(2*t)| *(K*(2*D)^2+K*(2*D)^2)=4*K*S*D := by
    rw [abs_of_pos (by positivity : 0<1/(2*t))]
    dsimp only [t]; field_simp [hD.ne',hS.ne'] <;> ring
  rw [rate] at mixedBd
  have output := mixedBd.combine (quad hu hD.le ub) 1 1
  simp only [one_mul,abs_one] at output
  have sum : (fun x => mongeDensity P (fun y => f y+u y) 0 x-mongeDensity P f 0 x)=
      (fun x => mixedDensity P f u x+mongeDensity P u 0 x) := by
    funext x; unfold mixedDensity; ring
  rw [sum,show K*(4*S+D)*D=4*K*S*D+K*D^2 by ring]
  exact output

theorem global_nonlinear_lipschitz {α : ℝ} (hα : 0<α) (hsα : 368*α≤1) :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ {f u : Resolved → ℝ}, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f →
      ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) u → ∀ {S D : ℝ}, 0<S → 0<D →
      ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P f) S →
      ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P u) D →
      ScalarForcingBound P (-(1/4):ℝ) α
        (fun x => mongeDensity P (fun y => f y+u y) 0 x-mongeDensity P f 0 x) (K*(4*S+D)*D/R^21) := by
  obtain ⟨r,K,hr,hK,q⟩ := global_quadratic_forcing hα hsα
  refine ⟨r,K,hr,hK,?_⟩
  intro R hR P ha hS f u hf hu S D sp dp fB uB
  let K' := K/R^21
  have quad {v : Resolved → ℝ} (hv : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) v)
      {B : ℝ} (bp : 0≤B) (vb : ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P v) B) :
      ScalarForcingBound P (-(1/4):ℝ) α (mongeDensity P v 0) (K'*B^2) := by
    rw [show K'*B^2=K*B^2/R^21 by dsimp [K']; ring]
    exact q R hR P ha hS hv bp vb
  rw [show K*(4*S+D)*D/R^21=K'*(4*S+D)*D by dsimp [K']; ring]
  exact nonlinear_increment_bound quad hf hu sp dp fB uB

end Ricci5.Kummer.Variational
