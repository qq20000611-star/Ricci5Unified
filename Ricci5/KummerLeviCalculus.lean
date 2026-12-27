import Ricci5.KummerCapCoframe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Directional Levi forms from ordinary second derivatives along a complex line.
The one-variable chain and product rules retain the derivative of the derivative. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.CapMetric
open CanonicalForm

def lineLevi (f : C2 → ℝ) (p v : C2) : ℝ :=
  (deriv (deriv fun t : ℝ => f (p+t • v)) 0+
   deriv (deriv fun t : ℝ => f (p+t • (Complex.I • v))) 0)/4

namespace LineJet

def HasJet (f : ℝ → ℝ) (x d e : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) ∧ g x=d ∧ HasDerivAt g e x

theorem HasJet.first {f x d e} (h : HasJet f x d e) : HasDerivAt f d x := by
  obtain ⟨g,hg,rfl,_⟩ := h
  exact hg.self_of_nhds

theorem HasJet.second {f x d e} (h : HasJet f x d e) : deriv (deriv f) x=e := by
  obtain ⟨g,hg,_,he⟩ := h
  have hfg : deriv f =ᶠ[𝓝 x] g := hg.mono (fun _ ht => ht.deriv)
  exact hfg.deriv_eq.trans he.deriv

theorem constant (c x : ℝ) : HasJet (fun _ => c) x 0 0 :=
  ⟨_,Eventually.of_forall (hasDerivAt_const · c),rfl,hasDerivAt_const x 0⟩

theorem identity (x : ℝ) : HasJet id x 1 0 :=
  ⟨_,Eventually.of_forall hasDerivAt_id,rfl,hasDerivAt_const x 1⟩

theorem HasJet.add {f g x a b c d} (hf : HasJet f x a b) (hg : HasJet g x c d) :
    HasJet (fun t => f t+g t) x (a+c) (b+d) := by
  obtain ⟨u,hu,rfl,du⟩ := hf
  obtain ⟨v,hv,rfl,dv⟩ := hg
  exact ⟨_,(hu.and hv).mono (fun _ h => h.1.add h.2),rfl,du.add dv⟩

theorem HasJet.mul {f g x a b c d} (hf : HasJet f x a b) (hg : HasJet g x c d) :
    HasJet (fun t => f t*g t) x (a*g x+f x*c) (b*g x+2*a*c+f x*d) := by
  obtain ⟨u,hu,rfl,du⟩ := hf
  obtain ⟨v,hv,rfl,dv⟩ := hg
  refine ⟨_,(hu.and hv).mono (fun _ h => h.1.mul h.2),rfl,?_⟩
  convert (du.mul hv.self_of_nhds).add (hu.self_of_nhds.mul dv) using 1
  ring

theorem HasJet.comp {f g x a b c d} (hg : HasJet g (f x) c d) (hf : HasJet f x a b) :
    HasJet (fun t => g (f t)) x (c*a) (d*a^2+c*b) := by
  obtain ⟨u,hu,rfl,du⟩ := hf
  obtain ⟨v,hv,rfl,dv⟩ := hg
  have hc := hu.self_of_nhds.continuousAt.tendsto.eventually hv
  refine ⟨fun t => v (f t)*u t,(hu.and hc).mono (fun t h => h.2.comp t h.1),rfl,?_⟩
  convert ((dv.comp x hu.self_of_nhds).mul du) using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

theorem logarithm {x : ℝ} (hx : 0<x) : HasJet Real.log x x⁻¹ (-(x^2)⁻¹) :=
  ⟨fun t => t⁻¹,(lt_mem_nhds hx).mono (fun _ h => Real.hasDerivAt_log h.ne'),rfl,hasDerivAt_inv hx.ne'⟩

def normLine (z v : ℂ) (t : ℝ) := Complex.normSq (z+t • v)
def normSlope (z v : ℂ) := 2*(star z*v).re

theorem normLine_jet (z v : ℂ) : HasJet (normLine z v) 0 (normSlope z v) (2*Complex.normSq v) := by
  have he : normLine z v=fun t : ℝ => Complex.normSq z+normSlope z v*t+Complex.normSq v*(t*t) := by
    funext t
    simp [normLine,normSlope,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  simpa [id_eq,mul_comm (Complex.normSq v) 2] using (((constant (Complex.normSq z) 0).add ((constant (normSlope z v) 0).mul (identity 0))).add
    ((constant (Complex.normSq v) 0).mul ((identity 0).mul (identity 0))))

end LineJet
end Ricci5.Kummer.CapMetric
