import Ricci5.KummerB4CurvaturePair

/-! # The Lichnerowicz Green identity on a Ricci-flat leaf -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] {g : Jet V} {b : Sharp V}

namespace Green
variable {a : Frame V ι}

def inner (a : Frame V ι) (h z : Form V) :=
  contract a (components h) (components z)

omit [FiniteDimensional ℝ V] in
theorem symmetric (a : Frame V ι) (h z : Form V) : inner a h z = inner a z h :=
  contract_comm a _ _

def cov (g : Jet V) (b : Sharp V) (h : Jet V) := grad (christ b g.d) h
def second (g : Jet V) (b : Sharp V) (h : Jet V) := hess (christ b g.d) (dc b g) h

theorem trace (s : Ortho a b) (g h : Jet V) (z : Form V) :
    (∑ i, inner a (second g b h (a.e i) (a.e i)) z) =
      contract a (rough a g b h) (components z) := by
  unfold Ortho at s
  simp only [inner,contract,components,rough,second,s,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

theorem point (m : g.Metric b) (s : Ortho a b)
    (u : ∀ x y, ricci a g b x y = 0) {h z : Jet V} (t : h.Sym) (v : z.Sym) :
    (∑ i, (inner a (second g b h (a.e i) (a.e i)) z.val -
      inner a (second g b z (a.e i) (a.e i)) h.val)) =
    contract a (lich a g b h) (components z.val) -
    contract a (lich a g b z) (components h.val) := by
  rw [Finset.sum_sub_distrib,trace s,trace s,lich_test m s u v,lich_test m s u t,adjoint m s z h]
  ring

theorem kernel (A : Frame V κ) (m : g.Metric b) (s : Ortho a b)
    (u : ∀ x y, ricci A g b x y = 0) {h z : Jet V} (t : h.Sym) (v : z.Sym)
    (k : ∀ x y, lich A g b z x y = 0) :
    (∑ i, (inner a (second g b h (a.e i) (a.e i)) z.val -
      inner a (second g b z (a.e i) (a.e i)) h.val)) =
    contract a (lich A g b h) (components z.val) := by
  have e (x y) : ricci a g b x y = 0 := (ric_same a A x y).trans (u x y)
  rw [point m s e t v]
  simp only [contract,lich_same a A,k,zero_mul,Finset.sum_const_zero,sub_zero]
end Green

end Ricci5.Kummer.Residual
