import Ricci5.KummerB4InverseBounds
import Ricci5.KummerB4SmoothJet

/-! # Uniform ellipticity after adding a small jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

variable {g h : Points I → Jet V} {b : Points I → Sharp V} {c : ℝ}

omit [FiniteDimensional ℝ V] in
theorem Jet.Metric.dualAt {G : Jet V} {r : Sharp V} (m : G.Metric r) :
    DualAt G.val r := ⟨m.left,m.right⟩

def inverseJet (h : Jet V) := h.val.inverse

omit [FiniteDimensional ℝ V] in
theorem H.small (p : H d w h) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x.1 ≤ δ → ‖(h x).val‖ ≤ c/2 := by
  refine ⟨c/2/p.cost,div_pos (by positivity) p.pos,fun x hx => ?_⟩
  have e : ‖(h x).val‖ ≤ ‖h x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  exact e.trans ((p.val x).trans
    ((mul_comm _ _).le.trans ((le_div_iff₀ p.pos).mp hx)))

theorem stable (p : H d 1 g) (z : H d 1 h) (hc : 0 < c)
    (m : ∀ x, (g x).Metric (b x)) (e : ∀ x, Elliptic c (g x).val)
    (s : ∀ x, (h x).Sym) (l : ∀ x, ‖(h x).val‖ ≤ c/2) :
    (∀ x, (g x + h x).Metric (inverseJet (g x+h x))) ∧
      H d 1 (fun x => inverseJet (g x+h x)) := by
  have pos := half_pos hc
  have a (x) : Elliptic (c/2) (g x+h x).val := (e x).perturb (l x)
  have v (x) := (a x).dual pos (m x).dualAt
  exact ⟨fun x => ⟨(m x).toSym.add (s x),(a x).positive pos,(v x).2,(v x).1⟩,
    (p.add z).fst.elliptic v pos a⟩

end Ricci5.Kummer.Residual
