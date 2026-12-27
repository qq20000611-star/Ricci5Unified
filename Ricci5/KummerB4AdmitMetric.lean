import Ricci5.KummerB4Perturb

/-! # Small perturbations give the required inverse without any derivative estimates for the inverse -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

namespace Base
variable {P : Points I → Base X} {v : Points I → ChangeField X}

def updated (P : Points I → Base X) (v : Points I → ChangeField X)
    (i : Points I) := inverseJet ((P i).metric+(v i).1)

theorem accepted (h : H d 1 P) (e : ∀ i, (P i).Valid)
    (m : ∃ c : ℝ, 0 < c ∧ ∀ i, Elliptic c (P i).metric.val)
    (f : H d w v) (b : ∀ i, w i ≤ 2) (s : ∀ i, (v i).1.Sym) :
    ∃ δ : ℝ, 0 < δ ∧ ((∀ i, w i ≤ δ) → Accept P v (updated P v) d) := by
  obtain ⟨c,hc,u⟩ := m
  obtain ⟨δ,hd,small⟩ := f.fst.small hc
  refine ⟨δ,hd,fun l => ?_⟩
  obtain ⟨m₁,r⟩ := stable h.snd.fst (f.fst.bounded b) hc
      (fun i => (e i).metric) u s (fun i => small i (l _))
  exact ⟨h,r,e,s,m₁⟩
end Base

end Ricci5.Kummer.Residual
