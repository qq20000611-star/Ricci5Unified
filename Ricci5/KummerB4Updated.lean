import Ricci5.KummerB4AdmitMetric
import Ricci5.KummerB4Cutoff

/-! # Uniform ellipticity after inserting symmetric lifted data -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

theorem Cutoff.sym (c : Cutoff (Space X)) (f : ChangeField X)
    (h : ∀ x y, c.2.2.1 x y = c.2.2.1 y x)
    (t : f.1.Sym) : (c.apply f).1.Sym := by
  constructor
  · intro x y
    change c.1 • (f.1.val x y) = c.1 • (f.1.val y x)
    rw [t.base]
  · intro u x y
    change c.d f u x y = c.d f u y x
    simp only [Cutoff.d,bundle3_apply,t.first u x y,t.base x y]
  · intro u v x y
    change c.dd f u v x y = c.dd f u v y x
    simp only [Cutoff.dd,bundle4_apply,t.second u v x y,t.first u x y,t.first v x y,t.base x y]
  · intro x y
    apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    change c.dd f x y u v = c.dd f y x u v
    simp only [Cutoff.dd,bundle4_apply,h x y,t.commute x y]
    ring

theorem Base.accept_of_norm {P : Points I → Base X} {v : Points I → ChangeField X}
    {c : ℝ} {w : I → ℝ}
    (h : H d 1 P) (e : ∀ i, (P i).Valid)
    (p : 0 < c) (m : ∀ i, Elliptic c (P i).metric.val)
    (f : H d w v) (b : ∀ i, w i ≤ 2) (s : ∀ i, (v i).1.Sym)
    (l : ∀ i, ‖(v i).1.val‖ ≤ c/2) : Accept P v (updated P v) d := by
  obtain ⟨m₁,r⟩ := stable h.snd.fst (f.fst.bounded b) p
      (fun i => (e i).metric) m s l
  exact ⟨h,r,e,s,m₁⟩

end Ricci5.Kummer.Residual
