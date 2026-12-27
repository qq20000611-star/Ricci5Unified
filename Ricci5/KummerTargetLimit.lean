import Ricci5.KummerTargetBounds
import Ricci5.KummerWeightAlgebra
import Ricci5.KummerSchauderApproximation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Closedness of the physical second-order estimates under pointwise
limits. Each test ball is first enlarged slightly, then compactness
identifies all the derivatives of the prescribed limit in its interior. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer
open Schauder Schauder.SecondOrder

namespace Schauder.SecondOrder

/-- An open neighborhood suffices to transfer the estimates between
two total extensions of the same local field. -/
theorem OnBall.of_germs {o : E} {r α B : ℝ} {v w : E → E} (h : OnBall w o r α B)
    (e : ∀ x ∈ closedBall o r, v =ᶠ[𝓝 x] w) : OnBall v o r α B := by
  refine ⟨fun x hx => ?_,fun x hx => (h.reg x hx).congr_of_eventuallyEq (e x hx),
    fun x hx => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [(e x hx).self_of_nhds]
    exact h.value x hx
  · rw [(e x hx).fderiv_eq]
    exact h.grad x hx
  · rw [(e x hx).fderiv.fderiv_eq]
    exact h.second x hx
  · rw [(e x hx).fderiv.fderiv_eq,(e y hy).fderiv.fderiv_eq]
    exact h.osc x hx y hy

theorem OnBall.filter_limit {o : E} {r R α B : ℝ} {u : ℕ → E → E} {v : E → E}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (ha : 0 < α)
    (h : ∀ n, OnBall (u n) o R α B)
    (lim : ∀ x ∈ ball o R, Tendsto (fun n => u n x) l (𝓝 (v x)))
    (hr : r < R) : OnBall v o r α B := by
  rcases lt_or_ge r 0 with neg | nn
  · constructor <;> simp [closedBall_eq_empty.mpr neg]
  obtain ⟨φ,_,hp⟩ := OnBall.pointwise_subseq hl ha h lim
  obtain ⟨ψ,w,hm,hc,hb⟩ := OnBall.extract (u:=u ∘ φ) (nn.trans_lt hr) ha (fun n => h (φ n))
  have eq : EqOn v w (ball o R) := fun x hx =>
    tendsto_nhds_unique ((hp x hx).comp hm.tendsto_atTop) (hc.value.pointwise ⟨x,hx⟩)
  exact (hb r hr).of_germs fun _ hx =>
    eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball hr hx))

end Schauder.SecondOrder

namespace RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {patch : Resolved → SchauderPatch} {ν α δ B : ℝ}
    {u : ℕ → OneForm} {v : OneForm} {l : Filter ℕ} [l.NeBot]

theorem TargetBound.of_pointwise (hl : l ≤ atTop) (ha : 0 < α)
    (h : ∀ n, TargetBound P patch ν α δ B (u n))
    (conv : ∀ (y : Resolved) (w : SurfaceTangent y), Tendsto (fun n => u n y w) l (𝓝 (v y w))) :
    TargetBound P patch ν α δ B v := by
  have nn := (h 0).nonneg
  refine ⟨nn,(weight_test_iff P ν _ nn).mpr ?_,?_⟩
  · intro y w
    exact le_of_tendsto (conv y w).norm
      (Eventually.of_forall fun n => (weight_test_iff P ν _ nn).mp (h n).sup y w)
  · intro y r hr
    obtain ⟨s,hrs,hs⟩ := exists_between hr
    exact OnBall.filter_limit (u:=fun n => (patch y).read P ν (u n)) hl ha
      (fun n => (h n).localBound y s hs) (fun x _ => (patch y).read_tendsto P ν conv x) hrs

theorem TargetBound.of_eventually (hl : l ≤ atTop) (ha : 0 < α)
    (h : ∀ᶠ n in l, TargetBound P patch ν α δ B (u n))
    (conv : ∀ (y : Resolved) (w : SurfaceTangent y), Tendsto (fun n => u n y w) l (𝓝 (v y w))) :
    TargetBound P patch ν α δ B v := by
  classical
  obtain ⟨k,hk⟩ := h.exists
  let z (n : ℕ) := if TargetBound P patch ν α δ B (u n) then u n else u k
  apply TargetBound.of_pointwise (u:=z) hl ha
  · intro n
    unfold z
    split
    · assumption
    · exact hk
  · intro y w
    apply (conv y w).congr'
    filter_upwards [h] with n hn
    simp only [z,ite_eq_left hn]

end RealGeometry
end Ricci5.Kummer
