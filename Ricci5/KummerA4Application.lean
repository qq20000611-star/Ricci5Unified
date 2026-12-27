import Ricci5.KummerA4Profile
import Ricci5.KummerA4AnchorLaw
import Ricci5.KummerA5SystemTheory

/-! # A4 — even terminal tuning at a mirror pair and all late-time conclusions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}

structure MirrorEvents (p : Params) (hz : z ∈ Ioo 0 Real.pi) : Prop
    extends HeatTheory p (.pair z hz) where
  speed : p.a = 1
  forward : ∀ v : Y p (.pair z hz), ∀ u ∈ p.strip,
    (J p (.pair z hz) v).raw .t u - (J p (.pair z hz) v).raw .zz u = v.src u
  even : ∀ v : Y p (.pair z hz), evenOn p ((J p (.pair z hz) v).raw .v)
  traces : ∀ A x i, Terminal.seed p (.pair z hz) A i .v (p.T,x) =
    A * (Real.cos x-Real.cos z)^(p.d i)
  uniform : ∃ d : Mirror.Data p hz, Mirror.MirrorLaws d
  anchor : Anchor.Anchoring p hz

theorem a4 (p : Params) (hz : z ∈ Ioo 0 Real.pi) (unit : p.a = 1) : MirrorEvents p hz := by
  obtain ⟨d⟩ := Mirror.data p hz
  refine ⟨heat_theory _ _,unit,?_,fun v => (J p (.pair z hz) v).sym (by simp),
    seed_pair p z hz,⟨d,d.laws⟩,Anchor.anchoring _ _⟩
  intro v u h
  simpa only [heat,unit,one_mul] using (J_solves v).pde h

theorem a4_signed (unit : p.a = 1) {c x : ℝ} (a : (Pattern.pair z hz).atEvent c)
    (h : H 1 (2*p.m) x = 0) :
    slopeAt p (.pair z hz) c x = (-Real.sin c)^(2*p.m) * deriv (H 1 (2*p.m)) x ∧
    heightAt p (.pair z hz) c x = (-Real.sin c)^(2*p.m+1) * H 1 (2*p.m+1) x ∧
    slopeAt p (.pair z hz) c x ≠ 0 ∧ heightAt p (.pair z hz) c x ≠ 0 := by
  have i : x ∈ rootsH p.a p.n := mem_rootsH.mpr (by rw [unit]; exact h)
  simpa only [unit,Params.n,Params.k] using! Mirror.signed a i

theorem a4_crossing (unit : p.a = 1) {c x A : ℝ} (a : (Pattern.pair z hz).atEvent c)
    (h : H 1 (2*p.m) x = 0) (d : 0 < A) (e : Errors p (.pair z hz)) (D : ℝ) :
    TendstoUniformlyOn (across A e c x)
      (fun s i => if i = 0 then (-Real.sin c)^(2*p.m) * deriv (H 1 (2*p.m)) x * s
        else (-Real.sin c)^(2*p.m+1) * H 1 (2*p.m+1) x)
      (𝓝[<] p.T) (Icc (-D) D) := by
  have q : signedPair p (.pair z hz) c x =
      fun s i => if i = 0 then (-Real.sin c)^(2*p.m) * deriv (H 1 (2*p.m)) x * s
        else (-Real.sin c)^(2*p.m+1) * H 1 (2*p.m+1) x := by
    funext s i
    rw [signedPair,(a4_signed unit a h).1,(a4_signed unit a h).2.1]
  rw [←q]
  exact crossing_limit a (mem_rootsH.mpr (by rw [unit]; exact h)) d e D

end Ricci5.Kummer.Terminal
