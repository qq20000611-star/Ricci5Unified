import Ricci5.KummerUntwistModel

/-! # Rescaled time intervals with either finite or infinite past -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ages

open Kummer.AxisHeat Cylinder Upgrade
open Microscope (atTime)
open Survey (origin)
variable {p : Ultrafilter ℕ} {D τ σ δ : ℕ → ℝ} {b : Bool} {T t r : ℝ} {z y : Y}

structure Interval (p : Ultrafilter ℕ) (D τ σ δ : ℕ → ℝ) (b : Bool) (T t : ℝ) : Prop where
  pos : ∀ᶠ i in p, 0 < δ i
  back : if b then σ = 0 else Tendsto (fun i => σ i / δ i^2) p atTop
  look : ∀ s < T, ∀ᶠ i in p, atTime (σ i) (δ i) (s,0) < D i
  spot : Tendsto (fun i => (τ i - σ i) / δ i ^ 2) p (𝓝 t)
  member : t < T
  start : b = true → 0 < t

theorem choose (a : ∀ᶠ i in p, 0 < δ i) (e : 0 < r)
    (h : ∀ᶠ i in p, r * δ i^2 ≤ τ i ∧ τ i + r*δ i^2 ≤ D i) :
    ∃ σ b T t, Interval p D τ σ δ b T t := by
  by_cases v : ∃ M, ∀ᶠ i in p, τ i / δ i^2 ≤ M
  · obtain ⟨M,j⟩ := v
    obtain ⟨t,m,k⟩ := ultra_compact (p:=p) (u:=fun i => τ i / δ i^2)
      (isCompact_Icc (a:=r) (b:=M)) (by
        filter_upwards [a,h,j] with i d l s
        exact ⟨(le_div_iff₀ (sq_pos_of_pos d)).mpr l.1,s⟩)
    refine ⟨0,true,t+r,t,a,rfl,?_,by simpa using k,lt_add_of_pos_right _ e,fun _ => e.trans_le m.1⟩
    intro u g
    filter_upwards [a,h,k.eventually (lt_mem_nhds (by linarith : u-r < t))] with i d l n
    rw [lt_div_iff₀ (sq_pos_of_pos d)] at n
    simp only [atTime,Pi.zero_apply,zero_add]
    linarith [l.2]
  refine ⟨τ,false,r,0,a,?_,?_,by simp,e,by simp⟩
  · simp only [Bool.false_eq_true,ite_false]
    apply tendsto_atTop.mpr
    intro m
    exact (Ultrafilter.eventually_not.mpr (show ¬∀ᶠ i in p, τ i / δ i^2 ≤ m from
      fun l => v ⟨m,l⟩)).mono fun _ u => (lt_of_not_ge u).le
  intro s g
  filter_upwards [a,h] with i d l
  exact (add_lt_add_right (mul_lt_mul_of_pos_left g (sq_pos_of_pos d)) _).trans_le
    (by rw [mul_comm (δ i^2)]; exact l.2)

end Ricci5.Ages
