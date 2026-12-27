import Ricci5.KummerInsertRule

/-! # Return of an arbitrary small moment to the affine core -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Insert

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Echo
variable {K : ℕ → Tip → BaseMetric.Path}

variable (dK : Small w K)

variable {s : ℝ} {H : ℕ → E → C2} {q : C2}
    (h : Profile p z.2 H q)
    (a : Tendsto (fun i => R i / mass w σ δ θ z i) p (𝓝 s)) (k : 0 < s)

include m h a k dK in
theorem affine (i₀ : Tip) (d₀ : Bool) (j : J) :
    Decays p T L.p.α (fun i y => (δ i)^2*g i*Reframe.record (R i) i₀ d₀ (put w K i)
      (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y) (H i y.2) j) z := by
  obtain ⟨v,d,u⟩ := other m a k
  have f := u.prod (location h T L.p.holder)
  have l := action (fun i y => CapWrite.column d₀
    ((R i^2)⁻¹ • spin w σ δ θ i y,flat (H i y.2,0)))
    (fun i y => g i • atChart K σ δ θ i₀ i y) (dK m i₀) j
    (fun x => (f.comp (CapWrite.column_smooth _ d d₀ (Spatial.unit x) j)).control)
  obtain ⟨v₀,w₀⟩ := shrinkage a k
  have t := Lens.varying ((m.scale.div a k.ne').pow 2) T L.p.α z
  apply (l.mul t).congr
  filter_upwards [joint_fst.eventually v₀,chart_entry w₀ h T] with y h₀ q₀
  have b := congrFun (Insertion.read fits ((w.index y.1).valid.ready.atTime
    (atTime (σ y.1) (δ y.1) y.2) (Circle.exp (angle (θ y.1) (δ y.1) y.2))) q₀ i₀ d₀
    (K y.1) h₀) j
  change ((R y.1)^2 • Reframe.record _ _ _ (put w K y.1) _ _ _) j =
    CapWrite.column d₀ ((R y.1^2)⁻¹ • spin w σ δ θ y.1 y.2,flat (H y.1 y.2.2,0))
      (atChart K σ δ θ i₀ y.1 y.2) j at b
  rw [map_smul,Pi.smul_apply,smul_eq_mul,←b,Pi.smul_apply,smul_eq_mul]
  have h₁ := Rescaling.positive w σ δ θ z y.1
  rw [Pi.div_apply]
  field_simp

open BaseMetric (lateral)
include dK in
theorem bolt (C : ∀ i, Core (w.index i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (j : J) :
    Decays p 1 L.p.α (load w (fun i => .inr (C i)) (put w K) j) z := by
  obtain ⟨r,m⟩ := Rescaling.core (W₀:=w) C h d
  obtain ⟨i₀,h₁⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun b' n => (C n).b = b')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨d₀,h₂⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun d' n => (C n).d = d')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨o,q,a⟩ := Core.extract p w.small C
  have t : Profile p z.2 (fun i y => (C i).p+shrink L • lateral y)
      (q+shrink L • lateral z.2) := by
    refine .mk (fun u y => u+shrink L • lateral y) a.plane ?_
    unfold lateral Function.uncurry; fun_prop
  have k := (m.scale.div_const (shrink L))
  have v := affine m dK t (R:=fun i => (C i).mass) (s:=r/shrink L) (by
    apply k.congr'
    filter_upwards with i
    rw [Core.radius]
    have := shrink_pos L
    field_simp) (div_pos m.positive (shrink_pos L)) i₀ d₀ j
  apply v.congr
  filter_upwards [joint_fst.eventually h₁,joint_fst.eventually h₂] with y e₁ e₂
  change _ = (C y.1).radius^2 * (C y.1).read c (put w K y.1) j y.2
  rw [normed,e₁,e₂,mul_assoc]

end Ricci5.Insert
