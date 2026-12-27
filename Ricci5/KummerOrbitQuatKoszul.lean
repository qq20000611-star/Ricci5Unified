import Ricci5.KummerOrbitQuatRates

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

namespace QuatCalc

def koszul (g : C2 → Pairing) (p x y z : C2) :=
  (rate g p x y z + rate g p y x z - rate g p z x y) / 2

theorem rate_symm {g : C2 → Pairing} {p : C2}
    (sym : ∀ᶠ q in 𝓝 p, ∀ x y, g q x y = g q y x) (x y z : C2) :
    rate g p x y z = rate g p x z y := by
  have e : (fun q => g q y z) =ᶠ[𝓝 p] fun q => g q z y := sym.mono fun q h => h y z
  rw [rate,rate,e.fderiv_eq]

theorem koszul_parallel {g : C2 → Pairing} {I : Operator} {W : C2 → Two} {p : C2}
    (hg : RegularAt g p) (hw : DifferentiableAt ℝ W p)
    (hi : ∀ v, DifferentiableAt ℝ (fun z => I z v) p)
    (sym : ∀ᶠ q in 𝓝 p, ∀ x y, g q x y = g q y x)
    (fund : ∀ᶠ q in 𝓝 p, ∀ x y, g q (I q x) y = alt W q x y)
    (sq : ∀ᶠ q in 𝓝 p, ∀ x, I q (I q x) = -x)
    (iso : ∀ x y, g p (I p x) (I p y) = g p x y)
    (cl : extDeriv W p = 0) (nij : ∀ y z, nijenhuis I p y z = 0) (x y z : C2) :
    g p (opRate I p x y) z + koszul g p x (I p y) z + koszul g p x y (I p z) = 0 := by
  have first := rotate_rate hg hi fund
  have rev : ∀ᶠ q in 𝓝 p, ∀ a b, alt W q (I q a) b = -g q a b := by
    filter_upwards [fund,sq] with q f s
    intro a b
    rw [←f,s,map_neg,LinearMap.neg_apply]
  have second := rotate_neg_rate (alt_reg hw) hi rev
  have flip (a b : C2) : alt W p a b = -g p a (I p b) := by
    rw [sym.self_of_nhds a, fund.self_of_nhds]
    exact twoEvaluation_skew _ _ _
  have d (a b c : C2) := second a b c
  simp only [flip] at d
  have mix := second x y (I p z)
  rw [←fund.self_of_nhds,iso] at mix
  have n := congrArg (fun v => g p v (I p x)) (nij y z)
  dsimp only [nijenhuis] at n
  rw [map_sub,LinearMap.sub_apply,iso,map_sub,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,
    map_zero,LinearMap.zero_apply] at n
  unfold koszul
  linarith only [n,first x y z,first y z x,first z y x,d (I p y) z x,d (I p z) y x,
    mix,cyclic hw cl (I p y) (I p z) x,cyclic hw cl y z x,
    rate_symm sym (I p y) z x,rate_symm sym (I p z) y x,
    rate_symm sym y (I p z) x,rate_symm sym z (I p y) x]

variable {g : C2 → Pairing} {p : C2}

theorem metric_ext (pos : ∀ v : C2, v ≠ 0 → 0 < g p v v)
    {x y : C2} (e : ∀ z, g p x z = g p y z) : x = y := by
  by_contra ne
  have h := pos _ (sub_ne_zero.mpr ne)
  rw [map_sub (g p),LinearMap.sub_apply,e,sub_self] at h
  exact lt_irrefl _ h

theorem rate_add_right (hg : RegularAt g p) (a b x y : C2) :
    rate g p a b (x+y) = rate g p a b x + rate g p a b y := by
  simp only [rate,map_add,fderiv_fun_add (hg b x) (hg b y),_root_.add_apply]

theorem rate_smul_right (hg : RegularAt g p) (a b x : C2) (t : ℝ) :
    rate g p a b (t • x) = t * rate g p a b x := by
  simp only [rate,map_smul,fderiv_fun_const_smul (hg b x),_root_.smul_apply];rfl

theorem koszul_exists (hg : RegularAt g p) (pos : ∀ v : C2, v ≠ 0 → 0 < g p v v)
    (x y : C2) : ∃ v, ∀ z, g p v z = koszul g p x y z := by
  have inj : Injective (g p) := fun _ _ e => metric_ext pos (fun z => DFunLike.congr_fun e z)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=g p) Subspace.dual_finrank_eq.symm).mp inj
  let l : C2 →ₗ[ℝ] ℝ := {
    toFun := koszul g p x y
    map_add' := by
      intro a b
      rw [koszul,koszul,koszul,rate_add_right hg,rate_add_right hg]
      simp only [rate,map_add];ring
    map_smul' := by
      intro t a
      rw [koszul,koszul,rate_smul_right hg,rate_smul_right hg]
      simp only [rate,map_smul,smul_eq_mul,RingHom.id_apply];ring }
  obtain ⟨v,hv⟩ := sur l
  exact ⟨v,fun z => DFunLike.congr_fun hv z⟩

abbrev Connection := C2 →ₗ[ℝ] C2 →ₗ[ℝ] C2

structure LeviAt (g : C2 → Pairing) (p : C2) (Γ : Connection) : Prop where
  torsion : ∀ x y, Γ x y = Γ y x
  compatible : ∀ x y z, rate g p x y z = g p (Γ x y) z + g p y (Γ x z)
  formula : ∀ x y z, g p (Γ x y) z = koszul g p x y z

theorem levi_exists (hg : RegularAt g p) (pos : ∀ v : C2, v ≠ 0 → 0 < g p v v)
    (sym : ∀ᶠ q in 𝓝 p, ∀ x y, g q x y = g q y x) : ∃ Γ, LeviAt g p Γ := by
  choose F eq using koszul_exists hg pos
  have swap (x y) : F x y = F y x := by
    apply metric_ext pos
    intro z
    rw [eq,eq,koszul,koszul,rate_symm sym z x y]
    ring
  have add (x y z) : F (x+y) z = F x z + F y z := by
    apply metric_ext pos
    intro w
    rw [map_add (g p),LinearMap.add_apply,eq,eq,eq,koszul,koszul,koszul,
      rate_symm sym z (x+y),rate_symm sym w (x+y),rate_add_right hg,rate_add_right hg,
      rate_symm sym z x w,rate_symm sym z y w,rate_symm sym w x z,rate_symm sym w y z]
    simp only [rate,map_add];ring
  have smul (t : ℝ) (x z) : F (t • x) z = t • F x z := by
    apply metric_ext pos
    intro w
    rw [map_smul (g p),LinearMap.smul_apply,smul_eq_mul,eq,eq,koszul,koszul,
      rate_symm sym z (t • x),rate_symm sym w (t • x),rate_smul_right hg,rate_smul_right hg,
      rate_symm sym z x w,rate_symm sym w x z]
    simp only [rate,map_smul,smul_eq_mul];ring
  let Γ := LinearMap.mk₂ ℝ F add smul
    (by intro x y z;rw [swap,add,swap y,swap z])
    (by intro t x y;rw [swap,smul,swap y])
  refine ⟨Γ,swap,?_,eq⟩
  intro x y z
  change _ = g p (F x y) z + g p y (F x z)
  rw [sym.self_of_nhds y,eq,eq,koszul,koszul,rate_symm sym x z y]
  ring

def ParallelAt (Γ : Connection) (I : Operator) (p : C2) :=
  ∀ x y, opRate I p x y + Γ x (I p y) = I p (Γ x y)

theorem LeviAt.parallel {Γ : Connection} (lc : LeviAt g p Γ)
    (pos : ∀ v : C2, v ≠ 0 → 0 < g p v v)
    {I : Operator} {W : C2 → Two}
    (hg : RegularAt g p) (hw : DifferentiableAt ℝ W p)
    (hi : ∀ v, DifferentiableAt ℝ (fun z => I z v) p)
    (sym : ∀ᶠ q in 𝓝 p, ∀ x y, g q x y = g q y x)
    (fund : ∀ᶠ q in 𝓝 p, ∀ x y, g q (I q x) y = alt W q x y)
    (sq : ∀ᶠ q in 𝓝 p, ∀ x, I q (I q x) = -x)
    (iso : ∀ x y, g p (I p x) (I p y) = g p x y)
    (cl : extDeriv W p = 0) (nij : ∀ y z, nijenhuis I p y z = 0) : ParallelAt Γ I p := by
  intro x y
  apply metric_ext pos
  intro z
  have e := koszul_parallel hg hw hi sym fund sq iso cl nij x y z
  have sk : alt W p (Γ x y) z = -alt W p z (Γ x y) := twoEvaluation_skew _ _ _
  rw [map_add (g p),LinearMap.add_apply,lc.formula,fund.self_of_nhds,sk,
    ←fund.self_of_nhds,sym.self_of_nhds (I p z),lc.formula]
  linarith only [e]

end QuatCalc
end Ricci5.Kummer.Forms.IndependentMarking
