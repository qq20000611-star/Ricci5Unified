import Ricci5.KummerA3Geometry

/-! # Uniform coercivity on the moment subspace -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {p : ∀ n, Problem (X n) (Y n) (Z n)} {K α : ℝ}

/-- The local estimate uses a bound V for the weighted supremum.
    No estimate for the inverse on the whole sequence is assumed. -/
structure Cylinders (a : Sites s P) (p : ∀ n, Problem (X n) (Y n) (Z n)) (K : ℝ) where
  eval : ∀ n, X n → P n → ℝ
  nn : ∀ n w x, 0 ≤ eval n w x
  schauder : ∀ n w V, 0 ≤ V → (∀ x, eval n w x ≤ V * a.weight n x) →
    ‖w‖ ≤ K * (V + ‖(p n).P w‖)

namespace Cylinders
variable (u : Cylinders a p K)

abbrev Ball (X : ℕ → Type*) [∀ n, NormedAddCommGroup (X n)] (n : ℕ) :=
  {w : X n // ‖w‖ ≤ 1}

def probes (m : ℕ → ℕ) (x : ∀ k, P (m k)) : Probe (Ball X ∘ m) where
  Y k w := ‖(p (m k)).P w.val‖
  value k w := u.eval (m k) w.val (x k) / a.weight (m k) (x k)
  nonneg _ _ := div_nonneg (u.nn _ _ _) (a.positive _ _).le
  free k w := (p (m k)).Projected w.val

def Geometry : Prop :=
  ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ x : ∀ k, P (m k), a.Charts m x (u.probes m x)

theorem normalize {n : ℕ} {w : X n} (hw : (p n).Projected w)
    {k : ℝ} (hk : 0 < k) (bad : k * ‖(p n).P w‖ < ‖w‖) :
    ∃ v : Ball X n, ‖v.val‖ = 1 ∧ (p n).Projected v.val ∧ ‖(p n).P v.val‖ < 1/k := by
  have pos := (mul_nonneg hk.le (norm_nonneg _)).trans_lt bad
  have eq : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
  refine ⟨⟨_,eq.le⟩,eq,?_,?_⟩
  · change (p n).C ((p n).P (‖w‖⁻¹ • w)) + (p n).N (‖w‖⁻¹ • w) = 0
    rw [map_smul,map_smul,map_smul,←smul_add,show (p n).C _ + _ = 0 from hw,smul_zero]
  · change ‖(p n).P (‖w‖⁻¹ • w)‖ < 1/k
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_eq_div,
      div_lt_div_iff₀ pos hk,mul_comm,one_mul]
    exact bad

theorem coercive (hk : 0 < K) (g : u.Geometry) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ w, (p n).Projected w → ‖w‖ ≤ C * ‖(p n).P w‖ := by
  by_contra! bad
  have fail (k : ℕ) : ∃ n ≥ k, ∃ v : Ball X n, ‖v.val‖ = 1 ∧ (p n).Projected v.val ∧
      ‖(p n).P v.val‖ < 1 / ((k:ℝ)+1) := by
    have h : 0 < (k:ℝ)+1 := by positivity
    obtain ⟨n,hn,w,hw,e⟩ := frequently_atTop.mp (bad (k+1) h) k
    exact ⟨n,hn,normalize hw h e⟩
  choose m hm v one free err using fail
  have ml : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  let y := fun k => ‖(p (m k)).P (v k).val‖
  have small : Tendsto y atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (err k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let δ := 1 / (2*K)
  have ep : 0 < δ := by unfold δ; positivity
  have pick : ∀ᶠ k in atTop, ∃ x, δ * a.weight (m k) x < u.eval (m k) (v k).val x := by
    filter_upwards [small.eventually (gt_mem_nhds ep)] with k h
    by_contra! no
    have b := u.schauder _ _ _ ep.le no
    rw [one k] at b
    have strict := mul_lt_mul_of_pos_left (show y k < δ from h) hk
    have eq : K * δ = 1/2 := by unfold δ; field_simp
    unfold y at strict
    linarith
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop pick.frequently
  choose x hx using h
  let r := m ∘ φ
  have rl := ml.comp hφ.tendsto_atTop
  obtain ⟨ψ,_,zero⟩ := (g r rl x).vanish rl (fun k => v (φ k))
    ⟨fun k => free (φ k),small.comp hφ.tendsto_atTop⟩
  exact ep.not_ge (ge_of_tendsto zero (.of_forall fun n =>
    (le_div_iff₀ (a.positive _ _)).mpr (hx (ψ n)).le))

end Cylinders
end Ricci5.Kummer.MovingCap
