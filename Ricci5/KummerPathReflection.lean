import Ricci5.KummerPathRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm Hopf PathLift
namespace Paths
variable {o : Resolved}

/-- A punctured complex line transverse to the exceptional divisor. -/
private def line (m : C2) (z : ℂ) := m + (z,0)

private def punctured : Set ℂ := ball (0:ℂ) coreRadius ∩ {z | z ≠ 0}

private theorem punctured_open : IsOpen punctured :=
  isOpen_ball.inter (isOpen_ne_fun continuous_id continuous_const)

private theorem square_inside : MapsTo (fun z : ℂ => z^2) punctured
    (ball 0 (coreRadius^2)) := by
  intro z hz
  rw [mem_ball_zero_iff,norm_pow]
  exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hz.1) (norm_nonneg z) (by decide)

private theorem normal_lift (b : Tip) (m : C2) (hm : halfPeriod b = periods m) :
    MapsTo (line m) punctured freeCover ∧
    ∃ f : ℂ → Resolved, ContinuousOn f (ball 0 (coreRadius^2)) ∧
      EqOn (project ∘ line m) (fun z => f (z^2)) punctured := by
  have fit (u : ℂ) (hu : u ∈ ball 0 (coreRadius^2)) :
      ((0,u) : C2) ∈ affineDomain := by
    simpa only [affineDomain,mem_ofPred_eq,Complex.normSq_zero,add_zero,mul_one]
      using mem_ball_zero_iff.mp hu
  let i := ChartIndex.cap b false
  let : Nonempty i.domain := ⟨⟨(0,0),fit _ (mem_ball_self core_sq_pos)⟩⟩
  let f := fun z : ℂ => i.chart.symm (0,z)
  have cont : ContinuousOn f (ball 0 (coreRadius^2)) := by
    apply i.chart.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
    intro z hz;rw [i.chart_target];exact fit _ hz
  have e (z : ℂ) (hz : z ∈ punctured) :
      blowdown (f (z^2)) ∈ regular ∧
      blowdown (f (z^2)) = quotientPoint (periods (line m z)) := by
    let q : affineDomain := ⟨(0,z^2),fit _ (square_inside hz)⟩
    have eq : f (z^2) = chartParam b false q := i.chart_symm_param q
    rw [eq]
    refine ⟨(regular_iff_normal_ne_zero b false q).mpr (pow_ne_zero 2 hz.2),?_⟩
    change flatParam b false (0,z^2) = quotientPoint (periods (m+(z,0)))
    rw [flatParam_sq,zero_mul,map_add,←hm]
    rfl
  exact ⟨fun z hz => by
      change quotientPoint (periods (line m z)) ∈ regular
      rw [←(e z hz).2]; exact (e z hz).1,
    f,cont,fun z hz => (eq_of_regular_blowdown (y:=project (line m z)) (e z hz).1 (e z hz).2).symm⟩

theorem reflection {s : C2 → Sheet o} (hs : Lifts project s freeCover)
    {p : C2} (hp : periods p = 0) {x : C2} (hx : x ∈ freeCover) :
    s (p-x) = s x := by
  let m := ((1:ℝ)/2) • p
  have sum : m+m = p := by unfold m;rw [←two_smul ℝ,smul_smul];norm_num
  have fixed : -periods m = periods m := by
    apply neg_eq_of_add_eq_zero_left
    rw [←map_add,sum,hp]
  obtain ⟨b,hb,_⟩ := (fixed_iff_halfPeriod _).mp fixed
  obtain ⟨inc,f,hf,agree⟩ := normal_lift b m hb
  obtain ⟨g,hg⟩ := on_convex o hf isOpen_ball (convex_ball _ _)
  have a := hs.comp punctured_open (show Continuous (line m) from
    continuous_const.add (continuous_id.prodMk continuous_const)).continuousOn inc
  have k : Lifts (project ∘ line m) (g ∘ fun z : ℂ => z^2) punctured :=
    (hg.comp punctured_open (continuous_id.pow 2).continuousOn square_inside).congr
      punctured_open agree.symm (fun _ _ => rfl)
  let z : ℂ := ↑(coreRadius/2)
  have zp := half_pos coreRadius_pos
  have hz : z ∈ punctured := by
    refine ⟨mem_ball_zero_iff.mpr ?_,Complex.ofReal_ne_zero.mpr zp.ne'⟩
    rw [Complex.norm_real,Real.norm_of_nonneg zp.le]
    exact half_lt_self coreRadius_pos
  have hn : -z ∈ punctured := ⟨mem_ball_zero_iff.mpr (by
    rw [norm_neg];exact mem_ball_zero_iff.mp hz.1),neg_ne_zero.mpr hz.2⟩
  obtain ⟨c,ec⟩ := modify_exists ((k.over hz).trans (a.over hz).symm)
  have eq := a.unique (k.modify_by c) (by
      rw [inter_self]; exact normal_puncture coreRadius_pos) ⟨hz,hz⟩ ec.symm
  have atn : s (line m (-z)) = modify c (g ((-z)^2)) := eq ⟨hn,hn⟩
  rw [neg_sq] at atn
  have same : s (line m (-z)) = s (line m z) := atn.trans ec
  have neg : p - line m z = line m (-z) := by
    rw [←sum,line,line,show ((-z,0):C2) = -((z,0):C2) by simp]
    abel
  apply reflection_of_one hs hp (inc hz) _ hx
  rwa [neg]

end Paths
end Ricci5.Kummer.Forms.IndependentMarking
