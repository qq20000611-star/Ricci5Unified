import Ricci5.KummerFourierIndex
import Ricci5.KummerFourierDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem finite_support {p : Angle → ℝ} (hp : AngularPoly p) (r : Bool) :
    ∃ S : Finset Freq, ∀ s ⊇ S, ∀ x : ℝ, Spans s r (fun y => p (x,y)) := by
  induction hp with
  | wave a m n d =>
    obtain ⟨S,h⟩ := wave_span m n d r
    exact ⟨S,fun s hs x => (h s hs).scale (a x)⟩
  | add _ _ i j =>
    obtain ⟨I,hI⟩ := i
    obtain ⟨J,hJ⟩ := j
    refine ⟨I ∪ J,fun s hs x => ?_⟩
    exact (hI s (Finset.union_subset_iff.mp hs).1 x).add (hJ s (Finset.union_subset_iff.mp hs).2 x)

/-- A uniform competitor for one slice gives an unweighted L¹ bound for
the orthogonal projection on any larger frequency set. -/
theorem tor_best {g p q : Tor → ℝ}
    (hg : ContinuousOn g square) (hp : ContinuousOn p square) (hq : ContinuousOn q square)
    (self : (∫ y in square, p y * g y) = ∫ y in square, p y * p y)
    (test : (∫ y in square, q y * g y) = ∫ y in square, q y * p y)
    {δ : ℝ} (hd : 0 < δ) (close : ∀ y ∈ square, |q y - g y| < δ) :
    (∫ y in square, |g y - p y|) ≤ ∫ _ in square, 2*δ := by
  have ms : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  have sub (a b : Tor → ℝ) (ha : ContinuousOn a square) (hb : ContinuousOn b square) :
      (∫ y in square, (a y - b y)*(g y - p y)) =
       ((∫ y in square, a y*g y)-(∫ y in square, a y*p y)) -
       ((∫ y in square, b y*g y)-(∫ y in square, b y*p y)) := by
    simp only [sub_mul]
    simp only [mul_sub]
    rw [integral_sub ((tor_pair ha hg).fun_sub (tor_pair ha hp))
      ((tor_pair hb hg).fun_sub (tor_pair hb hp)),integral_sub (tor_pair ha hg) (tor_pair ha hp),
      integral_sub (tor_pair hb hg) (tor_pair hb hp)]
  have eq := sub q p hq hp
  rw [test,self,sub_self,sub_self,sub_self] at eq
  have lhs : IntegrableOn (fun y => (g y-p y)^2) square := tor_sq (hg.sub hp)
  have rhs : IntegrableOn (fun y => (q y-p y)*(g y-p y)) square :=
    tor_pair (hq.sub hp) (hg.sub hp)
  have cd : IntegrableOn (fun _ : Tor => δ^2) square := tor_int continuousOn_const
  have bd : (∫ y in square, (g y-p y)^2) ≤ ∫ _ in square, δ^2 := by
    have l := setIntegral_mono_on lhs (cd.fun_add (rhs.const_mul 2)) ms (by
      intro y hy
      change (g y-p y)^2 ≤ δ^2+2*((q y-p y)*(g y-p y))
      nlinarith only [sq_nonneg (q y-p y),sq_lt_sq.mpr
        ((close y hy).trans_eq (abs_of_pos hd).symm)])
    rw [integral_add cd (rhs.const_mul _),integral_const_mul,eq,mul_zero,add_zero] at l
    exact l
  have ha : IntegrableOn (fun y => |g y - p y|) square := (tor_int (hg.sub hp)).abs
  have l := setIntegral_mono_on (ha.const_mul δ) (cd.fun_add lhs) ms (by
    intro y _
    change δ * |g y - p y| ≤ δ^2+(g y-p y)^2
    nlinarith only [sq_abs (g y-p y),sq_nonneg (δ-|g y-p y|),sq_nonneg δ,sq_nonneg (g y-p y)])
  rw [integral_const_mul,integral_add cd lhs] at l
  apply le_of_mul_le_mul_left _ hd
  refine l.trans ((add_le_add le_rfl bd).trans_eq ?_)
  rw [←two_mul,←integral_const_mul,←integral_const_mul]
  exact setIntegral_congr_fun ms fun _ _ => by ring

theorem project_near {u : Form} (hu : ClosedLink u) (j : Fin 3)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset Freq, ∀ s ⊇ S, ∀ x ∈ polar,
      (∫ y in square, |u j (x,y) - form s (expansion hu probe) j (x,y)|) ≤
        ∫ _ in square, 2*δ := by
  obtain ⟨p,hp,close⟩ := angular_density hu.toRegular j hd
  obtain ⟨S,hS⟩ := finite_support hp (decide (j ≠ 0))
  refine ⟨S,?_⟩
  intro s hs x hx
  obtain ⟨a,ea⟩ := hS s hs x
  have hq : ContinuousOn (fun y => p (x,y)) square := by
    rw [funext ea]
    exact (synth_cont _ _ _ _).continuousOn
  have fg := tor_cont (hu.cont j) hx
  have fp := tor_cont (form_cont s (expansion hu probe) j) hx
  apply tor_best fg fp hq (project_self hu probe (all_ok s) hx j) _ hd (fun y hy => close (x,y) ⟨hx,hy⟩)
  simpa only [←funext ea] using synth_test s probe fp fg (project_values hu probe (all_ok s) hx j) a

end Ricci5.EguchiHanson.Link.Mode
