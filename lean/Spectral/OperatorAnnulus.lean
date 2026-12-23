import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! Compact spectral gaps, outer Riesz cuts and rank stability in powers §3. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Real

namespace HilbertPolya.Spectral.Annulus

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : A} {K : Set ℂ} {r : ℝ}

theorem joint {z : ℂ} (hz : z ∈ resolventSet ℂ T) :
    ContinuousAt (fun p : A × ℂ => resolvent p.1 p.2) (T,z) := by
  have hc : Continuous (fun p : A × ℂ => algebraMap ℂ A p.2 - p.1) := by fun_prop
  exact (NormedRing.inverse_continuousAt hz.unit).comp
    (f := fun p : A × ℂ => algebraMap ℂ A p.2 - p.1) hc.continuousAt

theorem resolvent_cont (h : K ⊆ resolventSet ℂ T) : ContinuousOn (resolvent T) K := by
  intro z hz
  exact ((joint (h hz)).comp (f := fun x : ℂ => (T,x))
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

theorem stable (hc : IsCompact K) (h : K ⊆ resolventSet ℂ T) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ S in 𝓝 T, K ⊆ resolventSet ℂ S ∧ ∀ z ∈ K, ‖resolvent S z‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := (hc.image_of_continuousOn (resolvent_cont h)).isBounded.exists_pos_norm_lt
  let W := {p : A × ℂ | p.2 ∈ resolventSet ℂ p.1 ∧ ‖resolvent p.1 p.2‖ < M}
  have hW : ({T} : Set A) ×ˢ K ⊆ interior W := by
    rintro ⟨S,z⟩ ⟨(rfl : S = T),hz⟩
    have ho : IsOpen {p : A × ℂ | p.2 ∈ resolventSet ℂ p.1} :=
      Units.isOpen.preimage (show Continuous (fun p : A × ℂ => algebraMap ℂ A p.2 - p.1) by fun_prop)
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (ho.mem_nhds (show z ∈ resolventSet ℂ _ from h hz))
      ((joint (h hz)).norm (gt_mem_nhds (hb _ (mem_image_of_mem _ hz))))
  obtain ⟨U,V,hU,_,hT,hK,hUV⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior hW
  refine ⟨M,hM,?_⟩
  filter_upwards [hU.mem_nhds (hT (mem_singleton T))] with S hs
  have hw (z : ℂ) (hz : z ∈ K) : (S,z) ∈ W := interior_subset (hUV ⟨hs,hK hz⟩)
  exact ⟨fun z hz => (hw z hz).1,fun z hz => (hw z hz).2.le⟩

theorem lipschitz (hc : IsCompact K) (h : K ⊆ resolventSet ℂ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in 𝓝 T, K ⊆ resolventSet ℂ S ∧
      ∀ z ∈ K, ‖resolvent S z - resolvent T z‖ ≤ C * ‖S - T‖ := by
  obtain ⟨M,hM,hb⟩ := stable hc h
  have ht := hb.self_of_nhds
  refine ⟨M*M,by positivity,?_⟩
  filter_upwards [hb] with S hs
  refine ⟨hs.1,fun z hz => ?_⟩
  rw [spectrum.resolvent_sub_resolvent (hs.1 hz) (h hz),mul_right_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hs.2 z hz) (norm_nonneg _)))
    (ht.2 z hz) (norm_nonneg _) (by positivity))

theorem uniform (hc : IsCompact K) (h : K ⊆ resolventSet ℂ T) :
    TendstoUniformlyOn (fun S : A => resolvent S) (resolvent T) (𝓝 T) K := by
  obtain ⟨C,_,hl⟩ := lipschitz hc h
  have ht : Tendsto (fun S => C * ‖S - T‖) (𝓝 T) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 T) (𝓝 T)).sub_const T).norm.const_mul C
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hl,ht.eventually (gt_mem_nhds hε)] with S hs hS z hz
  rw [dist_comm,dist_eq_norm]
  exact (hs.2 z hz).trans_lt hS

def band (a b : ℝ) : Set ℂ := {z | ‖z‖ ∈ Icc a b}

theorem compact_band (a b : ℝ) : IsCompact (band a b) := by
  refine (isCompact_closedBall (0:ℂ) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) ?_
  exact fun z hz => mem_closedBall_zero_iff.mpr hz.2

theorem gap (hr : 0 < r) (h : sphere 0 r ⊆ resolventSet ℂ T) :
    ∃ a b : ℝ, 0 < a ∧ a < r ∧ r < b ∧ band a b ⊆ resolventSet ℂ T := by
  have ho := ((spectrum.isCompact (𝕜 := ℂ) T).image continuous_norm).isClosed.isOpen_compl
  have hn : r ∈ (norm '' spectrum ℂ T)ᶜ := by
    rintro ⟨z,hz,rfl⟩
    exact hz (h (mem_sphere_zero_iff_norm.mpr rfl))
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp ho r hn
  let d := min δ r / 2
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d < r := by unfold d; linarith [min_le_right δ r]
  have hd₂ : d < δ := by unfold d; linarith [min_le_left δ r]
  refine ⟨r-d,r+d,by linarith,by linarith,by linarith,fun z hz => ?_⟩
  by_contra he
  have hm : ‖z‖ ∈ ball r δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact hs hm ⟨z,he,rfl⟩

#check joint
#print axioms joint
#check resolvent_cont
#print axioms resolvent_cont
#check stable
#print axioms stable
#check lipschitz
#print axioms lipschitz
#check uniform
#print axioms uniform
#check band
#print axioms band
#check compact_band
#print axioms compact_band
#check gap
#print axioms gap
end Algebra
section Contour
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : A} {r a b : ℝ}

def inside (r : ℝ) (T : A) : A := (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0,r), resolvent T z

def outside (r : ℝ) (T : A) : A := 1 - inside r T

theorem inside_continuous (hr : 0 < r) (h : sphere 0 r ⊆ resolventSet ℂ T) :
    ContinuousAt (inside r) T := by
  have hc := isCompact_sphere (0:ℂ) r
  obtain ⟨_,_,hb⟩ := stable hc h
  exact ((uniform hc h).tendsto_circleIntegral_of_continuousOn hr.le
    (hb.mono fun _ hs => resolvent_cont hs.1)).const_smul _

theorem outside_continuous (hr : 0 < r) (h : sphere 0 r ⊆ resolventSet ℂ T) :
    ContinuousAt (outside r) T :=
  continuousAt_const.sub (inside_continuous hr h)

theorem outside_limit (hr : 0 < r) (h : sphere 0 r ⊆ resolventSet ℂ T)
    {ι : Type*} {l : Filter ι} {S : ι → A} (hs : Tendsto S l (𝓝 T)) :
    Tendsto (fun i => outside r (S i)) l (𝓝 (outside r T)) :=
  (outside_continuous hr h).tendsto.comp hs

theorem holomorphic {z : ℂ} (h : z ∈ resolventSet ℂ T) :
    DifferentiableAt ℂ (resolvent T) z := by
  have hc : Differentiable ℂ (fun w : ℂ => algebraMap ℂ A w - T) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    fun_prop
  exact (differentiableAt_inverse h).comp z hc.differentiableAt

theorem inside_eq (ha : 0 < a) (hab : a ≤ b) (h : band a b ⊆ resolventSet ℂ T) :
    inside b T = inside a T := by
  have hd : closedBall 0 b \ ball 0 a ⊆ resolventSet ℂ T := by
    intro z hz
    exact h ⟨le_of_not_gt (mt mem_ball_zero_iff.mpr hz.2),mem_closedBall_zero_iff.mp hz.1⟩
  unfold inside
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable ha hab
    countable_empty (resolvent_cont hd)
  exact fun _ hz => holomorphic (hd ⟨ball_subset_closedBall hz.1.1,
    mt (fun h' => ball_subset_closedBall h') hz.1.2⟩)

end Contour

section Rank
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {P Q : H →L[ℂ] H}

def ran (P : H →L[ℂ] H) := P.toLinearMap.range

theorem fixed_of_mem (hp : P*P = P) {x : H} (hx : x ∈ ran P) : P x = x := by
  obtain ⟨y,rfl⟩ := hx
  exact DFunLike.congr_fun hp y

def compare (P Q : H →L[ℂ] H) : ran P →ₗ[ℂ] ran Q :=
  Q.toLinearMap.rangeRestrict.comp (ran P).subtype

theorem injective_compare (hp : P*P = P) (hd : ‖P-Q‖ < 1) :
    Function.Injective (compare P Q) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have hq : Q x = 0 := congrArg Subtype.val hx
  have hl := (P-Q).le_opNorm (x : H)
  rw [sub_apply,fixed_of_mem hp x.property,hq,sub_zero] at hl
  by_contra hn
  exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left (norm_pos_iff.mpr
    (show (x:H) ≠ 0 from fun h => hn (Subtype.ext h))) hd)

theorem rank_eq (hp : P*P = P) (hq : Q*Q = Q) (hd : ‖P-Q‖ < 1)
    [FiniteDimensional ℂ (ran P)] :
    FiniteDimensional ℂ (ran Q) ∧ Module.finrank ℂ (ran Q) = Module.finrank ℂ (ran P) := by
  have h₁ := injective_compare hp hd
  rw [norm_sub_rev] at hd
  have h₂ := injective_compare hq hd
  have : FiniteDimensional ℂ (ran Q) := FiniteDimensional.of_injective _ h₂
  exact ⟨this,le_antisymm (LinearMap.finrank_le_finrank_of_injective h₂)
    (LinearMap.finrank_le_finrank_of_injective h₁)⟩

theorem rank_stable (hp : P*P = P) [FiniteDimensional ℂ (ran P)]
    {ι : Type*} {l : Filter ι} {S : ι → H →L[ℂ] H}
    (hs : Tendsto S l (𝓝 P)) (he : ∀ᶠ i in l, S i * S i = S i) :
    ∀ᶠ i in l, FiniteDimensional ℂ (ran (S i)) ∧
      Module.finrank ℂ (ran (S i)) = Module.finrank ℂ (ran P) := by
  filter_upwards [he,Metric.tendsto_nhds.mp hs 1 one_pos] with i hi hd
  rw [dist_comm,dist_eq_norm] at hd
  exact rank_eq hp hi hd

end Rank

#check inside
#print axioms inside
#check outside
#print axioms outside
#check inside_continuous
#print axioms inside_continuous
#check outside_continuous
#print axioms outside_continuous
#check outside_limit
#print axioms outside_limit
#check holomorphic
#print axioms holomorphic
#check inside_eq
#print axioms inside_eq
#check ran
#print axioms ran
#check fixed_of_mem
#print axioms fixed_of_mem
#check compare
#print axioms compare
#check injective_compare
#print axioms injective_compare
#check rank_eq
#print axioms rank_eq
#check rank_stable
#print axioms rank_stable

theorem circles {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {T : A} {r : ℝ} (hr : 0 < r) (h : sphere 0 r ⊆ resolventSet ℂ T) :
    ∃ a b R M : ℝ, 0 < a ∧ a < r ∧ r < b ∧ b < R ∧ 0 < M ∧
      (∀ᶠ S in 𝓝 T, ‖S‖ < R ∧ (band a b ∪ sphere 0 R) ⊆ resolventSet ℂ S ∧
        ∀ z ∈ band a b ∪ sphere 0 R, ‖resolvent S z‖ ≤ M) ∧
      TendstoUniformlyOn (fun S : A => resolvent S) (resolvent T) (𝓝 T)
        (band a b ∪ sphere 0 R) := by
  obtain ⟨a,b,ha,har,hrb,hg⟩ := gap hr h
  obtain ⟨R,hR⟩ := exists_gt (max b (max ‖T‖ (‖T‖ * ‖(1:A)‖)))
  obtain ⟨hb,hT,hm⟩ := (max_lt_iff.mp hR).imp_right max_lt_iff.mp
  have hc := (compact_band a b).union (isCompact_sphere (0:ℂ) R)
  have hu : band a b ∪ sphere 0 R ⊆ resolventSet ℂ T := by
    refine union_subset hg fun z hz => ?_
    exact spectrum.mem_resolventSet_of_norm_lt_mul (hm.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm)
  obtain ⟨M,hM,he⟩ := stable hc hu
  exact ⟨a,b,R,M,ha,har,hrb,hb,hM, (continuousAt_id.norm.eventually (gt_mem_nhds hT)).and he,
    uniform hc hu⟩

theorem finite_of_compact_projection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P : H →L[ℂ] H} (hp : P*P = P) (hc : IsCompactOperator P) :
    FiniteDimensional ℂ (ran P) := by
  have he : (ran P : Set H) = {x | P x = x} := by
    ext x
    exact ⟨fixed_of_mem hp,fun hx => ⟨x,hx⟩⟩
  have hh : IsClosed (ran P : Set H) := he.symm ▸ isClosed_eq P.continuous continuous_id
  have hv (x : ran P) : (P ∘ (ran P).subtypeL) x ∈ ran P := ⟨x,rfl⟩
  have hq := (hc.comp_clm (ran P).subtypeL).codRestrict hv hh
  have hi : Set.codRestrict (P ∘ (ran P).subtypeL) (ran P) hv = id :=
    funext fun x => Subtype.ext (fixed_of_mem hp x.property)
  rw [hi] at hq
  exact FiniteDimensional.of_isCompactOperator_id hq

/-- Only the contour algebra remains in these two inputs. -/
theorem outside_rank_of {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {r : ℝ} (hr : 0 < r) (h : sphere 0 r ⊆ resolventSet ℂ T)
    (hc : IsCompactOperator (outside (A := H →L[ℂ] H) r T))
    (he : ∀ S : H →L[ℂ] H, sphere 0 r ⊆ resolventSet ℂ S → outside r S * outside r S = outside r S) :
    ∀ᶠ S in 𝓝 T, FiniteDimensional ℂ (ran (outside r S)) ∧
      Module.finrank ℂ (ran (outside r S)) = Module.finrank ℂ (ran (outside r T)) := by
  have : FiniteDimensional ℂ (ran (outside r T)) := finite_of_compact_projection (he T h) hc
  obtain ⟨_,_,hs⟩ := stable (isCompact_sphere _ _) h
  exact rank_stable (S := outside r) (he T h) (outside_continuous hr h).tendsto
    (hs.mono fun S hS => he S hS.1)

#check circles
#print axioms circles
#check finite_of_compact_projection
#print axioms finite_of_compact_projection
#check outside_rank_of
#print axioms outside_rank_of

end HilbertPolya.Spectral.Annulus
