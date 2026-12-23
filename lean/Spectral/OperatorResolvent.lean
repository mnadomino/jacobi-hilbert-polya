import Spectral.OperatorLaplace

/-! Algebra of the resolvent (G - w)⁻¹ on the translation quotient.
Reflection gives a second half-plane only for an even generating vector. -/

noncomputable section

namespace HilbertPolya.Spectral.Translation

variable {K : X} {w v : ℂ}

/-- The sign corresponds to G - w. The two parameters may coincide. -/
theorem D_sub (K : X) (hw : 1 < w.im) (hv : 1 < v.im) :
    D K w hw - D K v hv = (w - v) • (D K w hw ∘L D K v hv) := by
  apply ContinuousLinearMap.ext
  intro y
  have h := (hasG_D hv y).laplace hw
  rw [map_sub, map_add, map_smul, map_smul] at h
  change D K w hw y - D K v hv y = (w - v) • D K w hw (D K v hv y)
  refine (congrArg (D K w hw y - ·) h.symm).trans ?_
  rw [sub_smul]
  abel

/-- Apply D(w) to the graph at D(v)y. This avoids division by w - v. -/
theorem D_commute (K : X) (hw : 1 < w.im) (hv : 1 < v.im) :
    D K w hw ∘L D K v hv = D K v hv ∘L D K w hw := by
  apply ContinuousLinearMap.ext
  intro y
  have h := ((hasG_D hv y).apply_D hw).laplace hv
  rw [map_add, map_smul, add_sub_cancel_right] at h
  exact h.symm

variable (hK : reflect K = K)

private theorem upper_neg (hw : w.im < -1) : 1 < (-w).im := by
  rw [Complex.neg_im]
  linarith

/-- The change of sign comes from R (G + w) R = -(G - w) on the domain. -/
def DLower (hK : reflect K = K) (w : ℂ) (hw : w.im < -1) : Y K →L[ℂ] Y K :=
  -(R hK ∘L D K (-w) (upper_neg hw) ∘L R hK)

theorem DLower_apply (hw : w.im < -1) (y : Y K) :
    DLower hK w hw y = -R hK (D K (-w) (upper_neg hw) (R hK y)) := rfl

theorem R_D_R (hw : 1 < w.im) :
    R hK ∘L D K w hw ∘L R hK =
      -DLower hK (-w) (by rw [Complex.neg_im]; exact neg_lt_neg hw) := by
  simp only [DLower, neg_neg]

theorem hasG_DLower (hw : w.im < -1) (y : Y K) :
    HasG (DLower hK w hw y) (y + w • DLower hK w hw y) := by
  have h := ((hasG_D (upper_neg hw) (R hK y)).reflect hK).smul (-1)
  simpa only [DLower_apply, one_smul, neg_neg, map_add, map_neg, map_smul, R_twice,
    neg_smul, smul_neg] using h

theorem DLower_mem_domain (hw : w.im < -1) (y : Y K) :
    DLower hK w hw y ∈ domain K :=
  mem_domain.mpr ⟨_, hasG_DLower hK hw y⟩

/-- Right inverse on the entire quotient. -/
theorem G_DLower (hw : w.im < -1) (y : Y K) :
    G K ⟨DLower hK w hw y, DLower_mem_domain hK hw y⟩ - w • DLower hK w hw y = y := by
  rw [(G_eq_iff _).mpr (hasG_DLower hK hw y), add_sub_cancel_right]

/-- Left inverse on the generator domain. -/
theorem DLower_G (hw : w.im < -1) (y : domain K) :
    DLower hK w hw (G K y - w • y.val) = y.val := by
  have h := ((has_G y).reflect hK).laplace (upper_neg hw)
  rw [neg_smul, neg_sub_neg, ← neg_sub, map_neg] at h
  rw [DLower_apply, map_sub, map_smul, ← map_neg, h, R_twice]

theorem range_DLower (hw : w.im < -1) :
    Set.range (DLower hK w hw) = (domain K : Set (Y K)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact DLower_mem_domain hK hw x
  · intro hy
    exact ⟨_, DLower_G hK hw ⟨y, hy⟩⟩

theorem norm_DLower (hw : w.im < -1) :
    ‖DLower hK w hw‖ ≤ (-w.im - 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (by linarith)) fun y => ?_
  rw [DLower_apply, norm_neg, norm_R]
  simpa only [Complex.neg_im, norm_R] using
    (D K (-w) (upper_neg hw)).le_of_opNorm_le (norm_D K (upper_neg hw)) (R hK y)

#check D_sub
#print axioms D_sub
#check D_commute
#print axioms D_commute
#check DLower_apply
#print axioms DLower_apply
#check R_D_R
#print axioms R_D_R
#check hasG_DLower
#print axioms hasG_DLower
#check DLower_mem_domain
#print axioms DLower_mem_domain
#check G_DLower
#print axioms G_DLower
#check DLower_G
#print axioms DLower_G
#check range_DLower
#print axioms range_DLower
#check norm_DLower
#print axioms norm_DLower

end HilbertPolya.Spectral.Translation
