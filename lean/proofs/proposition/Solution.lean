import Target
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.LinearCombination

open KrishnaSmaleMeanValue

private abbrev CircleAlgebra := C(Circle, ℂ)

private noncomputable def coordinate : CircleAlgebra := ⟨Subtype.val, continuous_subtype_val⟩

/-- A square root on the circle would have a sign that changes after one turn. -/
private theorem no_continuous_square_root (f : CircleAlgebra)
    (hf : ∀ u : Circle, f u ^ 2 = (u : ℂ)) : False := by
  let g : ℝ → ℂ := fun t => f (Circle.exp (t + t)) * ((Circle.exp t : ℂ)⁻¹)
  have hg : Continuous g := by
    have hparam : Continuous (fun t : ℝ => Circle.exp (t + t)) :=
      Circle.exp.continuous.comp (continuous_id.add continuous_id)
    have hcoe : Continuous (fun t : ℝ => (Circle.exp t : ℂ)) :=
      continuous_subtype_val.comp Circle.exp.continuous
    exact (f.continuous.comp hparam).mul (hcoe.inv₀ fun t => (Circle.exp t).coe_ne_zero)
  have hg_sq (t : ℝ) : g t ^ 2 = 1 := by
    dsimp [g]
    rw [mul_pow, hf, Circle.exp_add, Circle.coe_mul, ← sq, ← mul_pow]
    simp only [Circle.coe_exp, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
  have hg_sign (t : ℝ) : (g t).re = 1 ∨ (g t).re = -1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (g t) (1 : ℂ) (by simpa using hg_sq t) with h | h
    · left
      simp [h]
    · right
      simp [h]
  have hturn : Circle.exp (Real.pi + Real.pi) = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one, Complex.ofReal_add]
    rw [← two_mul, Complex.exp_two_pi_mul_I]
  have hg_zero : g 0 = f 1 := by simp [g]
  have hg_pi : g Real.pi = -f 1 := by
    change f (Circle.exp (Real.pi + Real.pi)) * (↑(Circle.exp Real.pi) : ℂ)⁻¹ = -f 1
    rw [hturn, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  have endpoint_neg : (g Real.pi).re = -(g 0).re := by
    rw [hg_pi, hg_zero, Complex.neg_re]
  let s := Set.range (fun t : ℝ => (g t).re)
  have hs : s.OrdConnected :=
    (isPreconnected_range (Complex.continuous_re.comp hg)).ordConnected
  have hzero : (g 0).re ∈ s := ⟨0, rfl⟩
  have hpi : (g Real.pi).re ∈ s := ⟨Real.pi, rfl⟩
  have hbetween : (0 : ℝ) ∈ s := by
    rcases hg_sign 0 with h | h
    · rw [endpoint_neg, h] at hpi
      rw [h] at hzero
      exact hs.out hpi hzero (by norm_num)
    · rw [endpoint_neg, h, neg_neg] at hpi
      rw [h] at hzero
      exact hs.out hzero hpi (by norm_num)
  obtain ⟨t, ht⟩ := hbetween
  change (g t).re = 0 at ht
  rcases hg_sign t with h | h
  · rw [h] at ht
    norm_num at ht
  · rw [h] at ht
    norm_num at ht

private noncomputable def eta : ℂ := (Real.sqrt 3 : ℂ) * Complex.I

private lemma eta_sq : eta ^ 2 = -3 := by
  rw [eta, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private noncomputable def roots : Fin 3 → CircleAlgebra :=
  ![2 * (coordinate + 1),
    -(coordinate + 1) + ContinuousMap.const Circle eta * (coordinate - 1),
    -(coordinate + 1) - ContinuousMap.const Circle eta * (coordinate - 1)]

private lemma cubic_deriv (w : CircleAlgebra) (u : Circle) :
    (deriv roots w) u = 3 * (w u ^ 2 - 4 * (u : ℂ)) := by
  have hu : coordinate u = (u : ℂ) := rfl
  have htwo : (2 : CircleAlgebra) u = (2 : ℂ) := rfl
  simp [deriv, Fin.sum_univ_three, List.ofFn_succ, List.eraseIdx, factorProd, roots, hu, htwo]
  linear_combination (-(u : ℂ) ^ 2 + 2 * (u : ℂ) - 1) * eta_sq

private theorem cubic_has_no_critical_point (w : CircleAlgebra) : deriv roots w ≠ 0 := by
  intro hw
  let f : CircleAlgebra := ContinuousMap.const Circle ((1 : ℂ) / 2) * w
  apply no_continuous_square_root f
  intro u
  have hz : (deriv roots w) u = 0 := by rw [hw, ContinuousMap.zero_apply]
  rw [cubic_deriv] at hz
  have hw_sq : w u ^ 2 = 4 * (u : ℂ) := by
    rcases mul_eq_zero.mp hz with h | h
    · norm_num at h
    · exact sub_eq_zero.mp h
  change ((1 / 2 : ℂ) * w u) ^ 2 = (u : ℂ)
  rw [mul_pow, hw_sq]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨w, hw, _⟩ := h CircleAlgebra 3 (by decide) roots 0 (cubic_has_no_critical_point 0)
  exact cubic_has_no_critical_point w hw
