/-!
# Fabry gaps and finite fibres of entire functions

The coefficients are indexed by all natural numbers, including zero.
The coefficient at zero is allowed to change when translating the range.
-/

namespace Fabry517

open Filter Set
open scoped Topology

noncomputable section

/-- An everywhere convergent ordinary power series. -/
def Expands (c : ℕ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, HasSum (fun j => c j * z ^ j) (F z)

/-- A sequence with nonzero entries at arbitrarily large indices. -/
def UnboundedSupport (c : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ j, N < j ∧ c j ≠ 0

def sparse (n : ℕ → ℕ) (a : ℕ → ℂ) : ℕ → ℂ :=
  Function.extend n a 0

def shiftValue (c : ℕ → ℂ) (w : ℂ) (j : ℕ) : ℂ :=
  c j - if j = 0 then w else 0

theorem sparse_apply {n : ℕ → ℕ} (hn : StrictMono n) (a : ℕ → ℂ) (k : ℕ) :
    sparse n a (n k) = a k :=
  hn.injective.extend_apply a 0 k

theorem sparse_outside {n : ℕ → ℕ} {a : ℕ → ℂ} {j : ℕ} (hj : j ∉ Set.range n) :
    sparse n a j = 0 :=
  Function.extend_apply' (f := n) a (0 : ℕ → ℂ) j hj

theorem expand_sparse {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) : Expands (sparse n a) f := by
  intro z
  refine (hn.injective.hasSum_iff (f := fun j => sparse n a j * z ^ j) ?_).mp ?_
  · intro j hj
    simp [sparse_outside hj]
  · refine (hf z).congr_fun ?_
    intro k
    simp only [Function.comp_apply, sparse_apply hn]

theorem Expands.shift {c : ℕ → ℂ} {f : ℂ → ℂ} (hf : Expands c f) (w : ℂ) :
    Expands (shiftValue c w) (fun z => f z - w) := by
  intro z
  have hw : HasSum (fun j : ℕ => (if j = 0 then w else 0) * z ^ j) w := by
    have h := hasSum_ite_eq (0 : ℕ) w
    refine h.congr_fun ?_
    intro j
    by_cases hj : j = 0 <;> simp [hj]
  simpa only [shiftValue, sub_mul] using (hf z).sub hw

theorem shift_unbounded {n : ℕ → ℕ} {a : ℕ → ℂ} (hn : StrictMono n)
    (ha : ∀ k, a k ≠ 0) (w : ℂ) : UnboundedSupport (shiftValue (sparse n a) w) := by
  intro N
  have h : N < n (N + 1) := lt_of_lt_of_le (Nat.lt_succ_self N) (hn.id_le _)
  refine ⟨n (N + 1), h, ?_⟩
  simp [shiftValue, sparse_apply hn, (Nat.zero_le N |>.trans_lt h).ne', ha]

/-- The significant indices below a variable endpoint. -/
def significant (c : ℕ → ℂ) (r X y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range ⌈y⌉₊).filter fun j =>
    (j : ℝ) ≤ X ∧ Real.exp (-X) ≤ ‖c j‖ * r ^ j

theorem mem_significant {c : ℕ → ℂ} {r X y : ℝ} {j : ℕ} :
    j ∈ significant c r X y ↔
    (j : ℝ) < y ∧ (j : ℝ) ≤ X ∧ Real.exp (-X) ≤ ‖c j‖ * r ^ j := by
  simp only [significant, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]

theorem significant_ne_zero {c : ℕ → ℂ} {r X y : ℝ} {j : ℕ}
    (hj : j ∈ significant c r X y) : c j ≠ 0 := by
  intro hz
  have h := (mem_significant.mp hj).2.2
  rw [hz, norm_zero, zero_mul] at h
  exact (Real.exp_pos _).not_ge h

/-- The endpoint can move to the nearest complete period. -/
def Counting (c : ℕ → ℂ) (r X η Y₀ : ℝ) : Prop :=
  ∀ Y : ℝ, Y₀ ≤ Y → Y ≤ X → ∃ y ∈ Set.Icc (Y / 2) Y,
    ((significant c r X y).card : ℝ) ≤ η * y

theorem fabry_index_bound {n : ℕ → ℕ} (hn : HasFabryGaps n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ k : ℕ, (n k : ℝ) < y → (k : ℝ) < δ * y := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hn.2.eventually (eventually_ge_atTop (1 / δ)))
  filter_upwards [eventually_gt_atTop ((K : ℝ) / δ)] with y hy
  intro k hk
  by_cases hkK : k ≤ K
  · exact lt_of_le_of_lt (Nat.cast_le.mpr hkK) (by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp hy)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hratio : 1 / δ ≤ (n k : ℝ) / k := hK k (by omega)
  have hmul := (div_le_div_iff₀ hδ hk0).mp hratio
  rw [one_mul] at hmul
  rw [mul_comm]
  exact hmul.trans_lt (mul_lt_mul_of_pos_right hk hδ)

theorem fabry_card_bound {n : ℕ → ℕ} (hn : HasFabryGaps n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ s : Finset ℕ,
      (∀ j ∈ s, (j : ℝ) < y ∧ (j = 0 ∨ j ∈ Set.range n)) → (s.card : ℝ) ≤ η * y := by
  have hδ : 0 < η / 2 := by positivity
  filter_upwards [fabry_index_bound hn hδ, eventually_ge_atTop (4 / η)] with y hy hy4
  have hy0 : 0 ≤ y := le_trans (by positivity : (0 : ℝ) ≤ 4 / η) hy4
  have h4 := (div_le_iff₀ hη).mp hy4
  intro s hs
  let t := (Finset.range ⌈η / 2 * y⌉₊).image n
  have hst : s ⊆ insert 0 t := by
    intro j hj
    obtain ⟨hj', hj0 | ⟨k, rfl⟩⟩ := hs j hj
    · exact Finset.mem_insert.mpr (Or.inl hj0)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_ceil.mpr (hy k hj')), rfl⟩))
  have hcard : s.card ≤ ⌈η / 2 * y⌉₊ + 1 := by
    refine (Finset.card_le_card hst).trans ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.add_le_add_right (Finset.card_image_le.trans (le_of_eq (Finset.card_range _))) _
  have hc := Nat.ceil_lt_add_one (mul_nonneg hδ.le hy0)
  have hs' : (s.card : ℝ) ≤ (⌈η / 2 * y⌉₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

theorem initial_counting {n : ℕ → ℕ} (hn : HasFabryGaps n) (a : ℕ → ℂ) (w : ℂ)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ r X : ℝ, Counting (shiftValue (sparse n a) w) r X η Y₀ := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (fabry_card_bound hn hη)
  refine ⟨max 1 Y₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r X Y hY _
  have hy : 1 ≤ Y := (le_max_left _ _).trans hY
  refine ⟨Y, ⟨by linarith, le_rfl⟩, hY₀ Y ((le_max_right _ _).trans hY) _ ?_⟩
  intro j hj
  refine ⟨(mem_significant.mp hj).1, or_iff_not_imp_left.mpr ?_⟩
  intro hj0
  by_contra hjn
  exact significant_ne_zero hj (by simp [shiftValue, hj0, sparse_outside hjn])


/- ## Coefficients and entire functions -/

def taylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0

theorem taylor_expands {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Expands (taylorCoeff f) f := by
  intro z
  simpa only [taylorCoeff, smul_eq_mul, sub_zero, mul_assoc, mul_left_comm, mul_comm]
    using Complex.hasSum_taylorSeries_of_entire hf 0 z

theorem Expands.abs_sum {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f)
    {r : ℝ} (hr : 0 ≤ r) : Summable (fun j => ‖c j‖ * r ^ j) := by
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    using (hc (r : ℂ)).summable.norm

theorem Expands.onBall {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 ⊤ := by
  refine ⟨?_, by simp, ?_⟩
  · apply le_of_eq
    symm
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa only [FormalMultilinearSeries.ofScalars_norm] using hc.abs_sum r.coe_nonneg
  · intro z _
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, zero_add] using hc z

theorem Expands.entire {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) : Differentiable ℂ f := by
  intro z
  exact (hc.onBall.analyticAt_of_mem (y := z) (Metric.mem_eball.mpr (edist_lt_top _ _))).differentiableAt

theorem Expands.unique {c d : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) (hd : Expands d f) :
    c = d :=
  FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hc.onBall.hasFPowerSeriesAt.eq_formalMultilinearSeries hd.onBall.hasFPowerSeriesAt)

theorem Expands.eq_taylor {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) : c = taylorCoeff f :=
  hc.unique (taylor_expands hc.entire)

theorem Expands.at_zero {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) : c 0 = f 0 := by
  rw [hc.eq_taylor]
  simp [taylorCoeff]

theorem Expands.add {c d : ℕ → ℂ} {f g : ℂ → ℂ} (hc : Expands c f) (hd : Expands d g) :
    Expands (fun j => c j + d j) (fun z => f z + g z) := by
  intro z
  simpa only [add_mul] using (hc z).add (hd z)

theorem Expands.sub {c d : ℕ → ℂ} {f g : ℂ → ℂ} (hc : Expands c f) (hd : Expands d g) :
    Expands (fun j => c j - d j) (fun z => f z - g z) := by
  intro z
  simpa only [sub_mul] using (hc z).sub (hd z)

theorem Expands.scale {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) (u : ℂ) :
    Expands (fun j => u * c j) (fun z => u * f z) := by
  intro z
  simpa only [mul_assoc] using (hc z).mul_left u

theorem Expands.rotate {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) (u : ℂ) :
    Expands (fun j => c j * u ^ j) (fun z => f (u * z)) := by
  intro z
  simpa only [mul_pow, mul_assoc] using hc (u * z)

/-- Keeping any subset of the coefficients preserves entire convergence. -/
theorem Expands.restrict {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f)
    {d : ℕ → ℂ} (hd : ∀ j, d j = 0 ∨ d j = c j) :
    Expands d (fun z => ∑' j, d j * z ^ j) := by
  intro z
  apply Summable.hasSum
  apply Summable.of_norm_bounded (g := fun j => ‖c j‖ * ‖z‖ ^ j) (hc.abs_sum (norm_nonneg z))
  intro j
  rcases hd j with h | h
  · rw [h, zero_mul, norm_zero]
    positivity
  · rw [h, norm_mul, norm_pow]

/- ## Removing finitely many zeros -/

theorem remove_at {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : {z | f z = 0}.Finite)
    (x : ℂ) : ∃ m : ℕ, ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h x ≠ 0 ∧
      ∀ z, f z = (z - x) ^ m * h z := by
  classical
  have hne : ¬ ∀ᶠ z in 𝓝 x, f z = 0 :=
    fun he => infinite_of_mem_nhds x (s := {z | f z = 0}) he hfin
  obtain ⟨m, g, hg, hgx, hloc⟩ :=
    (hf.analyticAt x).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  let h := fun z => if z = x then g x else f z / (z - x) ^ m
  have hnear : h =ᶠ[𝓝 x] g := by
    filter_upwards [hloc] with z hz
    by_cases he : z = x
    · simp [h, he]
    · simp only [h, ite_eq_right he, hz, smul_eq_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr he))
  refine ⟨m, h, ?_, by simpa only [hnear.eq_of_nhds] using hgx, ?_⟩
  · intro z
    by_cases he : z = x
    · subst z
      exact hg.differentiableAt.congr_of_eventuallyEq hnear
    · have hdiv : DifferentiableAt ℂ (fun w => f w / (w - x) ^ m) z :=
        (hf z).div ((differentiableAt_id.sub_const x).pow m) (pow_ne_zero _ (sub_ne_zero.mpr he))
      apply hdiv.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds he] with w hw
      exact ite_eq_right hw
  · intro z
    by_cases he : z = x
    · subst z
      simpa only [h, ite_eq_left rfl, smul_eq_mul] using hloc.self_of_nhds
    · simp only [h, ite_eq_right he]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr he))).symm

theorem remove_zeros {S : Set ℂ} (hS : S.Finite) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hz : {z | f z = 0} ⊆ S) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      (∀ z, h z ≠ 0) ∧ ∀ z, f z = P.eval z * h z := by
  induction S, hS using Set.Finite.induction_on generalizing f with
  | empty =>
    refine ⟨1, one_ne_zero, f, hf, fun z he => ?_, fun z => by simp⟩
    exact hz (show z ∈ {z | f z = 0} from he)
  | @insert x S _ hS ih =>
    obtain ⟨m, h, hh, hhx, he⟩ := remove_at hf ((hS.insert x).subset hz) x
    have hsub : {z | h z = 0} ⊆ S := by
      intro z hz0
      change h z = 0 at hz0
      have hfz : f z = 0 := by rw [he, hz0, mul_zero]
      rcases Set.mem_insert_iff.mp (hz (show z ∈ {z | f z = 0} from hfz)) with rfl | hmem
      · exact (hhx hz0).elim
      · exact hmem
    obtain ⟨P, hP, H, hH, hH0, hfac⟩ := ih hh hsub
    refine ⟨(Polynomial.X - Polynomial.C x) ^ m * P, ?_, H, hH, hH0, ?_⟩
    · exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x)) hP
    · intro z
      simp only [he z, hfac z, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_assoc]


/-- The logarithmic derivative has a global primitive normalized at zero. -/
theorem logarithm_factor {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hne : ∀ z, h z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧
      ∀ z, h z = h 0 * Complex.exp (g z) := by
  have hd : Differentiable ℂ (fun z => deriv h z / h z) := hh.deriv.div hh hne
  obtain ⟨g, hg0, hg⟩ := hd.isExactOn_univ.with_val_at 0 0
  have hg' (z : ℂ) : HasDerivAt g (deriv h z / h z) z := hg z (mem_univ z)
  let H := fun z => h z * Complex.exp (-g z)
  have hH (z : ℂ) : HasDerivAt H 0 z := by
    have hprod := (hh z).hasDerivAt.mul (hg' z).neg.cexp
    have he : deriv h z * Complex.exp (-g z) + h z *
        (Complex.exp (-g z) * -(deriv h z / h z)) = 0 := by
      field_simp [hne z]
      ring
    rw [← he]
    exact hprod
  refine ⟨g, fun z => (hg' z).differentiableAt, hg0, ?_⟩
  intro z
  have hc := is_const_of_deriv_eq_zero (fun x => (hH x).differentiableAt)
    (fun x => (hH x).deriv) z 0
  change h z * Complex.exp (-g z) = h 0 * Complex.exp (-g 0) at hc
  rw [hg0, neg_zero, Complex.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem finite_zero_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfin : {z | f z = 0}.Finite) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧
      ∀ z, f z = P.eval z * Complex.exp (g z) := by
  obtain ⟨P, hP, h, hh, hne, hfac⟩ := remove_zeros hfin hf (Set.Subset.refl _)
  obtain ⟨g, hg, hg0, he⟩ := logarithm_factor hh hne
  refine ⟨P * Polynomial.C (h 0), mul_ne_zero hP (Polynomial.C_ne_zero.mpr (hne 0)),
    g, hg, hg0, ?_⟩
  intro z
  rw [hfac z, he z, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]


/- ## A differential recurrence and gaps -/

def convolution (c d : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), c j * d (m - j)

def weighted (c : ℕ → ℂ) (m : ℕ) : ℂ := (m : ℂ) * c m

def euler (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

theorem poly_expands (P : Polynomial ℂ) : Expands P.coeff (fun z => P.eval z) := by
  intro z
  change HasSum _ (P.eval z)
  rw [Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), zero_mul]

theorem Expands.mul {c d : ℕ → ℂ} {f g : ℂ → ℂ} (hc : Expands c f) (hd : Expands d g) :
    Expands (convolution c d) (fun z => f z * g z) := by
  intro z
  have h := hasSum_sum_range_mul_of_summable_norm (hc z).summable.norm (hd z).summable.norm
  rw [(hc z).tsum_eq, (hd z).tsum_eq] at h
  refine h.congr_fun ?_
  intro m
  rw [convolution, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : z ^ m = z ^ j * z ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  rw [he]
  ring

theorem Expands.derivative {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) :
    Expands (fun j => ((j + 1 : ℕ) : ℂ) * c (j + 1)) (deriv f) := by
  have he : (fun j => ((j + 1 : ℕ) : ℂ) * c (j + 1)) = taylorCoeff (deriv f) := by
    funext j
    rw [hc.eq_taylor]
    simp only [taylorCoeff, Nat.factorial_succ, Nat.cast_mul, iteratedDeriv_succ']
    have hn : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [mul_inv_rev, ← mul_assoc, mul_left_comm _ ((j.factorial : ℂ)⁻¹),
      mul_inv_cancel₀ hn, mul_one]
  rw [he]
  exact taylor_expands hc.entire.deriv

theorem Expands.euler {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) :
    Expands (weighted c) (Fabry517.euler f) := by
  intro z
  rw [← hasSum_nat_add_iff' 1]
  simp only [weighted, Fabry517.euler, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((hc.derivative z).mul_left z).congr_fun ?_
  intro j
  rw [pow_succ]
  ring

theorem euler_mul_exp {p g : ℂ → ℂ} (hp : Differentiable ℂ p) (hg : Differentiable ℂ g)
    (z : ℂ) :
    p z * euler (fun w => p w * Complex.exp (g w)) z =
      (euler p z + p z * euler g z) * (p z * Complex.exp (g z)) := by
  have h := (hp z).hasDerivAt.mul (hg z).hasDerivAt.cexp
  have he : deriv (fun w => p w * Complex.exp (g w)) z =
      deriv p z * Complex.exp (g z) + p z * (Complex.exp (g z) * deriv g z) := h.deriv
  simp only [euler, he]
  ring

theorem coefficient_identity {p g F : ℂ → ℂ} {u v c : ℕ → ℂ}
    (hp : Expands u p) (hg : Expands v g) (hF : Expands c F)
    (he : ∀ z, F z = p z * Complex.exp (g z)) :
    convolution u (weighted c) =
      convolution (fun j => weighted u j + convolution u (weighted v) j) c := by
  have hl := hp.mul hF.euler
  have hr := (hp.euler.add (hp.mul hg.euler)).mul hF
  have h : (fun z => p z * euler F z) =
      (fun z => (euler p z + p z * euler g z) * F z) := by
    rw [show F = fun z => p z * Complex.exp (g z) from funext he]
    exact funext (euler_mul_exp hp.entire hg.entire)
  rw [h] at hl
  exact hl.unique hr

theorem fabry_long_gap {n : ℕ → ℕ} (hn : HasFabryGaps n) (D : ℕ) :
    ∃ k, n k + D < n (k + 1) := by
  by_contra! h
  have hle (k : ℕ) : n k ≤ n 0 + k * D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul]
      specialize h k
      omega
  obtain ⟨k, hk, hk'⟩ := ((hn.2.eventually (eventually_gt_atTop ((n 0 : ℝ) + D))).and
    (eventually_ge_atTop 1)).exists
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  have hle' : (n k : ℝ) ≤ n 0 + (k : ℝ) * D := by exact_mod_cast hle k
  have hmul := (lt_div_iff₀ hkpos).mp (show (n 0 : ℝ) + D < (n k : ℝ) / k from hk)
  nlinarith [mul_le_mul_of_nonneg_left hk1 (show (0 : ℝ) ≤ n 0 by positivity)]

theorem before_gap_zero {n : ℕ → ℕ} {a : ℕ → ℂ} {w : ℂ} (hn : StrictMono n) {k j : ℕ}
    (hlo : n k < j) (hhi : j < n (k + 1)) :
    shiftValue (sparse n a) w j = 0 := by
  have hnr : j ∉ Set.range n := by
    rintro ⟨i, rfl⟩
    have := hn.lt_iff_lt.mp hlo
    have := hn.lt_iff_lt.mp hhi
    omega
  have hj0 : j ≠ 0 := by omega
  simp [shiftValue, hj0, sparse_outside hnr]


theorem convolution_bounded {u v : ℕ → ℂ} {M N : ℕ} (hu : ∀ j, M < j → u j = 0)
    (hv : ∀ j, N < j → v j = 0) {m : ℕ} (hm : M + N < m) : convolution u v m = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : M < j
  · rw [hu j hj, zero_mul]
  · rw [hv _ (by omega : N < m - j), mul_zero]

theorem convolution_initial {u v : ℕ → ℂ} {s m : ℕ} (hu : ∀ j, j < s → u j = 0)
    (hv : v 0 = 0) (hm : m ≤ s) : convolution u v m = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j < s
  · rw [hu j hj, zero_mul]
  · rw [Nat.sub_eq_zero_of_le (by omega : m ≤ j), hv, mul_zero]

theorem convolution_gap {u c : ℕ → ℂ} {s D m : ℕ}
    (hlo : ∀ j, j < s → u j = 0) (hhi : ∀ j, D < j → u j = 0)
    (hgap : ∀ i, i < m → m ≤ i + D → c i = 0) :
    convolution u c (m + s) = u s * c m := by
  rw [convolution, Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr (by omega))]
  · rw [Nat.add_sub_cancel]
  · intro j hj hjs
    by_cases h : j < s
    · rw [hlo j h, zero_mul]
    by_cases hD : D < j
    · rw [hhi j hD, zero_mul]
    have hj' := Finset.mem_range.mp hj
    rw [hgap _ (by omega) (by omega), mul_zero]


theorem recurrence_forbids_gap {u v c : ℕ → ℂ} {s M N m : ℕ}
    (hs : u s ≠ 0) (hlo : ∀ j, j < s → u j = 0)
    (hu : ∀ j, M < j → u j = 0) (hv : ∀ j, N < j → v j = 0)
    (hid : convolution u (weighted c) =
      convolution (fun j => weighted u j + convolution u (weighted v) j) c)
    (hgap : ∀ i, i < m → m ≤ i + (M + N) → c i = 0)
    (hcm : c m ≠ 0) : m = s := by
  let b := fun j => weighted u j + convolution u (weighted v) j
  have hu' : ∀ j, M + N < j → u j = 0 := fun j hj => hu j (by omega)
  have hv' : ∀ j, N < j → weighted v j = 0 := by
    intro j hj
    rw [weighted, hv j hj, mul_zero]
  have hinit (j) (hj : j ≤ s) : b j = (j : ℂ) * u j := by
    simp only [b, weighted, convolution_initial (v := weighted v) hlo
      (by simp [weighted]) hj, add_zero]
  have hb₁ (j) (hj : j < s) : b j = 0 := by rw [hinit j hj.le, hlo j hj, mul_zero]
  have hb₂ (j) (hj : M + N < j) : b j = 0 := by
    dsimp only [b]
    rw [convolution_bounded hu hv' hj, weighted, hu' j hj, mul_zero, add_zero]
  have hgap' (i) (hi : i < m) (hi' : m ≤ i + (M + N)) : weighted c i = 0 := by
    rw [weighted, hgap i hi hi', mul_zero]
  have he : convolution u (weighted c) (m + s) = convolution b c (m + s) :=
    congrFun hid (m + s)
  rw [convolution_gap hlo hu' hgap', convolution_gap hb₁ hb₂ hgap,
    hinit s le_rfl, weighted] at he
  have he' : (m : ℂ) * (u s * c m) = (s : ℂ) * (u s * c m) := by
    calc
      _ = u s * ((m : ℂ) * c m) := by ring
      _ = (s : ℂ) * u s * c m := he
      _ = _ := by ring
  exact_mod_cast (mul_right_cancel₀ (mul_ne_zero hs hcm) he')

theorem exponent_unbounded {P : Polynomial ℂ} (hP : P ≠ 0) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (w : ℂ)
    (he : Expands (shiftValue (sparse n a) w) (fun z => P.eval z * Complex.exp (g z))) :
    UnboundedSupport (taylorCoeff g) := by
  classical
  have hex : ∃ j, P.coeff j ≠ 0 := by
    by_contra! h
    exact hP (Polynomial.ext fun i => by rw [h, Polynomial.coeff_zero])
  let s := Nat.find hex
  have hs : P.coeff s ≠ 0 := Nat.find_spec hex
  have hlo (j) (hj : j < s) : P.coeff j = 0 := by
    by_contra h
    exact Nat.find_min hex hj h
  have hu (j) (hj : P.natDegree < j) : P.coeff j = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hj
  have hs' : s ≤ P.natDegree := le_of_not_gt (fun h => hs (hu s h))
  intro N
  by_contra! hv
  obtain ⟨k, hk⟩ := fabry_long_gap hn (P.natDegree + N)
  let c := shiftValue (sparse n a) w
  have hgap (i) (hi : i < n (k + 1)) (hi' : n (k + 1) ≤ i + (P.natDegree + N)) :
      c i = 0 := before_gap_zero hn.1 (by omega : n k < i) hi
  have hcm : c (n (k + 1)) ≠ 0 := by
    have h0 : n (k + 1) ≠ 0 := by omega
    simp [c, shiftValue, h0, sparse_apply hn.1, ha]
  have hid := coefficient_identity (poly_expands P) (taylor_expands hg) he (fun _ => rfl)
  have hm := recurrence_forbids_gap hs hlo hu hv hid hgap hcm
  omega

/-- The data obtained from a hypothetical finite fibre, before the descent. -/
theorem reduce_finite_fibre {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (w : ℂ) (hw : {z | f z = w}.Finite) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧
      UnboundedSupport (taylorCoeff g) ∧ ∀ η : ℝ, 0 < η →
        ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ r X : ℝ,
          Counting (taylorCoeff (fun z => P.eval z * Complex.exp (g z))) r X η Y₀ := by
  have hF := (expand_sparse hn.1 hf).shift w
  have hfin : {z | f z - w = 0}.Finite := by simpa only [sub_eq_zero] using hw
  obtain ⟨P, hP, g, hg, hg0, he⟩ := finite_zero_factor hF.entire hfin
  rw [funext he] at hF
  refine ⟨P, hP, g, hg, hg0, exponent_unbounded hP hg hn ha w hF, ?_⟩
  intro η hη
  rw [← hF.eq_taylor]
  exact initial_counting hn a w hη


/- ## Complete periods and the counting condition -/

def active (c : ℕ → ℂ) (r X : ℝ) : Finset ℕ := significant c r X (X + 1)

theorem mem_active {c : ℕ → ℂ} {r X : ℝ} {j : ℕ} :
    j ∈ active c r X ↔ (j : ℝ) ≤ X ∧ Real.exp (-X) ≤ ‖c j‖ * r ^ j := by
  rw [active, mem_significant]
  exact ⟨And.right, fun h => ⟨by linarith [h.1], h⟩⟩

theorem significant_subset_active (c : ℕ → ℂ) (r X y : ℝ) :
    significant c r X y ⊆ active c r X :=
  fun _ hj => mem_active.mpr (mem_significant.mp hj).2

theorem active_mono {c : ℕ → ℂ} {r R X B : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hXB : X ≤ B) :
    active c r X ⊆ active c R B := by
  intro j hj
  obtain ⟨hjX, hsize⟩ := mem_active.mp hj
  refine mem_active.mpr ⟨hjX.trans hXB, ?_⟩
  exact (Real.exp_le_exp.mpr (neg_le_neg hXB)).trans (hsize.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrR _) (norm_nonneg _)))

def residues (s : Finset ℕ) (d : ℕ) := s.image (fun j => j % d)

theorem card_periods {s A : Finset ℕ} {d m : ℕ} (hd : 0 < d)
    (hs : ∀ j ∈ s, j < m * d) (ha : ∀ j ∈ s, j % d ∈ A) :
    s.card ≤ m * A.card := by
  have hc : s.card ≤ ((Finset.range m) ×ˢ A).card := by
    refine Finset.card_le_card_of_injOn (fun j => (j / d, j % d)) ?_ ?_
    · intro j hj
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul hd).mpr (hs j hj)), ha j hj⟩
    · intro i _ j _ he
      have hdv : i / d = j / d := congrArg Prod.fst he
      have hmd : i % d = j % d := congrArg Prod.snd he
      calc
        i = i % d + d * (i / d) := (Nat.mod_add_div i d).symm
        _ = j % d + d * (j / d) := by rw [hdv, hmd]
        _ = j := Nat.mod_add_div j d
  simpa only [Finset.card_product, Finset.card_range] using hc

theorem period_endpoint {d : ℕ} (hd : 0 < d) {Y : ℝ} (hY : (d : ℝ) ≤ Y) :
    ∃ m : ℕ, (m : ℝ) * d ∈ Set.Icc (Y / 2) Y := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 ≤ Y / d := (one_le_div hd').mpr hY
  let m := ⌊Y / d⌋₊
  have hm : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from Nat.floor_pos.mpr h1)
  have hle : (m : ℝ) ≤ Y / d := Nat.floor_le (by linarith)
  have hlt : Y / d < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨m, ?_, (le_div_iff₀ hd').mp hle⟩
  have h2 : Y / d ≤ 2 * m := by linarith
  linarith [(div_le_iff₀ hd').mp h2]

theorem counting_transfer {c c' : ℕ → ℂ} {r R B B' η η' Y₀ : ℝ}
    {d : ℕ} {A : Finset ℕ} (hd : 0 < d) (hr : 0 ≤ r) (hrR : r ≤ R) (hB : B' ≤ B)
    (hY₀ : 0 < Y₀) (hη : η ≤ η') (hc : Counting c R B η Y₀)
    (hsmall : ∀ j, j < d → c' j = c j)
    (hres : ∀ j ∈ active c' r B', j % d ∈ A)
    (hcard : (A.card : ℝ) ≤ (d : ℝ) * η') :
    Counting c' r B' η' Y₀ := by
  intro Y hY hYB
  by_cases hYd : Y < (d : ℝ)
  · obtain ⟨y, hy, hcount⟩ := hc Y hY (hYB.trans hB)
    have hsub : significant c' r B' y ⊆ significant c R B y := by
      intro j hj
      obtain ⟨hjy, hjB, hsize⟩ := mem_significant.mp hj
      have hjd : j < d := by exact_mod_cast ((hjy.trans_le hy.2).trans hYd)
      rw [hsmall j hjd] at hsize
      exact mem_significant.mpr ⟨hjy, mem_active.mp
        (active_mono hr hrR hB (mem_active.mpr ⟨hjB, hsize⟩))⟩
    have hle : ((significant c' r B' y).card : ℝ) ≤ (significant c R B y).card := by
      exact_mod_cast Finset.card_le_card hsub
    refine ⟨y, hy, hle.trans (hcount.trans (mul_le_mul_of_nonneg_right hη ?_))⟩
    linarith [hy.1]
  · obtain ⟨m, hm⟩ := period_endpoint hd (le_of_not_gt hYd)
    let y : ℝ := (m : ℝ) * d
    let s := significant c' r B' y
    have hs (j) (hj : j ∈ s) : j < m * d := by
      have h : (j : ℝ) < (m : ℝ) * d := (mem_significant.mp hj).1
      exact_mod_cast h
    have hc' := card_periods hd hs (fun j hj =>
      hres j (significant_subset_active c' r B' y hj))
    refine ⟨y, hm, ?_⟩
    calc
      (s.card : ℝ) ≤ (m : ℝ) * A.card := by exact_mod_cast hc'
      _ ≤ (m : ℝ) * (d * η') := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = η' * y := by dsimp only [y]; ring


/- ## The exponential factor removed in a descent step -/

theorem exp_recurrence {v b : ℕ → ℂ} {g : ℂ → ℂ}
    (hv : Expands v g) (hb : Expands b (fun z => Complex.exp (g z))) (m : ℕ) :
    (m : ℂ) * b m = ∑ j ∈ Finset.range m,
      (((j + 1 : ℕ) : ℂ) * v (j + 1)) * b (m - 1 - j) := by
  have he : euler (fun z => Complex.exp (g z)) =
      fun z => euler g z * Complex.exp (g z) := by
    funext z
    rw [euler, (hv.entire z).hasDerivAt.cexp.deriv, euler]
    ring
  have hd := hb.euler
  rw [he] at hd
  have hm : weighted b m = convolution (weighted v) b m :=
    congrFun (hd.unique (hv.euler.mul hb)) m
  rw [weighted, convolution, Finset.sum_range_succ'] at hm
  simp only [weighted, Nat.cast_zero, zero_mul, add_zero] at hm
  rw [hm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [show m - (j + 1) = m - 1 - j by omega]

theorem exp_periodic {v b : ℕ → ℂ} {g : ℂ → ℂ} {d : ℕ}
    (hv : Expands v g) (hb : Expands b (fun z => Complex.exp (g z)))
    (hs : ∀ m, ¬ d ∣ m → v m = 0) : ∀ m, ¬ d ∣ m → b m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hnd
    have hm : m ≠ 0 := fun he => hnd (he ▸ dvd_zero d)
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    apply (mul_eq_zero.mp (show (m : ℂ) * b m = 0 from ?_)).resolve_left hm'
    rw [exp_recurrence hv hb]
    apply Finset.sum_eq_zero
    intro j hj
    have hjm := Finset.mem_range.mp hj
    by_cases hjd : d ∣ j + 1
    · have hn : ¬ d ∣ m - 1 - j := by
        intro hd
        have he : (j + 1) + (m - 1 - j) = m := by omega
        exact hnd (he ▸ dvd_add hjd hd)
      rw [ih _ (by omega) hn, mul_zero]
    · rw [hs _ hjd, mul_zero, zero_mul]

theorem exp_coeff_bound {v b : ℕ → ℂ} {g : ℂ → ℂ} (hv : Expands v g)
    (hb : Expands b (fun z => Complex.exp (g z))) (hg0 : g 0 = 0)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hvA : ∀ j, ‖v j‖ * r ^ j ≤ A) :
    ∀ m, ‖b m‖ * r ^ m ≤ (A + 1) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, hb.at_zero, hg0]
    have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    apply le_of_mul_le_mul_left _ hm'
    calc
      (m : ℝ) * (‖b m‖ * r ^ m) = ‖(m : ℂ) * b m‖ * r ^ m := by
        rw [norm_mul, Complex.norm_natCast, mul_assoc]
      _ ≤ (∑ j ∈ Finset.range m, ‖(((j + 1 : ℕ) : ℂ) * v (j + 1)) *
          b (m - 1 - j)‖) * r ^ m := by
        rw [exp_recurrence hv hb]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)
      _ ≤ ∑ j ∈ Finset.range m, (m : ℝ) * A * (A + 1) ^ (m - 1 - j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro j hj
        have hjm := Finset.mem_range.mp hj
        have he : r ^ m = r ^ (j + 1) * r ^ (m - 1 - j) := by
          rw [← pow_add, show (j + 1) + (m - 1 - j) = m by omega]
        rw [norm_mul, norm_mul, Complex.norm_natCast, he]
        calc
          _ = (((j + 1 : ℕ) : ℝ) * (‖v (j + 1)‖ * r ^ (j + 1))) *
              (‖b (m - 1 - j)‖ * r ^ (m - 1 - j)) := by ring
          _ ≤ _ := mul_le_mul
            (mul_le_mul (by exact_mod_cast hjm : ((j + 1 : ℕ) : ℝ) ≤ m)
              (hvA _) (by positivity) (by positivity))
            (ih _ (by omega)) (by positivity) (by positivity)
      _ = (m : ℝ) * ((A + 1) ^ m - 1) := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun i => (A + 1) ^ i) m,
          mul_assoc, ← mul_geom_sum]
        simp only [add_sub_cancel_right]
      _ ≤ (m : ℝ) * (A + 1) ^ m :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hm'.le


theorem convolution_below_period {c b : ℕ → ℂ} {d : ℕ}
    (hb : ∀ j, ¬ d ∣ j → b j = 0) (hb0 : b 0 = 1) {m : ℕ} (hm : m < d) :
    convolution c b m = c m := by
  rw [convolution, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self, hb0, mul_one]
  · intro j hj hjm
    have hj' := Finset.mem_range.mp hj
    have hn : ¬ d ∣ m - j := fun hd => by
      have he := Nat.eq_zero_of_dvd_of_lt hd (show m - j < d by omega)
      omega
    rw [hb _ hn, mul_zero]

theorem convolution_mass_le (c b : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ‖convolution c b m‖ * r ^ m ≤
      ∑ j ∈ Finset.range (m + 1), (‖c j‖ * r ^ j) * (‖b (m - j)‖ * r ^ (m - j)) := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr m)).trans ?_
  rw [Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl ?_)
  intro j hj
  have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : r ^ m = r ^ j * r ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
  rw [norm_mul, he]
  ring

theorem convolution_residues {c b : ℕ → ℂ} {d : ℕ} {r X U E : ℝ}
    (hr : 0 ≤ r) (hUX : U ≤ X) (hE : 0 ≤ E)
    (hcost : (U + 1) * (Real.exp (-X) * E) < Real.exp (-U))
    (hper : ∀ j, ¬ d ∣ j → b j = 0)
    (hbound : ∀ j : ℕ, (j : ℝ) ≤ U → ‖b j‖ * r ^ j ≤ E)
    (m : ℕ) (hm : m ∈ active (convolution c b) r U) :
    m % d ∈ residues (active c r X) d := by
  by_contra hres
  obtain ⟨hmU, hsize⟩ := mem_active.mp hm
  have hsum := convolution_mass_le c b hr m
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      (‖c j‖ * r ^ j) * (‖b (m - j)‖ * r ^ (m - j)) ≤ Real.exp (-X) * E := by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hdj : d ∣ m - j
    · have hmod : j % d = m % d := by
        calc
          _ = (j + (m - j)) % d := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdj, add_zero,
                                              Nat.mod_mod]
          _ = _ := by rw [Nat.add_sub_of_le hjm]
      have hjX : (j : ℝ) ≤ X := (Nat.cast_le.mpr hjm).trans (hmU.trans hUX)
      have hsmall : ‖c j‖ * r ^ j < Real.exp (-X) := by
        by_contra! hbig
        exact hres (Finset.mem_image.mpr ⟨j, mem_active.mpr ⟨hjX, hbig⟩, hmod⟩)
      exact mul_le_mul hsmall.le
        (hbound _ ((Nat.cast_le.mpr (Nat.sub_le m j)).trans hmU))
        (by positivity) (Real.exp_pos _).le
    · rw [hper _ hdj, norm_zero, zero_mul, mul_zero]
      positivity
  apply hcost.not_ge
  refine hsize.trans (hsum.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Dropping from the exponent all coefficients of degree divisible by d. -/
def stripped (g : ℂ → ℂ) (d : ℕ) (z : ℂ) : ℂ :=
  ∑' j, (if d ∣ j then 0 else taylorCoeff g j) * z ^ j

theorem stripped_expands {g : ℂ → ℂ} (hg : Differentiable ℂ g) (d : ℕ) :
    Expands (fun j => if d ∣ j then 0 else taylorCoeff g j) (stripped g d) := by
  apply (taylor_expands hg).restrict
  intro j
  by_cases h : d ∣ j <;> simp [h]

theorem stripped_at_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (d : ℕ) :
    stripped g d 0 = 0 := by
  rw [← (stripped_expands hg d).at_zero]
  simp

theorem stripped_retains {g : ℂ → ℂ} (hg : Differentiable ℂ g) {k d : ℕ}
    (hk : 0 < k) (hkd : k < d) : taylorCoeff (stripped g d) k = taylorCoeff g k := by
  have hn : ¬ d ∣ k := fun h => hkd.not_ge (Nat.le_of_dvd hk h)
  rw [← (stripped_expands hg d).eq_taylor]
  exact ite_eq_right hn

def productExp (P : Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := P.eval z * Complex.exp (g z)

theorem product_entire (P : Polynomial ℂ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (productExp P g) :=
  (poly_expands P).entire.mul hg.cexp

theorem strip_convolution (P : Polynomial ℂ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) (d : ℕ) :
    taylorCoeff (productExp P (stripped g d)) =
      convolution (taylorCoeff (productExp P g))
        (taylorCoeff (fun z => Complex.exp (stripped g d z - g z))) := by
  have hd := (stripped_expands hg d).entire
  have h := (taylor_expands (product_entire P hg)).mul (taylor_expands (hd.sub hg).cexp)
  have he : (fun z => productExp P g z * Complex.exp ((stripped g d - g) z)) =
      productExp P (stripped g d) := by
    funext z
    rw [Pi.sub_apply, productExp, productExp, mul_assoc, ← Complex.exp_add, add_sub_cancel]
  rw [he] at h
  exact h.eq_taylor.symm


theorem coeff_cauchy {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r C : ℝ} (hr : 0 < r) (hC : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ C) (j : ℕ) :
    ‖taylorCoeff f j‖ * r ^ j ≤ C := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) j hr
    hf.diffContOnCl (fun z hz => hC z (mem_sphere_zero_iff_norm.mp hz))
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
  rw [inv_mul_le_iff₀ hj]
  exact (le_div_iff₀ (pow_pos hr j)).mp h

theorem factor_cost {U X L : ℝ} (h : (3 * L + 2) * U < X) :
    (U + 1) * (Real.exp (-X) * Real.exp (U * (3 * L))) < Real.exp (-U) := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.add_one_le_exp U)
    (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
  linarith

theorem exp_base {L : ℝ} (hL : 1 ≤ L) : Real.exp (2 * L) + 1 ≤ Real.exp (3 * L) := by
  have h₁ : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
  have h₂ : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  conv_rhs => rw [show 3 * L = 2 * L + L by ring, Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (2 * L)).le]

theorem strip_counting {P : Polynomial ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) {d : ℕ} (hd : 0 < d)
    {r R B X U L η η' Y₀ : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hUX : U ≤ X) (hXB : X ≤ B) (hL : 1 ≤ L) (hcost : (3 * L + 2) * U < X)
    (hY₀ : 0 < Y₀) (hη : η ≤ η')
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ Real.exp (2 * L))
    (hc : Counting (taylorCoeff (productExp P g)) R B η Y₀)
    (hcard : ((residues (active (taylorCoeff (productExp P g)) r X) d).card : ℝ) ≤ d * η') :
    Counting (taylorCoeff (productExp P (stripped g d))) r U η' Y₀ := by
  let v : ℕ → ℂ := fun j => (if d ∣ j then 0 else taylorCoeff g j) - taylorCoeff g j
  let G := fun z => stripped g d z - g z
  let b := taylorCoeff (fun z => Complex.exp (G z))
  have hv : Expands v G := (stripped_expands hg d).sub (taylor_expands hg)
  have hb : Expands b (fun z => Complex.exp (G z)) := taylor_expands hv.entire.cexp
  have hG : G 0 = 0 := by simp [G, stripped_at_zero hg, hg0]
  have hb0 : b 0 = 1 := by rw [hb.at_zero, hG, Complex.exp_zero]
  have hper : ∀ j, ¬ d ∣ j → b j = 0 :=
    exp_periodic hv hb (fun j hj => by simp [v, hj])
  have hvA (j : ℕ) : ‖v j‖ * r ^ j ≤ Real.exp (2 * L) := by
    by_cases hj : d ∣ j
    · simpa [v, hj] using coeff_cauchy hg hr hbound j
    · simp [v, hj, (Real.exp_pos _).le]
  have hmass := exp_coeff_bound hv hb hG (Real.exp_pos _).le hr.le hvA
  have hbb (j : ℕ) (hj : (j : ℝ) ≤ U) : ‖b j‖ * r ^ j ≤ Real.exp (U * (3 * L)) := by
    refine (hmass j).trans ((pow_le_pow_left₀ (by positivity) (exp_base hL) _).trans ?_)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hj (by linarith)
  rw [strip_convolution P hg d]
  refine counting_transfer hd hr.le hrR (hUX.trans hXB) hY₀ hη hc ?_ ?_ hcard
  · exact fun j hj => convolution_below_period hper hb0 hj
  · exact convolution_residues hr.le hUX (Real.exp_pos _).le (factor_cost hcost) hper hbb


/- ## Maximum modulus and inequalities uniform in the retained terms -/

def maxMod (g : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖g z‖) '' Metric.closedBall 0 r)

def growth (g : ℂ → ℂ) (t : ℝ) := Real.log (maxMod g (Real.exp t))

theorem norm_le_maxMod {g : ℂ → ℂ} (hg : Continuous g) {r : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ r) : ‖g z‖ ≤ maxMod g r :=
  le_csSup ((isCompact_closedBall (0 : ℂ) r).bddAbove_image hg.norm.continuousOn)
    ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩

theorem maxMod_le {g : ℂ → ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖ ≤ r → ‖g z‖ ≤ M) : maxMod g r ≤ M := by
  apply csSup_le ((Metric.nonempty_closedBall.mpr hr).image _)
  rintro _ ⟨z, hz, rfl⟩
  exact h z (mem_closedBall_zero_iff.mp hz)

theorem maxMod_attained {g : ℂ → ℂ} (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ ‖g z‖ = maxMod g r := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr) hg.norm.continuousOn
  have hzr := mem_closedBall_zero_iff.mp hz
  exact ⟨z, hzr, le_antisymm (norm_le_maxMod hg hzr) (maxMod_le hr fun w hw =>
    hmax (mem_closedBall_zero_iff.mpr hw))⟩

theorem maxMod_mono {g : ℂ → ℂ} (hg : Continuous g) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    maxMod g r ≤ maxMod g R :=
  maxMod_le hr (fun _ hz => norm_le_maxMod hg (hz.trans hrR))

theorem coeff_le_maxMod {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ‖taylorCoeff g k‖ * r ^ k ≤ maxMod g r :=
  coeff_cauchy hg hr (fun _ hz => norm_le_maxMod hg.continuous hz.le) k

theorem maxMod_pos {g : ℂ → ℂ} (hg : Differentiable ℂ g) {k : ℕ} (hk : taylorCoeff g k ≠ 0)
    {r : ℝ} (hr : 0 < r) : 0 < maxMod g r :=
  lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hk) (pow_pos hr _)) (coeff_le_maxMod hg hr k)

theorem growth_lower {g : ℂ → ℂ} (hg : Differentiable ℂ g) {k : ℕ} (hk : taylorCoeff g k ≠ 0)
    (t : ℝ) : Real.log ‖taylorCoeff g k‖ + k * t ≤ growth g t := by
  have hp := Real.exp_pos t
  have hn := norm_pos_iff.mpr hk
  have h := Real.log_le_log (mul_pos hn (pow_pos hp k)) (coeff_le_maxMod hg hp k)
  rw [Real.log_mul hn.ne' (pow_pos hp _).ne', Real.log_pow, Real.log_exp] at h
  exact h

theorem growth_mono {g : ℂ → ℂ} (hg : Differentiable ℂ g) {k : ℕ}
    (hk : taylorCoeff g k ≠ 0) : Monotone (growth g) := by
  intro t u htu
  exact Real.log_le_log (maxMod_pos hg hk (Real.exp_pos _))
    (maxMod_mono hg.continuous (Real.exp_pos _).le (Real.exp_le_exp.mpr htu))

def Subseries (g G : ℂ → ℂ) : Prop :=
  ∀ j, taylorCoeff g j = 0 ∨ taylorCoeff g j = taylorCoeff G j

theorem Subseries.strip {g G : ℂ → ℂ} (h : Subseries g G) (hg : Differentiable ℂ g)
    (d : ℕ) : Subseries (stripped g d) G := by
  intro j
  rw [← (stripped_expands hg d).eq_taylor]
  by_cases hj : d ∣ j
  · simp [hj]
  · simpa only [ite_eq_right hj] using h j

theorem subseries_bound {g G : ℂ → ℂ} (hg : Differentiable ℂ g) (hG : Differentiable ℂ G)
    (hs : Subseries g G) {r : ℝ} (hr : 0 ≤ r) :
    maxMod g r ≤ ∑' j, ‖taylorCoeff G j‖ * r ^ j := by
  apply maxMod_le hr
  intro z hz
  refine (taylor_expands hg z).norm_le_of_bounded
    ((taylor_expands hG).abs_sum hr).hasSum ?_
  intro j
  rw [norm_mul, norm_pow]
  rcases hs j with h | h
  · rw [h, norm_zero, zero_mul]
    positivity
  · rw [h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

theorem uniform_growth_lower {G : ℂ → ℂ} {k : ℕ} (hk : 0 < k)
    (hkG : taylorCoeff G k ≠ 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (g : ℂ → ℂ), Differentiable ℂ g →
      taylorCoeff g k = taylorCoeff G k →
      ∀ t : ℝ, T - 2 ≤ t → (k : ℝ) * T / 2 ≤ growth g t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (4 - 2 * Real.log ‖taylorCoeff G k‖ / k)] with T hT
  intro g hg he t ht
  have h := growth_lower hg (he ▸ hkG : taylorCoeff g k ≠ 0) t
  rw [he] at h
  have hT' := (div_le_iff₀ hk').mp (show -(2 * Real.log ‖taylorCoeff G k‖) / k ≤ T - 4 by
    rw [neg_div]
    linarith)
  nlinarith [mul_le_mul_of_nonneg_left ht hk'.le]


/- ## Accounting for repeated descents

The allowance depends on the current logarithmic maximum.  Its increase
when this maximum drops by a factor of five pays for both losses.
Using the floor of the maximum as a natural measure avoids passing to an
infinite sequence of choices.
-/

def allowance (k : ℕ) (T H : ℝ) : ℝ :=
  ((k : ℝ) * T / (10 * H)) ^ (1 / 100 : ℝ)

theorem allowance_nonneg {k : ℕ} {T H : ℝ} (hT : 0 ≤ T) (hH : 0 < H) :
    0 ≤ allowance k T H :=
  Real.rpow_nonneg (by positivity) _

theorem allowance_anti {k : ℕ} {T H L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hLH : L ≤ H) :
    allowance k T H ≤ allowance k T L := by
  have hH := hL.trans_le hLH
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hLH (by norm_num))) (by norm_num)

theorem allowance_le_one {k : ℕ} {T H : ℝ} (hT : 0 ≤ T) (hH : 0 < H)
    (h : (k : ℝ) * T ≤ 10 * H) : allowance k T H ≤ 1 := by
  unfold allowance
  refine le_trans ?_ (Real.one_rpow (1 / 100 : ℝ)).le
  exact Real.rpow_le_rpow (by positivity) ((div_le_one (by positivity)).mpr h) (by norm_num)

def loss (k : ℕ) (T L : ℝ) : ℝ := (allowance k T (L / 5) - allowance k T L) / 2

theorem loss_nonneg {k : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) :
    0 ≤ loss k T L :=
  div_nonneg (sub_nonneg.mpr (allowance_anti hT (by positivity) (by linarith))) (by norm_num)

theorem spend_allowance {u v w η ζ K : ℝ}
    (h₁ : u ≤ v) (h₂ : v ≤ w) (hw : w ≤ 1) (hK : 0 ≤ K)
    (hη : K * η ≤ 1 + u) (hζ : ζ ≤ η * (1 + (w - v) / 2)) :
    K * ζ ≤ 1 + w := by
  calc
    K * ζ ≤ K * (η * (1 + (w - v) / 2)) := mul_le_mul_of_nonneg_left hζ hK
    _ = K * η * (1 + (w - v) / 2) := by ring
    _ ≤ (1 + u) * (1 + (w - v) / 2) :=
      mul_le_mul_of_nonneg_right hη (by linarith)
    _ ≤ 1 + w := by nlinarith [mul_nonneg (show 0 ≤ 1 - u by linarith) (sub_nonneg.mpr h₂)]

structure Stage (P : Polynomial ℂ) (G : ℂ → ℂ) (k : ℕ) (T Y₀ : ℝ)
    (g : ℂ → ℂ) (a B η : ℝ) : Prop where
  entire : Differentiable ℂ g
  origin : g 0 = 0
  subseries : Subseries g G
  retains : taylorCoeff g k = taylorCoeff G k
  upper : a ≤ T
  lower : T - 1 ≤ a
  distance : T - a ≤ allowance k T (growth g a)
  pos : 0 < η
  density : (10 * (k : ℝ)) * η ≤ 1 + allowance k T (growth g a)
  cutoff : maxMod g (Real.exp a) * growth g a ^ 20 ≤ B
  count : Counting (taylorCoeff (productExp P g)) (Real.exp a) B η Y₀

/-- The precise single-step assertion needed for the iteration. -/
def DescentStep (P : Polynomial ℂ) (G : ℂ → ℂ) (k : ℕ) (T Y₀ : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ) (a B η : ℝ), Stage P G k T Y₀ g a B η → η < 1 / 4 →
    ∃ (b L : ℝ) (d : ℕ) (U ζ : ℝ),
      (k : ℝ) * T / 2 ≤ L ∧ L ≤ growth g a ∧
      b ≤ a ∧ a - b ≤ loss k T L ∧
      0 < ζ ∧ ζ ≤ η * (1 + loss k T L) ∧ 1 ≤ (d : ℝ) * ζ ∧
      maxMod (stripped g d) (Real.exp b) ≤ Real.exp (L / 5) ∧
      maxMod (stripped g d) (Real.exp b) * L ^ 20 ≤ U ∧
      Counting (taylorCoeff (productExp P (stripped g d))) (Real.exp b) U ζ Y₀

def RetainedLower (G : ℂ → ℂ) (k : ℕ) (T : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ), Differentiable ℂ g → taylorCoeff g k = taylorCoeff G k →
    ∀ t : ℝ, T - 2 ≤ t → (k : ℝ) * T / 2 ≤ growth g t

theorem scaled_lower {k : ℕ} {T : ℝ} (hk : 0 < k) (hT : 10 ≤ T) :
    5 ≤ (k : ℝ) * T / 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem density_small {k : ℕ} (hk : 0 < k) {η : ℝ}
    (hη : 0 < η) (h : (10 * (k : ℝ)) * η ≤ 2) : η < 1 / 4 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hk' hη.le]

theorem period_large {k d : ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    (h : (10 * (k : ℝ)) * ζ ≤ 2) (hd : 1 ≤ (d : ℝ) * ζ) : k < d := by
  by_contra! he
  have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he : (d : ℝ) ≤ k) hζ.le
  linarith

theorem floor_drop {H J L : ℝ} (hJ : 0 ≤ J) (hL : 5 ≤ L) (hLH : L ≤ H) (hJL : J ≤ L / 5) :
    ⌊J⌋₊ < ⌊H⌋₊ := by
  rw [Nat.floor_lt hJ]
  linarith [Nat.lt_floor_add_one H]


theorem next_stage {P : Polynomial ℂ} {G : ℂ → ℂ} {k : ℕ} {T Y₀ : ℝ}
    (hk : 0 < k) (hkG : taylorCoeff G k ≠ 0) (hT : 10 ≤ T)
    (hlower : RetainedLower G k T) (hstep : DescentStep P G k T Y₀)
    {g : ℂ → ℂ} {a B η : ℝ} (h : Stage P G k T Y₀ g a B η) :
    ∃ (g' : ℂ → ℂ) (b U ζ : ℝ), Stage P G k T Y₀ g' b U ζ ∧
      ⌊growth g' b⌋₊ < ⌊growth g a⌋₊ := by
  have hT0 : 0 ≤ T := by linarith
  have h5 := scaled_lower hk hT
  have hG := hlower g h.entire h.retains a (by linarith [h.lower])
  have hu : allowance k T (growth g a) ≤ 1 := allowance_le_one hT0 (by linarith) (by linarith)
  have hη := density_small hk h.pos (h.density.trans (by linarith))
  obtain ⟨b, L, d, U, ζ, hkL, hLH, hba, hab, hζ, hζη, hd, hmax, hU, hc⟩ :=
    hstep g a B η h hη
  have hL : 0 < L := by linarith
  have huv := allowance_anti (k := k) hT0 hL hLH
  have hvw : allowance k T L ≤ allowance k T (L / 5) :=
    allowance_anti hT0 (by positivity) (by linarith)
  have hw : allowance k T (L / 5) ≤ 1 := allowance_le_one hT0 (by positivity) (by linarith)
  have hpay := spend_allowance huv hvw hw (by positivity : 0 ≤ 10 * (k : ℝ)) h.density hζη
  have hkd := period_large hζ (hpay.trans (by linarith)) hd
  have hret := (stripped_retains h.entire hk hkd).trans h.retains
  have hg' := (stripped_expands h.entire d).entire
  have hdist : T - b ≤ allowance k T (L / 5) := by
    unfold loss at hab
    linarith [h.distance]
  have hb : T - 1 ≤ b := by linarith
  have hJ := hlower _ hg' hret b (by linarith)
  have hJpos : 0 < growth (stripped g d) b := by linarith
  have hM := maxMod_pos hg' (show taylorCoeff (stripped g d) k ≠ 0 by rw [hret]; exact hkG)
    (Real.exp_pos b)
  have hJL : growth (stripped g d) b ≤ L / 5 := (Real.log_le_iff_le_exp hM).mpr hmax
  have hallow := allowance_anti (k := k) hT0 hJpos hJL
  refine ⟨stripped g d, b, U, ζ, ?_, floor_drop hJpos.le (by linarith) hLH hJL⟩
  refine ⟨hg', stripped_at_zero h.entire d, h.subseries.strip h.entire d, hret,
    hba.trans h.upper, hb, hdist.trans hallow, hζ, hpay.trans (by linarith), ?_, hc⟩
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hJpos.le (by linarith : growth (stripped g d) b ≤ L) 20) hM.le).trans hU

theorem descent_impossible {P : Polynomial ℂ} {G : ℂ → ℂ} {k : ℕ} {T Y₀ : ℝ}
    (hk : 0 < k) (hkG : taylorCoeff G k ≠ 0) (hT : 10 ≤ T)
    (hlower : RetainedLower G k T) (hstep : DescentStep P G k T Y₀)
    {g : ℂ → ℂ} {a B η : ℝ} (h : Stage P G k T Y₀ g a B η) : False := by
  classical
  let feasible := fun n : ℕ => ∃ (f : ℂ → ℂ) (t X δ : ℝ),
    Stage P G k T Y₀ f t X δ ∧ ⌊growth f t⌋₊ = n
  have hex : ∃ n, feasible n := ⟨_, g, a, B, η, h, rfl⟩
  obtain ⟨f, t, X, δ, hs, he⟩ := Nat.find_spec hex
  obtain ⟨f', t', X', δ', hs', hlt⟩ := next_stage hk hkG hT hlower hstep hs
  exact Nat.find_min hex (hlt.trans_eq he) ⟨f', t', X', δ', hs', rfl⟩


/-- The input needed from the circle, interpolation, and rank estimates. -/
def DescentPrinciple : Prop :=
  ∀ P : Polynomial ℂ, P ≠ 0 → ∀ G : ℂ → ℂ, Differentiable ℂ G → G 0 = 0 →
    UnboundedSupport (taylorCoeff G) → ∀ᶠ k : ℕ in atTop, taylorCoeff G k ≠ 0 →
      ∀ Y₀ : ℝ, 0 < Y₀ → ∀ᶠ T : ℝ in atTop, DescentStep P G k T Y₀

theorem infinite_fibres_of_descent (hstep : DescentPrinciple)
    {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n) {a : ℕ → ℂ}
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) :
    {z | f z = w}.Infinite := by
  intro hw
  obtain ⟨P, hP, G, hG, hG0, hsup, hc⟩ := reduce_finite_fibre hn ha hf w hw
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hstep P hP G hG hG0 hsup)
  obtain ⟨k, hKk, hkG⟩ := hsup K
  have hk : 0 < k := (Nat.zero_le K).trans_lt hKk
  let η := 1 / (10 * (k : ℝ))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨Y₀, hY₀, hcount⟩ := hc η hη
  have hs := hK k hKk.le hkG Y₀ hY₀
  obtain ⟨T, hT, hlower, hdes⟩ := ((eventually_ge_atTop (10 : ℝ)).and
    ((uniform_growth_lower hk hkG).and hs)).exists
  have hT0 : 0 ≤ T := by linarith
  have hgt := hlower G hG rfl T (by linarith)
  have hH : 0 < growth G T := by linarith [scaled_lower hk hT]
  have hall := allowance_nonneg (k := k) hT0 hH
  let B := maxMod G (Real.exp T) * growth G T ^ 20
  have hstage : Stage P G k T Y₀ G T B η := by
    refine ⟨hG, hG0, fun i => Or.inr rfl, rfl, le_rfl, by linarith, by linarith,
      hη, ?_, le_rfl, hcount _ _⟩
    have he : (10 * (k : ℝ)) * η = 1 := by
      unfold η
      exact mul_one_div_cancel (by positivity)
    linarith
  exact descent_impossible hk hkG hT hlower hdes hstage


/- ## Rank of a Fourier matrix restricted to part of a coset

Every consecutive block of as many rotations as there are distinct
residues gives independent columns. Counting the columns in all
translates of that block proves the rank inequality.
-/

def fourier (I : Finset ℂ) (S : Finset ℕ) : Matrix S I ℂ :=
  Matrix.of fun n z => (z : ℂ) ^ (n : ℕ)

def rotRank (I : Finset ℂ) (S : Finset ℕ) : ℕ := (fourier I S).rank

theorem rotRank_mono {I J : Finset ℂ} {S T : Finset ℕ} (hI : I ⊆ J) (hS : S ⊆ T) :
    rotRank I S ≤ rotRank J T :=
  (fourier J T).rank_submatrix_le (fun i : S => ⟨i.val, hS i.property⟩)
    (fun j : I => ⟨j.val, hI j.property⟩)

theorem residue_representatives (S : Finset ℕ) (d : ℕ) :
    ∃ n : Fin (residues S d).card → S, Function.Injective (fun i => (n i).val % d) := by
  let e := (residues S d).equivFin.symm
  have h (i : Fin (residues S d).card) : ∃ n : S, n.val % d = (e i).val := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (e i).property
    exact ⟨⟨j, hj⟩, he⟩
  choose n hn using h
  refine ⟨n, fun i j hij => e.injective (Subtype.ext ?_)⟩
  exact (hn i).symm.trans (hij.trans (hn j))

theorem independent_block {d : ℕ} (hd : 0 < d) {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    {c : ℂ} (hc : c ≠ 0) (S : Finset ℕ) :
    LinearIndependent ℂ
      (fun i : Fin (residues S d).card => fun n : S => (c * ω ^ (i : ℕ)) ^ (n : ℕ)) := by
  let r := (residues S d).card
  obtain ⟨n, hn⟩ := residue_representatives S d
  let v : Fin r → ℂ := fun j => ω ^ (n j).val
  have hv : Function.Injective v := by
    intro i j hij
    apply hn
    apply hω.pow_inj (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
    rw [hω.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf]
    exact hij
  let F : (S → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun u j => u (n j) / c ^ (n j).val
      map_add' := by intro x y; funext j; simp [add_div]
      map_smul' := by intro x y; funext j; simp [mul_div_assoc] }
  apply LinearIndependent.of_comp F
  have he : (F ∘ (fun i : Fin (residues S d).card =>
      fun j : S => (c * ω ^ (i : ℕ)) ^ (j : ℕ))) = (Matrix.vandermonde v).col := by
    funext i j
    change (c * ω ^ (i : ℕ)) ^ (n j).val / c ^ (n j).val = _
    rw [Matrix.col_apply, Matrix.vandermonde_apply, mul_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hc)]
    dsimp only [v]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv)

theorem rank_of_block_subset {d : ℕ} (hd : 0 < d) {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    {c : ℂ} (hc : c ≠ 0) (I : Finset ℂ) (S : Finset ℕ)
    (A : Finset (Fin (residues S d).card)) (hA : ∀ i ∈ A, c * ω ^ i.val ∈ I) :
    A.card ≤ rotRank I S := by
  let e : A → I := fun i => ⟨c * ω ^ i.val.val, hA i.val i.property⟩
  have hli : LinearIndependent ℂ ((fourier I S).submatrix id e).col :=
    (independent_block hd hω hc S).comp (fun i : A => i.val) Subtype.val_injective
  have he := (fourier I S).rank_submatrix_le id e
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_coe] at he
  exact he

theorem count_rotations {d : ℕ} (hd : 0 < d) {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    (I : Finset ℂ) {c : ℂ} (hc : c ≠ 0) (hI : ∀ z ∈ I, z ^ d = c ^ d) :
    (∑ j ∈ Finset.range d, if c * ω ^ j ∈ I then 1 else 0) = I.card := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun j _ => c * ω ^ j) (fun j hj => (Finset.mem_filter.mp hj).2)
    ?_ ?_
  · intro i hi j hj hij
    exact hω.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (mul_left_cancel₀ hc hij)
  · intro z hz
    have hpow : (z / c) ^ d = 1 := by rw [div_pow, hI z hz, div_self (pow_ne_zero _ hc)]
    obtain ⟨j, hj, he⟩ := hω.eq_pow_of_pow_eq_one hpow
    have he' : c * ω ^ j = z := by rw [he, mul_div_cancel₀ _ hc]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, he' ▸ hz⟩, he'⟩


theorem fourier_rank_bound {d : ℕ} (hd : 0 < d) (I : Finset ℂ) (S : Finset ℕ)
    {c : ℂ} (hc : c ≠ 0) (hI : ∀ z ∈ I, z ^ d = c ^ d) :
    (residues S d).card * I.card ≤ d * rotRank I S := by
  classical
  let ω := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / d)
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hω0 := hω.ne_zero hd.ne'
  let r := (residues S d).card
  let a : ℕ → Fin r → ℕ := fun j i => if c * ω ^ j * ω ^ i.val ∈ I then 1 else 0
  have hcol (i : Fin r) : (∑ j ∈ Finset.range d, a j i) = I.card := by
    have hh (z) (hz : z ∈ I) : z ^ d = (c * ω ^ i.val) ^ d := by
      rw [hI z hz, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow, mul_one]
    have he := count_rotations hd hω I (mul_ne_zero hc (pow_ne_zero i.val hω0)) hh
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro j _
    dsimp only [a]
    rw [mul_right_comm]
  have hrow (j : ℕ) : (∑ i : Fin r, a j i) ≤ rotRank I S := by
    dsimp only [a]
    rw [← Finset.card_filter]
    exact rank_of_block_subset hd hω (mul_ne_zero hc (pow_ne_zero j hω0)) I S _
      (fun i hi => (Finset.mem_filter.mp hi).2)
  calc
    _ = ∑ _i : Fin r, I.card := by simp [r]
    _ = ∑ i : Fin r, ∑ j ∈ Finset.range d, a j i := by simp_rw [hcol]
    _ = ∑ j ∈ Finset.range d, ∑ i : Fin r, a j i := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range d, rotRank I S := Finset.sum_le_sum fun j _ => hrow j
    _ = _ := by simp

theorem residue_density {d : ℕ} (hd : 0 < d) {I : Finset ℂ} {S : Finset ℕ}
    {c : ℂ} (hc : c ≠ 0) (hI : ∀ z ∈ I, z ^ d = c ^ d) (hIne : I.Nonempty)
    {η : ℝ} (hrank : (rotRank I S : ℝ) ≤ η * I.card) :
    ((residues S d).card : ℝ) ≤ d * η := by
  have hpos : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hIne
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ (d : ℝ) * rotRank I S := by exact_mod_cast fourier_rank_bound hd I S hc hI
    _ ≤ (d : ℝ) * (η * I.card) := mul_le_mul_of_nonneg_left hrank (by positivity)
    _ = _ := by ring


/- ## The common period of the terminal rotations -/

def SamePower (I : Finset ℂ) (c : ℂ) (d : ℕ) : Prop := ∀ z ∈ I, z ^ d = c ^ d

theorem power_mod {z c : ℂ} (hc : c ≠ 0) {n d : ℕ} (hd : z ^ d = c ^ d)
    (hn : z ^ n = c ^ n) : z ^ (n % d) = c ^ (n % d) := by
  apply mul_right_cancel₀ (pow_ne_zero (n / d) (pow_ne_zero d hc))
  calc
    _ = z ^ (n % d) * (z ^ d) ^ (n / d) := by rw [hd]
    _ = z ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = c ^ n := hn
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem common_period {I : Finset ℂ} {c : ℂ} (hc : c ≠ 0) {h : ℕ} (hh : 0 < h)
    (hI : SamePower I c h) :
    ∃ d : ℕ, 0 < d ∧ d ∣ h ∧ ∀ n : ℕ, SamePower I c n ↔ d ∣ n := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ SamePower I c d := ⟨h, hh, hI⟩
  let d := Nat.find hex
  obtain ⟨hd, hs⟩ : 0 < d ∧ SamePower I c d := Nat.find_spec hex
  have hdiv (n : ℕ) (hn : SamePower I c n) : d ∣ n := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn0
    exact Nat.find_min hex (Nat.mod_lt n hd)
      ⟨Nat.pos_of_ne_zero hn0, fun z hz => power_mod hc (hs z hz) (hn z hz)⟩
  refine ⟨d, hd, hdiv h hI, fun n => ⟨hdiv n, ?_⟩⟩
  rintro ⟨m, rfl⟩ z hz
  rw [pow_mul, hs z hz, pow_mul]

theorem terminal_residues {I : Finset ℂ} {S : Finset ℕ} {η : ℝ} {h : ℕ}
    (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1) (hi : I.Nonempty) (hs : S.Nonempty)
    (hr : (rotRank I S : ℝ) ≤ η * I.card) :
    ∃ d : ℕ, 0 < d ∧ d ∣ h ∧ 1 ≤ (d : ℝ) * η ∧
      ((residues S d).card : ℝ) ≤ d * η ∧
      ∀ n : ℕ, ¬ d ∣ n → ∃ z ∈ I, ∃ w ∈ I, z ^ n ≠ w ^ n ∧ z ^ d = w ^ d := by
  obtain ⟨c, hc⟩ := hi
  have hc0 : c ≠ 0 := by
    intro he
    have h' := hI c hc
    rw [he, zero_pow hh.ne'] at h'
    exact zero_ne_one h'
  obtain ⟨d, hd, hdh, he⟩ := common_period hc0 hh
    (show SamePower I c h from fun z hz => (hI z hz).trans (hI c hc).symm)
  have hsame : SamePower I c d := (he d).mpr dvd_rfl
  have hcard := residue_density hd hc0 hsame ⟨c, hc⟩ hr
  have hpos : 1 ≤ (residues S d).card := Finset.card_pos.mpr (hs.image _)
  refine ⟨d, hd, hdh, le_trans (by exact_mod_cast hpos) hcard, hcard, ?_⟩
  intro n hn
  have hne := mt (he n).mp hn
  unfold SamePower at hne
  push Not at hne
  obtain ⟨z, hz, hzc⟩ := hne
  exact ⟨z, hz, c, hc, hzc, hsame z hz⟩


theorem norm_power_diff {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) :
    ‖z ^ i - 1‖ ≤ (i : ℝ) * ‖z - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show z ^ (i + 1) - 1 = z ^ i * (z - 1) + (z ^ i - 1) by rw [pow_succ]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, Nat.cast_succ]
    linarith

theorem geom_sum_vanish {z : ℂ} {d : ℕ} (hz : z ^ d = 1) (hne : z ≠ 1) :
    ∑ j ∈ Finset.range d, z ^ j = 0 := by
  have h := geom_sum_mul z d
  rw [hz, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

theorem root_separation_one {z : ℂ} {d : ℕ} (hd : 0 < d) (hz : z ^ d = 1) (hne : z ≠ 1) :
    1 ≤ (d : ℝ) * ‖z - 1‖ := by
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hz hd.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ hd'
  calc
    (d : ℝ) * 1 = ‖∑ i ∈ Finset.range d, (z ^ i - 1)‖ := by
      rw [Finset.sum_sub_distrib, geom_sum_vanish hz hne]
      simp
    _ ≤ ∑ i ∈ Finset.range d, ‖z ^ i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range d, (d : ℝ) * ‖z - 1‖ := by
      refine Finset.sum_le_sum fun i hi => (norm_power_diff hnorm i).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le)
        (norm_nonneg _)
    _ = _ := by simp

theorem root_separation {u v : ℂ} {d : ℕ} (hd : 0 < d) (hv : ‖v‖ = 1)
    (hpow : u ^ d = v ^ d) (hne : u ≠ v) : 1 ≤ (d : ℝ) * ‖u - v‖ := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have h : (u / v) ^ d = 1 := by rw [div_pow, hpow, div_self (pow_ne_zero _ hv0)]
  have h1 := root_separation_one hd h (div_ne_one_of_ne hne)
  rwa [div_sub_one hv0, norm_div, hv, div_one] at h1

theorem rotation_difference_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g) {u v : ℂ}
    {r D : ℝ} (hr : 0 < r) (hD : ∀ z : ℂ, ‖z‖ = r → ‖g (u * z) - g (v * z)‖ ≤ D)
    (n : ℕ) :
    ‖u ^ n - v ^ n‖ * (‖taylorCoeff g n‖ * r ^ n) ≤ D := by
  have h := ((taylor_expands hg).rotate u).sub ((taylor_expands hg).rotate v)
  have h' := coeff_cauchy h.entire hr hD n
  rw [← h.eq_taylor] at h'
  change ‖taylorCoeff g n * u ^ n - taylorCoeff g n * v ^ n‖ * r ^ n ≤ D at h'
  rwa [← mul_sub, norm_mul, mul_comm ‖taylorCoeff g n‖, mul_assoc] at h'

def SmallDifferences (g : ℂ → ℂ) (I : Finset ℂ) (r D : ℝ) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ∀ z : ℂ, ‖z‖ = r → ‖g (u * z) - g (v * z)‖ ≤ D

theorem outside_period_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {I : Finset ℂ} {h d : ℕ} (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1)
    (hd : 0 < d) {r D : ℝ} (hr : 0 < r) (hD : SmallDifferences g I r D)
    (hsep : ∀ n : ℕ, ¬ d ∣ n → ∃ z ∈ I, ∃ w ∈ I, z ^ n ≠ w ^ n ∧ z ^ d = w ^ d)
    (n : ℕ) (hn : ¬ d ∣ n) : ‖taylorCoeff g n‖ * r ^ n ≤ (d : ℝ) * D := by
  obtain ⟨u, hu, v, hv, hne, hpow⟩ := hsep n hn
  have hv' : ‖v ^ n‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (hI v hv) hh.ne', one_pow]
  have he : (u ^ n) ^ d = (v ^ n) ^ d := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, ← pow_mul, Nat.mul_comm, pow_mul]
  have hl := root_separation hd hv' he hne
  have hb := rotation_difference_bound hg hr (hD u hu v hv) n
  calc
    _ = 1 * (‖taylorCoeff g n‖ * r ^ n) := (one_mul _).symm
    _ ≤ ((d : ℝ) * ‖u ^ n - v ^ n‖) * (‖taylorCoeff g n‖ * r ^ n) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by positivity)


theorem maxMod_from_coefficients {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 ≤ r)
    (N : ℕ) {C A q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hhead : ∀ j < N, ‖taylorCoeff g j‖ * r ^ j ≤ C)
    (htail : ∀ j, ‖taylorCoeff g j‖ * r ^ j ≤ A * q ^ j) :
    maxMod g r ≤ (N : ℝ) * C + A * q ^ N * (1 - q)⁻¹ := by
  let u : ℕ → ℝ := fun j => ‖taylorCoeff g j‖ * r ^ j
  have hs : Summable u := (taylor_expands hg).abs_sum hr
  have hbest : maxMod g r ≤ ∑' j, u j :=
    subseries_bound hg hg (fun _ => Or.inr rfl) hr
  refine hbest.trans ?_
  rw [← hs.sum_add_tsum_nat_add N]
  apply add_le_add
  · have h := Finset.sum_le_card_nsmul (Finset.range N) u C
      (fun j hj => hhead j (Finset.mem_range.mp hj))
    simpa only [Finset.card_range, nsmul_eq_mul] using h
  · have hgeom := (hasSum_geometric_of_lt_one hq hq1).mul_left (A * q ^ N)
    rw [← hgeom.tsum_eq]
    refine ((summable_nat_add_iff N).mpr hs).tsum_le_tsum ?_ hgeom.summable
    intro j
    calc
      _ ≤ A * q ^ (j + N) := htail _
      _ = _ := by rw [add_comm, pow_add, mul_assoc]

theorem cauchy_decay {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r R q A : ℝ}
    (hR : 0 < R) (hq : 0 ≤ q) (hr : r = R * q) (hb : maxMod g R ≤ A) (j : ℕ) :
    ‖taylorCoeff g j‖ * r ^ j ≤ A * q ^ j := by
  rw [hr, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((coeff_le_maxMod hg hR j).trans hb) (pow_nonneg hq _)

theorem strip_modulus {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    {d h N : ℕ} (hdh : d ∣ h) (hh : 0 < h)
    {r A D q : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hq : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j, ‖taylorCoeff g j‖ * r ^ j ≤ A * q ^ j)
    (hout : ∀ j, ¬ d ∣ j → ‖taylorCoeff g j‖ * r ^ j ≤ (d : ℝ) * D)
    (hlarge : (N : ℝ) * (h * D) + A * q ^ N * (1 - q)⁻¹ < maxMod g r) :
    d < N ∧ maxMod (stripped g d) r ≤ (N : ℝ) * (N * D) + A * q ^ N * (1 - q)⁻¹ := by
  have hdN : d < N := by
    by_contra! hN
    apply hlarge.not_ge
    refine maxMod_from_coefficients hg hr N hq hq1 ?_ htail
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0, (taylor_expands hg).at_zero, hg0, norm_zero, zero_mul]
      positivity
    · have hnd : ¬ d ∣ j := fun h => (hj.trans_le hN).not_ge
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h)
      exact (hout j hnd).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hh hdh)) hD)
  have hd := stripped_expands hg d
  refine ⟨hdN, maxMod_from_coefficients hd.entire hr N hq hq1 ?_ ?_⟩
  · intro j _
    rw [← hd.eq_taylor]
    by_cases hj : d ∣ j
    · simp only [ite_eq_left hj, norm_zero, zero_mul]
      positivity
    · simpa only [ite_eq_right hj] using
        (hout j hj).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdN.le) hD)
  · intro j
    refine le_trans ?_ (htail j)
    rw [← hd.eq_taylor]
    by_cases hj : d ∣ j
    · simp only [ite_eq_left hj, norm_zero, zero_mul]
      positivity
    · simp only [ite_eq_right hj, le_refl]


/-- Quantitative consequences of the rank reduction on the smaller circle. -/
structure TerminalData (P : Polynomial ℂ) (g : ℂ → ℂ) (r B L ζ X U R D q : ℝ)
    (h N : ℕ) (I : Finset ℂ) : Prop where
  level : 1 ≤ L
  radius : 0 < r
  outer : 0 < R
  scale : r = R * q
  ratio : 0 ≤ q
  shrink : q < 1
  majorant : maxMod g R ≤ Real.exp (2 * L)
  window : U ≤ X
  oldCutoff : X ≤ B
  expCost : (3 * L + 2) * U < X
  order : 0 < h
  points : I.Nonempty
  roots : ∀ z ∈ I, z ^ h = 1
  first : (active (taylorCoeff (productExp P g)) r X).Nonempty
  rank : (rotRank I (active (taylorCoeff (productExp P g)) r X) : ℝ) ≤ ζ * I.card
  diam : 0 ≤ D
  close : SmallDifferences g I r D
  large : (N : ℝ) * (h * D) + Real.exp (2 * L) * q ^ N * (1 - q)⁻¹ < maxMod g r
  newMax : (N : ℝ) * (N * D) + Real.exp (2 * L) * q ^ N * (1 - q)⁻¹ ≤ Real.exp (L / 5)
  newCutoff : ((N : ℝ) * (N * D) + Real.exp (2 * L) * q ^ N * (1 - q)⁻¹) * L ^ 20 ≤ U

theorem finish_step {P : Polynomial ℂ} {g : ℂ → ℂ} {r B L ζ X U R D q : ℝ}
    {h N : ℕ} {I : Finset ℂ} (t : TerminalData P g r B L ζ X U R D q h N I)
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    {r₀ η Y₀ : ℝ} (hY₀ : 0 < Y₀) (hr : r ≤ r₀) (hη : η ≤ ζ)
    (hc : Counting (taylorCoeff (productExp P g)) r₀ B η Y₀) :
    ∃ d : ℕ, 1 ≤ (d : ℝ) * ζ ∧
      maxMod (stripped g d) r ≤ Real.exp (L / 5) ∧
      maxMod (stripped g d) r * L ^ 20 ≤ U ∧
      Counting (taylorCoeff (productExp P (stripped g d))) r U ζ Y₀ := by
  obtain ⟨d, hd, hdh, hdζ, hcard, hsep⟩ :=
    terminal_residues t.order t.roots t.points t.first t.rank
  have hout := outside_period_bound hg t.order t.roots hd t.radius t.close hsep
  have htail := cauchy_decay hg t.outer t.ratio t.scale t.majorant
  have hmod := (strip_modulus hg hg0 hdh t.order t.radius.le t.diam t.ratio t.shrink
    htail hout t.large).2
  have hrR : r ≤ R := by
    rw [t.scale]
    exact mul_le_of_le_one_right t.outer.le t.shrink.le
  have hbound : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ Real.exp (2 * L) :=
    fun _ hz => (norm_le_maxMod hg.continuous (hz.le.trans hrR)).trans t.majorant
  exact ⟨d, hdζ, hmod.trans t.newMax,
    (mul_le_mul_of_nonneg_right hmod (by positivity : 0 ≤ L ^ 20)).trans t.newCutoff,
    strip_counting hg hg0 hd t.radius hr t.window t.oldCutoff t.level t.expCost hY₀
      hη hbound hc hcard⟩

/-- The remaining circle selection problem with explicit numerical requirements. -/
def TerminalSelection (P : Polynomial ℂ) (G : ℂ → ℂ) (k : ℕ) (T Y₀ : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ) (a B η : ℝ), Stage P G k T Y₀ g a B η → η < 1 / 4 →
    ∃ (b L ζ X U R D q : ℝ) (h N : ℕ) (I : Finset ℂ),
      (k : ℝ) * T / 2 ≤ L ∧ L ≤ growth g a ∧
      b ≤ a ∧ a - b ≤ loss k T L ∧
      η ≤ ζ ∧ ζ ≤ η * (1 + loss k T L) ∧
      TerminalData P g (Real.exp b) B L ζ X U R D q h N I

theorem step_of_terminal_selection {P : Polynomial ℂ} {G : ℂ → ℂ} {k : ℕ} {T Y₀ : ℝ}
    (hY₀ : 0 < Y₀) (hsel : TerminalSelection P G k T Y₀) : DescentStep P G k T Y₀ := by
  intro g a B η s he
  obtain ⟨b, L, ζ, X, U, R, D, q, h, N, I, hL, hG, hba, hab, hζ, hz, t⟩ := hsel g a B η s he
  obtain ⟨d, hd, hmax, hcut, hcount⟩ :=
    finish_step t s.entire s.origin hY₀ (Real.exp_le_exp.mpr hba) hζ s.count
  exact ⟨b, L, d, U, ζ, hL, hG, hba, hab, s.pos.trans_le hζ, hz, hd, hmax, hcut, hcount⟩


/- ## Restricting the Fourier row space -/

def rowSpace (I : Finset ℂ) (S : Finset ℕ) : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range (fourier I S).row)

theorem rowSpace_dim (I : Finset ℂ) (S : Finset ℕ) :
    Module.finrank ℂ (rowSpace I S) = rotRank I S :=
  (fourier I S).rank_eq_finrank_span_row.symm

def project {I J : Finset ℂ} (h : J ⊆ I) : (I → ℂ) →ₗ[ℂ] (J → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun z : J => (⟨z.val, h z.property⟩ : I))

theorem project_span {I J : Finset ℂ} (h : J ⊆ I) (S : Finset ℕ) :
    LinearMap.range ((project h).domRestrict (rowSpace I S)) = rowSpace J S := by
  rw [LinearMap.range_domRestrict, rowSpace, Submodule.map_span, ← Set.range_comp]
  rfl

def restrictRows {I J : Finset ℂ} (h : J ⊆ I) (S : Finset ℕ) :
    rowSpace I S →ₗ[ℂ] (J → ℂ) := (project h).domRestrict (rowSpace I S)

theorem restrictRows_nullity {I J : Finset ℂ} (h : J ⊆ I) (S : Finset ℕ) :
    rotRank J S + Module.finrank ℂ (LinearMap.ker (restrictRows h S)) = rotRank I S := by
  have he := (restrictRows h S).finrank_range_add_finrank_ker
  rw [restrictRows, project_span, rowSpace_dim, rowSpace_dim] at he
  exact he

/-- Vectors of the row space that vanish off J, restricted to J. -/
def supportedRows {I J : Finset ℂ} (h : J ⊆ I) (S : Finset ℕ) : Submodule ℂ (J → ℂ) :=
  LinearMap.range ((restrictRows h S).domRestrict
    (LinearMap.ker (restrictRows (Finset.sdiff_subset : I \ J ⊆ I) S)))

theorem supportedRows_dim {I J : Finset ℂ} (h : J ⊆ I) (S : Finset ℕ) :
    rotRank (I \ J) S + Module.finrank ℂ (supportedRows h S) ≤ rotRank I S := by
  unfold supportedRows
  exact (Nat.add_le_add_left (LinearMap.finrank_range_le _) _).trans_eq
    (restrictRows_nullity (Finset.sdiff_subset : I \ J ⊆ I) S)

theorem supportedRows_mem {I J : Finset ℂ} (h : J ⊆ I) (S : Finset ℕ)
    {v : I → ℂ} (hv : v ∈ rowSpace I S) (hv0 : ∀ z : I, z.val ∉ J → v z = 0) :
    project h v ∈ supportedRows h S := by
  have hk : (⟨v, hv⟩ : rowSpace I S) ∈
      LinearMap.ker (restrictRows (Finset.sdiff_subset : I \ J ⊆ I) S) := by
    apply LinearMap.mem_ker.mpr
    funext z
    exact hv0 ⟨z.val, (Finset.mem_sdiff.mp z.property).1⟩ (Finset.mem_sdiff.mp z.property).2
  exact ⟨⟨⟨v, hv⟩, hk⟩, rfl⟩

theorem supportedRows_bound {I J : Finset ℂ} (h : J ⊆ I) {S : Finset ℕ}
    {η : ℝ} (hr : (rotRank I S : ℝ) ≤ η * I.card)
    (hl : η * (I \ J).card ≤ (rotRank (I \ J) S : ℝ)) :
    (Module.finrank ℂ (supportedRows h S) : ℝ) ≤ η * J.card := by
  have hd : (rotRank (I \ J) S : ℝ) + Module.finrank ℂ (supportedRows h S) ≤ rotRank I S :=
    by exact_mod_cast supportedRows_dim h S
  have hc : ((I \ J).card : ℝ) + J.card = I.card :=
    by exact_mod_cast Finset.card_sdiff_add_card_eq_card h
  rw [← hc, mul_add] at hr
  linarith


/- ## Termination of the rank reduction

We minimize cardinality over all admissible pairs of a subset and a
cutoff. A decrease in cardinality by a factor of two pays for the
change in the cutoff.
-/

structure RankCandidate (J : Finset ℂ) (c : ℕ → ℂ) (r η x₀ x₁ : ℝ) (p : ℕ)
    (I : Finset ℂ) (X : ℝ) : Prop where
  sub : I ⊆ J
  nonempty : I.Nonempty
  budget : x₀ * (I.card : ℝ) ^ p ≤ X
  upper : X ≤ x₁
  rank : (rotRank I (active c r X) : ℝ) ≤ η * I.card

theorem RankCandidate.lower {J I : Finset ℂ} {c : ℕ → ℂ} {r η x₀ x₁ X : ℝ} {p : ℕ}
    (hc : RankCandidate J c r η x₀ x₁ p I X) (hx : 0 ≤ x₀) : x₀ ≤ X := by
  have h : (1 : ℝ) ≤ I.card := by exact_mod_cast hc.nonempty.card_pos
  exact (le_mul_of_one_le_right hx (one_le_pow₀ h)).trans hc.budget

theorem rank_candidate_min {J : Finset ℂ} {c : ℕ → ℂ} {r η x₀ x₁ : ℝ} {p : ℕ}
    (hJ : J.Nonempty) (hbudget : x₀ * (J.card : ℝ) ^ p ≤ x₁)
    (hr : (rotRank J (active c r x₁) : ℝ) ≤ η * J.card) :
    ∃ (I : Finset ℂ) (X : ℝ), RankCandidate J c r η x₀ x₁ p I X ∧
      ∀ (S : Finset ℂ) (Y : ℝ), RankCandidate J c r η x₀ x₁ p S Y → I.card ≤ S.card := by
  classical
  let ok := fun n : ℕ => ∃ (I : Finset ℂ) (X : ℝ),
    RankCandidate J c r η x₀ x₁ p I X ∧ I.card = n
  have hex : ∃ n, ok n := ⟨J.card, J, x₁, ⟨Finset.Subset.refl _, hJ, hbudget, le_rfl, hr⟩, rfl⟩
  obtain ⟨I, X, hc, he⟩ := Nat.find_spec hex
  exact ⟨I, X, hc, fun S Y h => he.trans_le (Nat.find_min' hex ⟨S, Y, h, rfl⟩)⟩

theorem candidate_complement {J I S : Finset ℂ} {c : ℕ → ℂ} {r η x₀ x₁ X : ℝ} {p : ℕ}
    (hx : 0 ≤ x₀) (h : RankCandidate J c r η x₀ x₁ p I X)
    (hmin : ∀ (A : Finset ℂ) (Y : ℝ), RankCandidate J c r η x₀ x₁ p A Y → I.card ≤ A.card)
    (hS : S ⊆ I) (hne : S.Nonempty) :
    η * (I \ S).card ≤ (rotRank (I \ S) (active c r X) : ℝ) := by
  by_cases hne' : (I \ S).Nonempty
  · by_contra! hlt
    have hsub := (Finset.sdiff_subset : I \ S ⊆ I)
    have hb : x₀ * ((I \ S).card : ℝ) ^ p ≤ X := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Finset.card_le_card hsub)) _) hx) h.budget
    have hcard := hmin _ _ ⟨hsub.trans h.sub, hne', hb, h.upper, hlt.le⟩
    have hsum := Finset.card_sdiff_add_card_eq_card hS
    have hpos := hne.card_pos
    omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne'
    simp [he]

theorem rank_budget_half {p n m : ℕ} {X Y x₀ : ℝ} (hx : 0 ≤ x₀)
    (hm : 2 * m ≤ n) (hb : x₀ * (n : ℝ) ^ p ≤ X) (hy : X ≤ (2 : ℝ) ^ p * Y) :
    x₀ * (m : ℝ) ^ p ≤ Y := by
  have he : (2 : ℝ) * m ≤ n := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ) ^ p)
  calc
    _ = x₀ * ((2 : ℝ) * m) ^ p := by rw [mul_pow]; ring
    _ ≤ x₀ * (n : ℝ) ^ p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he _) hx
    _ ≤ _ := hb.trans hy

/-- A single analytic splitting estimate, needed only when the rotations
are separated. The right hand dimension is that of the supported vectors. -/
def Splitting (g : ℂ → ℂ) (J : Finset ℂ) (c : ℕ → ℂ) (r η x₀ x₁ τ : ℝ) (p : ℕ) : Prop :=
  ∀ (I : Finset ℂ) (X : ℝ), RankCandidate J c r η x₀ x₁ p I X →
    ¬SmallDifferences g I r (X * τ) →
    ∃ (S : Finset ℂ) (Y : ℝ) (h : S ⊆ I), S.Nonempty ∧ 2 * S.card ≤ I.card ∧
      Y ≤ X ∧ X ≤ (2 : ℝ) ^ p * Y ∧
      rotRank S (active c r Y) ≤ Module.finrank ℂ (supportedRows h (active c r X))

theorem rank_reduction {g : ℂ → ℂ} {J : Finset ℂ} {c : ℕ → ℂ} {r η x₀ x₁ τ : ℝ}
    {p : ℕ} (hJ : J.Nonempty) (hx : 0 ≤ x₀) (hbudget : x₀ * (J.card : ℝ) ^ p ≤ x₁)
    (hr : (rotRank J (active c r x₁) : ℝ) ≤ η * J.card)
    (hs : Splitting g J c r η x₀ x₁ τ p) :
    ∃ (I : Finset ℂ) (X : ℝ), I ⊆ J ∧ I.Nonempty ∧ x₀ ≤ X ∧ X ≤ x₁ ∧
      (rotRank I (active c r X) : ℝ) ≤ η * I.card ∧ SmallDifferences g I r (X * τ) := by
  obtain ⟨I, X, hc, hm⟩ := rank_candidate_min hJ hbudget hr
  refine ⟨I, X, hc.sub, hc.nonempty, hc.lower hx, hc.upper, hc.rank, ?_⟩
  by_contra hfar
  obtain ⟨S, Y, hSI, hne, hhalf, hYX, hXY, hdim⟩ := hs I X hc hfar
  have hrest := candidate_complement hx hc hm hSI hne
  have hdim' := supportedRows_bound hSI hc.rank hrest
  have hrank : (rotRank S (active c r Y) : ℝ) ≤ η * S.card :=
    (Nat.cast_le.mpr hdim).trans hdim'
  have hsmall := hm S Y ⟨hSI.trans hc.sub, hne, rank_budget_half hx hhalf hc.budget hXY,
    hYX.trans hc.upper, hrank⟩
  have hpos := hne.card_pos
  omega


/- ## The initial rank bound -/

def annihilatorSpace (I : Finset ℂ) (B : Finset ℕ) (h : ℕ) : Submodule ℂ (I → ℂ) :=
  LinearMap.ker (fourier I (Finset.range h \ B)).mulVecLin

theorem residues_small {S : Finset ℕ} {h : ℕ} (hs : S ⊆ Finset.range h) :
    residues S h = S := by
  unfold residues
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  exact fun j hj => Nat.mod_eq_of_lt (Finset.mem_range.mp (hs hj))

theorem annihilator_bound {I : Finset ℂ} {B : Finset ℕ} {h : ℕ}
    (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1) (hB : B ⊆ Finset.range h) :
    h * Module.finrank ℂ (annihilatorSpace I B h) ≤ B.card * I.card := by
  let S := Finset.range h \ B
  have hcs : S.card + B.card = h := (Finset.card_sdiff_add_card_eq_card hB).trans
    (Finset.card_range _)
  have hdim : rotRank I S + Module.finrank ℂ (annihilatorSpace I B h) = I.card := by
    have he := (fourier I S).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_coe] at he
    exact he
  have hr := fourier_rank_bound hh I S (c := 1) one_ne_zero (fun z hz => by
    rw [hI z hz, one_pow])
  rw [residues_small (show S ⊆ Finset.range h from Finset.sdiff_subset)] at hr
  have he₁ := congrArg (fun m => h * m) hdim
  have he₂ := congrArg (fun m => m * I.card) hcs
  rw [Nat.mul_add] at he₁
  rw [Nat.add_mul] at he₂
  omega

theorem initial_rank_bound {I : Finset ℂ} {B S : Finset ℕ} {h : ℕ} {η : ℝ}
    (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1) (hB : B ⊆ Finset.range h)
    (hη : (B.card : ℝ) ≤ η * h) (hr : rotRank I S ≤ Module.finrank ℂ (annihilatorSpace I B h)) :
    (rotRank I S : ℝ) ≤ η * I.card := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ hh'
  have hle := (Nat.mul_le_mul_left h hr).trans (annihilator_bound hh hI hB)
  calc
    _ ≤ (B.card : ℝ) * I.card := by exact_mod_cast hle
    _ ≤ η * h * I.card := mul_le_mul_of_nonneg_right hη (by positivity)
    _ = _ := by ring

theorem annihilator_mem {I : Finset ℂ} {B : Finset ℕ} {h : ℕ} {u : I → ℂ} :
    u ∈ annihilatorSpace I B h ↔
      ∀ j ∈ Finset.range h \ B, (∑ z : I, (z : ℂ) ^ j * u z) = 0 := by
  rw [annihilatorSpace, LinearMap.mem_ker]
  exact ⟨fun he j hj => congrFun he ⟨j, hj⟩, fun he => funext (fun j => he j.val j.property)⟩


/- ## Fourier projections -/

def rotations (ω : ℂ) (h : ℕ) : Finset ℂ :=
  (Finset.range h).image (fun j => ω ^ j)

theorem rotations_card {ω : ℂ} {h : ℕ} (hω : IsPrimitiveRoot ω h) :
    (rotations ω h).card = h := by
  rw [rotations, Finset.card_image_iff.mpr, Finset.card_range]
  intro i hi j hj he
  exact hω.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he

theorem rotations_pow {ω : ℂ} {h : ℕ} (hω : IsPrimitiveRoot ω h)
    {z : ℂ} (hz : z ∈ rotations ω h) : z ^ h = 1 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]

theorem roots_sum {ω : ℂ} {h : ℕ} (hω : IsPrimitiveRoot ω h) (m : ℕ) :
    (∑ z ∈ rotations ω h, z ^ m) = if h ∣ m then (h : ℂ) else 0 := by
  have hinj : Set.InjOn (fun j : ℕ => ω ^ j) ↑(Finset.range h) :=
    fun _ hi _ hj he => hω.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  rw [rotations, Finset.sum_image hinj]
  have he (j : ℕ) : (ω ^ j) ^ m = (ω ^ m) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [he]
  by_cases hd : h ∣ m
  · simp [(hω.pow_eq_one_iff_dvd _).mpr hd, hd]
  · rw [ite_eq_right hd]
    exact geom_sum_vanish (by rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow])
      (mt (hω.pow_eq_one_iff_dvd m).mp hd)

def frequencyPart (c : ℕ → ℂ) (h l : ℕ) (z : ℂ) : ℂ :=
  ∑' n, (if h ∣ l + n then c n else 0) * z ^ n

theorem frequency_expands {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) (h l : ℕ) :
    Expands (fun n => if h ∣ l + n then c n else 0) (frequencyPart c h l) := by
  apply hc.restrict
  intro n
  by_cases hn : h ∣ l + n <;> simp [hn]

theorem frequency_sum {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f)
    {ω : ℂ} {h : ℕ} (hω : IsPrimitiveRoot ω h) (l : ℕ) (z : ℂ) :
    ∑ u ∈ rotations ω h, u ^ l * f (u * z) = (h : ℂ) * frequencyPart c h l z := by
  have hs := hasSum_sum (s := rotations ω h)
    (f := fun u n => u ^ l * (c n * (u * z) ^ n))
    (a := fun u => u ^ l * f (u * z)) (fun u _ => (hc (u * z)).mul_left (u ^ l))
  apply hs.unique
  refine ((frequency_expands hc h l z).mul_left (h : ℂ)).congr_fun ?_
  intro n
  calc
    _ = (∑ u ∈ rotations ω h, u ^ (l + n)) * (c n * z ^ n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [pow_add, mul_pow]
      ring
    _ = _ := by
      rw [roots_sum hω]
      by_cases hn : h ∣ l + n <;> simp [hn]

theorem first_coefficient {P : Polynomial ℂ} {m : ℕ}
    (hlo : ∀ j, j < m → P.coeff j = 0) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 = 0) : taylorCoeff (productExp P g) m = P.coeff m := by
  have hb := taylor_expands hg.cexp
  have h := ((poly_expands P).mul hb).eq_taylor
  change convolution P.coeff (taylorCoeff (fun z => Complex.exp (g z))) =
    taylorCoeff (productExp P g) at h
  rw [← h, convolution, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self, hb.at_zero, hg0, Complex.exp_zero, mul_one]
  · intro j hj hjm
    have hj' := Finset.mem_range.mp hj
    rw [hlo j (by omega), zero_mul]


theorem active_nonempty_threshold {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ r : ℝ, 1 ≤ r →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → g 0 = 0 →
        (active (taylorCoeff (productExp P g)) r X).Nonempty := by
  classical
  have hex : ∃ j, P.coeff j ≠ 0 := by
    by_contra! h
    exact hP (Polynomial.ext fun i => by rw [h, Polynomial.coeff_zero])
  let m := Nat.find hex
  have hm : P.coeff m ≠ 0 := Nat.find_spec hex
  have hlo (j) (hj : j < m) : P.coeff j = 0 := by
    by_contra h
    exact Nat.find_min hex hj h
  refine ⟨max (m : ℝ) (-Real.log ‖P.coeff m‖), ?_⟩
  intro X hX r hr g hg hg0
  obtain ⟨hmX, hlog⟩ := max_le_iff.mp hX
  refine ⟨m, mem_active.mpr ⟨hmX, ?_⟩⟩
  rw [first_coefficient hlo hg hg0]
  refine le_trans ?_ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr))
  exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr hm)).mp (by linarith)


/- ## Nonzero minors of roots of unity -/

theorem det_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    {B : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have ht (σ : Equiv.Perm ι) :
      ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M (σ i) i‖ ≤ B ^ Fintype.card ι := by
    have hs : ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hs, one_mul, norm_prod]
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (M (σ i) i))
      (fun i _ => hM (σ i) i)
    simpa using h
  have h := Finset.sum_le_card_nsmul Finset.univ _ _ (fun σ _ => ht σ)
  simpa only [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] using h

theorem integral_norm_lower {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) : 1 ≤ ‖Algebra.norm ℚ x‖ := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have hn : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx0
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, map_zero] at hm
    exact hn hm.symm
  rw [← hm, eq_intCast, ← Rat.norm_cast_real, Rat.cast_intCast, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hm0

theorem integral_conjugate_bound {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {x : K} (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) {B : ℝ} (hb : 1 ≤ B)
    (hB : ∀ τ : K →+* ℂ, ‖τ x‖ ≤ B) {h : ℕ} (hd : Module.finrank ℚ K ≤ h) :
    1 ≤ ‖σ x‖ * B ^ h := by
  classical
  have hhouse : NumberField.house x ≤ B := by
    obtain ⟨τ, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun τ : K →+* ℂ => ‖τ x‖₊)
    rw [NumberField.house_eq_sup', he]
    exact hB τ
  refine (integral_norm_lower hx hx0).trans
    ((NumberField.norm_norm_le_norm_mul_house_pow x σ).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (pow_le_pow_left₀ (NumberField.house_nonneg x) hhouse _).trans
    (pow_le_pow_right₀ hb (by omega))

theorem lift_root {K : Type*} [Field K] [NumberField K] {h : ℕ} [NeZero h]
    [IsCyclotomicExtension {h} ℚ K] (σ : K →+* ℂ) {z : ℂ} (hz : z ^ h = 1) :
    ∃ u : K, u ^ h = 1 ∧ σ u = z := by
  let ω := IsCyclotomicExtension.zeta h ℚ K
  have hω : IsPrimitiveRoot ω h := IsCyclotomicExtension.zeta_spec h ℚ K
  obtain ⟨i, _, hi⟩ := (hω.map_of_injective σ.injective).eq_pow_of_pow_eq_one hz
  exact ⟨ω ^ i, by rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow],
    by rw [map_pow, hi]⟩

theorem root_minor_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℕ} (hh : 0 < h)
    (M : Matrix ι ι ℂ) (hM : ∀ i j, (M i j) ^ h = 1) (hne : M.det ≠ 0) :
    1 ≤ ‖M.det‖ * ((Fintype.card ι).factorial : ℝ) ^ h := by
  classical
  let _ : NeZero h := ⟨hh.ne'⟩
  let _ : NeZero (h : ℚ) := ⟨by exact_mod_cast hh.ne'⟩
  let K := CyclotomicField h ℚ
  let _ : IsCyclotomicExtension {h} ℚ K := CyclotomicField.isCyclotomicExtension h ℚ
  let σ : K →+* ℂ := Classical.arbitrary _
  choose u hu hue using fun i j => lift_root σ (hM i j)
  let A : Matrix ι ι K := Matrix.of u
  have hA : ∀ i j, (A i j) ^ h = 1 := hu
  have hσ : σ.mapMatrix A = M := by
    ext i j
    exact hue i j
  have hdet : σ A.det = M.det := by rw [σ.map_det, hσ]
  have hA0 : A.det ≠ 0 := by
    intro he
    rw [he, map_zero] at hdet
    exact hne hdet.symm
  have hint : IsIntegral ℤ A.det := by
    apply IsIntegral.det
    intro i j
    exact IsIntegral.of_pow hh (by rw [hA i j]; exact isIntegral_one)
  have hdim : Module.finrank ℚ K ≤ h :=
    (IsCyclotomicExtension.Rat.finrank h K).trans_le (Nat.totient_le h)
  have hone : (1 : ℝ) ≤ (Fintype.card ι).factorial := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  rw [← hdet]
  refine integral_conjugate_bound σ hint hA0 hone ?_ hdim
  intro τ
  rw [τ.map_det]
  have hm (i j : ι) : ‖τ.mapMatrix A i j‖ ≤ 1 := by
    apply le_of_eq
    apply Complex.norm_eq_one_of_pow_eq_one _ hh.ne'
    change (τ (A i j)) ^ h = 1
    rw [← map_pow, hA i j, map_one]
  simpa only [one_pow, mul_one] using det_norm_bound (τ.mapMatrix A) hm


/- ## Choosing a full rank minor and estimating the coordinates -/

theorem column_basis {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    ∃ e : Fin M.rank → κ, LinearIndependent ℂ (M.submatrix id e).col ∧
      LinearMap.range (M.submatrix id e).mulVecLin = LinearMap.range M.mulVecLin := by
  have h := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range M.col)
  rw [← M.rank_eq_finrank_span_cols] at h
  obtain ⟨f, hf, hs, hli⟩ := h
  choose e he using hf
  have he' : (M.submatrix id e).col = f := funext he
  refine ⟨e, he' ▸ hli, ?_⟩
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, he', hs]

theorem independent_columns {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ)
    {m : ℕ} (hm : m ≤ M.rank) :
    ∃ e : Fin m → κ, LinearIndependent ℂ (M.submatrix id e).col := by
  obtain ⟨e, he, _⟩ := column_basis M
  exact ⟨e ∘ Fin.castLE hm, he.comp _ (Fin.castLE_injective hm)⟩

theorem rows_for_columns {ι : Type*} [Fintype ι] {m : ℕ} (A : Matrix ι (Fin m) ℂ)
    (hA : LinearIndependent ℂ A.col) : ∃ f : Fin m → ι, (A.submatrix f id).det ≠ 0 := by
  have ha : m ≤ A.transpose.rank := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hA,
      Fintype.card_fin]
  obtain ⟨f, hf⟩ := independent_columns A.transpose ha
  have hr : LinearIndependent ℂ (A.submatrix f id).row := hf
  exact ⟨f, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hr)).ne_zero⟩

theorem rank_minor {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ)
    {m : ℕ} (hm : m ≤ M.rank) :
    ∃ (f : Fin m → ι) (e : Fin m → κ), (M.submatrix f e).det ≠ 0 := by
  obtain ⟨e, he⟩ := independent_columns M hm
  obtain ⟨f, hf⟩ := rows_for_columns _ he
  exact ⟨f, e, hf⟩

theorem det_one_column_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (j : ι) {ε B : ℝ} (hε : 0 ≤ ε) (hj : ∀ i, ‖M i j‖ ≤ ε)
    (hM : ∀ i k, k ≠ j → ‖M i k‖ ≤ B) :
    ‖M.det‖ ≤ (Fintype.card ι).factorial * (ε * B ^ (Fintype.card ι - 1)) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have ht (σ : Equiv.Perm ι) :
      ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M (σ i) i‖ ≤ ε * B ^ (Fintype.card ι - 1) := by
    have hs : ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hs, one_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine mul_le_mul (hj _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hε
    have h := Finset.prod_le_prod₀ (s := Finset.univ.erase j) (fun i _ => norm_nonneg (M (σ i) i))
      (fun i hi => hM (σ i) i (Finset.mem_erase.mp hi).1)
    simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ] using h
  have h := Finset.sum_le_card_nsmul Finset.univ _ _ (fun σ _ => ht σ)
  simpa only [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] using h

theorem cramer_bound {m h : ℕ} (hh : 0 < h) (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j, (A i j) ^ h = 1) (ha : A.det ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (v : Fin m → ℂ) (hv : ∀ i, ‖A.mulVec v i‖ ≤ ε) (j : Fin m) :
    ‖v j‖ ≤ ((m.factorial : ℝ) ^ h) * (m.factorial * ε) := by
  have hcr : (A.updateCol j (A.mulVec v)).det = A.det * v j := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hdet := det_one_column_bound (A.updateCol j (A.mulVec v)) j (B := 1) hε
    (fun i => by rw [Matrix.updateCol_self]; exact hv i)
    (fun i k hk => by
      rw [Matrix.updateCol_ne hk]
      exact (Complex.norm_eq_one_of_pow_eq_one (hA i k) hh.ne').le)
  rw [hcr, norm_mul, Fintype.card_fin, one_pow, mul_one] at hdet
  have hl := root_minor_bound hh A hA ha
  rw [Fintype.card_fin] at hl
  calc
    _ = 1 * ‖v j‖ := (one_mul _).symm
    _ ≤ (‖A.det‖ * (m.factorial : ℝ) ^ h) * ‖v j‖ :=
      mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ((m.factorial : ℝ) ^ h) * (‖A.det‖ * ‖v j‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdet (by positivity)


def solveCost (h : ℕ) : ℝ := (h : ℝ) * ((h.factorial : ℝ) ^ h * h.factorial)

theorem bounded_representation {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ℕ}
    (hh : 0 < h) (M : Matrix ι κ ℂ) (hM : ∀ i j, (M i j) ^ h = 1)
    (hr : M.rank ≤ h) {y : ι → ℂ} (hy : y ∈ LinearMap.range M.mulVecLin)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i, ‖y i‖ ≤ ε) :
    ∃ (e : Fin M.rank → κ) (w : Fin M.rank → ℂ),
      (∀ i, ∑ j, M i (e j) * w j = y i) ∧
      ∑ j, ‖w j‖ ≤ solveCost h * ε := by
  obtain ⟨e, he, hspan⟩ := column_basis M
  rw [← hspan] at hy
  obtain ⟨w, hw⟩ := hy
  obtain ⟨f, hf⟩ := rows_for_columns _ he
  let A := (M.submatrix id e).submatrix f id
  have hA (i j) : (A i j) ^ h = 1 := hM _ _
  have hay (i) : A.mulVec w i = y (f i) := congrFun hw (f i)
  have hAε (i) : ‖A.mulVec w i‖ ≤ ε := by rw [hay]; exact hb _
  have hbound (j) := cramer_bound hh A hA hf hε w hAε j
  refine ⟨e, w, fun i => congrFun hw i, ?_⟩
  have hs := Finset.sum_le_card_nsmul Finset.univ (fun j => ‖w j‖) _ (fun j _ => hbound j)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hfac : (M.rank.factorial : ℝ) ≤ h.factorial := by exact_mod_cast Nat.factorial_le hr
  have hr' : (M.rank : ℝ) ≤ h := by exact_mod_cast hr
  refine hs.trans ?_
  rw [solveCost, mul_assoc, mul_assoc]
  gcongr

theorem kernel_correction {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ℕ}
    (hh : 0 < h) (M : Matrix ι κ ℂ) (hM : ∀ i j, (M i j) ^ h = 1)
    (hr : M.rank ≤ h) (v : κ → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i, ‖M.mulVec v i‖ ≤ ε) :
    ∃ u ∈ LinearMap.ker M.mulVecLin, ∀ j, ‖v j - u j‖ ≤ solveCost h * ε := by
  classical
  obtain ⟨e, w, hw, hcost⟩ := bounded_representation hh M hM hr
    (show M.mulVec v ∈ LinearMap.range M.mulVecLin from ⟨v, rfl⟩) hε hb
  let t : κ → ℂ := fun j => ∑ k, if e k = j then w k else 0
  have ht : M.mulVecLin t = M.mulVecLin v := by
    funext i
    change (∑ j, M i j * t j) = M.mulVec v i
    dsimp only [t]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← hw i]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp [mul_ite]
  refine ⟨v - t, LinearMap.mem_ker.mpr (by rw [map_sub, ht, sub_self]), ?_⟩
  intro j
  rw [Pi.sub_apply, sub_sub_cancel]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans hcost)
  intro k _
  by_cases he : e k = j <;> simp [he]

theorem rowSpace_restrict {I J : Finset ℂ} (h : J ⊆ I) (S : Finset ℕ)
    {v : I → ℂ} (hv : v ∈ rowSpace I S) : project h v ∈ rowSpace J S := by
  rw [← project_span h S]
  exact ⟨⟨v, hv⟩, rfl⟩

theorem rowSpace_transpose (I : Finset ℂ) (S : Finset ℕ) :
    LinearMap.range (fourier I S).transpose.mulVecLin = rowSpace I S := by
  rw [Matrix.range_mulVecLin]
  rfl

theorem correct_row_projection {I J : Finset ℂ} (hJ : J ⊆ I) (S : Finset ℕ)
    {h : ℕ} (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1) (hcard : I.card ≤ h)
    {v : I → ℂ} (hv : v ∈ rowSpace I S) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ z : I, z.val ∉ J → ‖v z‖ ≤ ε) :
    ∃ u ∈ supportedRows hJ S, ∀ z : J, ‖project hJ v z - u z‖ ≤ solveCost h * ε := by
  classical
  let T := I \ J
  have hT : T ⊆ I := Finset.sdiff_subset
  let M := (fourier T S).transpose
  have hM (i : T) (j : S) : M i j ^ h = 1 := by
    change (i.val ^ j.val) ^ h = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hI i.val (hT i.property), one_pow]
  have hr : M.rank ≤ h := by
    refine M.rank_le_card_height.trans ?_
    rw [Fintype.card_coe]
    exact (Finset.card_le_card hT).trans hcard
  have hy : project hT v ∈ LinearMap.range M.mulVecLin := by
    rw [rowSpace_transpose]
    exact rowSpace_restrict hT S hv
  have hyε (i : T) : ‖project hT v i‖ ≤ ε :=
    hb ⟨i.val, hT i.property⟩ (Finset.mem_sdiff.mp i.property).2
  obtain ⟨e, w, hw, hcost⟩ := bounded_representation hh M hM hr hy hε hyε
  let u := (∑ j, w j • (fourier I S).row (e j) : I → ℂ)
  have hu : u ∈ rowSpace I S := by
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have heu (z : I) : u z = ∑ j, z.val ^ (e j).val * w j := by
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      fourier, Matrix.of_apply, mul_comm]
  have hzero (z : I) (hz : z.val ∉ J) : (v - u) z = 0 := by
    let i : T := ⟨z.val, Finset.mem_sdiff.mpr ⟨z.property, hz⟩⟩
    rw [Pi.sub_apply, heu, sub_eq_zero]
    exact (hw i).symm
  refine ⟨project hJ (v - u), supportedRows_mem hJ S ((rowSpace I S).sub_mem hv hu) hzero, ?_⟩
  intro z
  rw [map_sub, Pi.sub_apply, sub_sub_cancel]
  let i : I := ⟨z.val, hJ z.property⟩
  change ‖u i‖ ≤ _
  rw [heu]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) hcost)
  intro j _
  rw [norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one (hI i.val i.property) hh.ne',
    one_pow, one_mul]


/- ## Propagation from a small disk to the origin

Multiplying by a positive integral power of the reciprocal disk
automorphism lets us apply the maximum modulus principle directly.
-/

def diskFactor (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ((R : ℂ) ^ 2 - (starRingEnd ℂ) c * z) / (R * (z - c))

theorem diskFactor_diff {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ≠ c) :
    DifferentiableAt ℂ (diskFactor c R) z := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  exact ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).div
    ((differentiableAt_id.sub_const c).const_mul _) (mul_ne_zero hR' (sub_ne_zero.mpr hz))

theorem diskFactor_boundary {c z : ℂ} {R : ℝ} (hR : 0 < R) (hc : ‖c‖ < R)
    (hz : ‖z‖ = R) : ‖diskFactor c R z‖ = 1 := by
  have hzc : z ≠ c := by rintro rfl; linarith
  have hs : (R : ℂ) ^ 2 = (starRingEnd ℂ) z * z := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, Complex.ofReal_pow]
  have hpos := mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hzc))
  rw [diskFactor, hs, ← sub_mul, ← map_sub, norm_div, norm_mul, Complex.norm_conj,
    hz, norm_mul, Complex.norm_of_nonneg hR.le, mul_comm ‖z - c‖, div_self hpos.ne']

theorem diskFactor_inner {c z : ℂ} {R s : ℝ} (hR : 0 < R) (hc : ‖c‖ < R)
    (hs : 0 < s) (hz : ‖z‖ ≤ R) (hzc : ‖z - c‖ = s) :
    ‖diskFactor c R z‖ ≤ 2 * R / s := by
  rw [diskFactor, norm_div, norm_mul (R : ℂ), Complex.norm_of_nonneg hR.le, hzc]
  have hh : ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) c * z‖ ≤ R * (2 * R) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj]
    nlinarith [mul_le_mul hc.le hz (norm_nonneg z) hR.le]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ R * s)).trans_eq ?_
  exact mul_div_mul_left _ _ hR.ne'

theorem diskFactor_zero {c : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖diskFactor c R 0‖ = R / ‖c‖ := by
  rw [diskFactor, mul_zero, sub_zero, zero_sub, norm_div, norm_pow, norm_mul,
    Complex.norm_of_nonneg hR.le, norm_neg, sq, mul_div_mul_left _ _ hR.ne']

theorem propagate_disk {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} {R s B ε : ℝ} (hR : 0 < R) (hs : 0 < s) (hc : ‖c‖ < R) (hsc : s < ‖c‖)
    (houter : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ B)
    (hinner : ∀ z : ℂ, ‖z - c‖ = s → ‖F z‖ ≤ ε)
    (m : ℕ) (hcost : ε * (2 * R / s) ^ m ≤ B) :
    ‖F 0‖ * (R / ‖c‖) ^ m ≤ B := by
  let U := Metric.ball (0 : ℂ) R ∩ (Metric.closedBall c s)ᶜ
  let H := fun z => F z * diskFactor c R z ^ m
  have hU : U ⊆ Metric.ball 0 R := inter_subset_left
  have h0 : (0 : ℂ) ∈ U := by
    refine ⟨Metric.mem_ball_self hR, ?_⟩
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_left, not_le] using hsc
  have hcl : closure U ⊆ (Metric.ball c s)ᶜ :=
    closure_minimal (fun _ hz h => hz.2 (Metric.ball_subset_closedBall h))
      Metric.isOpen_ball.isClosed_compl
  have hdiff : DifferentiableOn ℂ H (closure U) := by
    intro z hz
    have hne : z ≠ c := fun he => hcl hz (he ▸ Metric.mem_ball_self hs)
    exact ((hF z).mul ((diskFactor_diff hR hne).pow m)).differentiableWithinAt
  have hfr (z : ℂ) (hz : z ∈ frontier U) : ‖H z‖ ≤ B := by
    dsimp only [H]
    rw [norm_mul, norm_pow]
    rcases frontier_inter_subset _ _ hz with h | h
    · have hzr := mem_sphere_zero_iff_norm.mp (Metric.frontier_ball_subset_sphere h.1)
      rw [diskFactor_boundary hR hc hzr, one_pow, mul_one]
      exact houter z hzr
    · have hzr := mem_closedBall_zero_iff.mp (Metric.closure_ball_subset_closedBall h.1)
      have hzs := h.2
      rw [frontier_compl] at hzs
      have hdist := Metric.mem_sphere.mp (Metric.frontier_closedBall_subset_sphere hzs)
      rw [dist_eq_norm] at hdist
      refine le_trans ?_ hcost
      have hl := hinner z hdist
      exact mul_le_mul hl (pow_le_pow_left₀ (norm_nonneg _)
        (diskFactor_inner hR hc hs hzr hdist) _) (by positivity) ((norm_nonneg _).trans hl)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset hU) hdiff.diffContOnCl hfr (subset_closure h0)
  simpa only [H, norm_mul, norm_pow, diskFactor_zero hR] using hmax


/- ## Normalized derivatives in a quotient space -/

section Jets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def jet (f : ℂ → E) (n : ℕ) (z : ℂ) : E :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z

theorem iterated_entire [CompleteSpace E] {f : ℂ → E} (hf : Differentiable ℂ f) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem jet_entire [CompleteSpace E] {f : ℂ → E} (hf : Differentiable ℂ f) (n : ℕ) :
    Differentiable ℂ (jet f n) :=
  (iterated_entire hf n).const_smul _

theorem iterated_linear [CompleteSpace E] (A : E →L[ℂ] F) {f : ℂ → E}
    (hf : Differentiable ℂ f) (n : ℕ) :
    iteratedDeriv n (A ∘ f) = A ∘ iteratedDeriv n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext z
    exact (A.hasFDerivAt.comp_hasDerivAt z ((iterated_entire hf n) z).hasDerivAt).deriv

theorem jet_linear [CompleteSpace E] (A : E →L[ℂ] F) {f : ℂ → E}
    (hf : Differentiable ℂ f) (n : ℕ) (z : ℂ) : jet (A ∘ f) n z = A (jet f n z) := by
  rw [jet, iterated_linear A hf, Function.comp_apply, jet, map_smul]

theorem jet_cauchy [CompleteSpace E] {f : ℂ → E} (hf : Differentiable ℂ f)
    {z : ℂ} {r B : ℝ} (hr : 0 < r) (hb : ∀ w : ℂ, ‖w - z‖ = r → ‖f w‖ ≤ B) (n : ℕ) :
    ‖jet f n z‖ ≤ B / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z) n hr
    hf.diffContOnCl (fun w hw => hb w (by rwa [Metric.mem_sphere, dist_eq_norm] at hw))
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [jet, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn, ← mul_div_assoc]
  exact h

end Jets

theorem jet_zero (f : ℂ → ℂ) (n : ℕ) : jet f n 0 = taylorCoeff f n := rfl

theorem jet_component {ι : Type*} [Fintype ι] {H : ℂ → ι → ℂ} (hH : Differentiable ℂ H)
    (i : ι) (n : ℕ) (z : ℂ) : jet H n z i = jet (fun w => H w i) n z :=
  (jet_linear (ContinuousLinearMap.proj i) hH n z).symm

def NearSpace {ι : Type*} (V : Submodule ℂ (ι → ℂ)) (v : ι → ℂ) (ε : ℝ) : Prop :=
  ∃ u ∈ V, ∀ j, ‖v j - u j‖ ≤ ε

theorem NearSpace.mono {ι : Type*} {V : Submodule ℂ (ι → ℂ)} {v : ι → ℂ} {ε δ : ℝ}
    (h : NearSpace V v ε) (he : ε ≤ δ) : NearSpace V v δ := by
  obtain ⟨u, hu, hclose⟩ := h
  exact ⟨u, hu, fun j => (hclose j).trans he⟩

theorem NearSpace.quotient {ι : Type*} [Fintype ι] {V : Submodule ℂ (ι → ℂ)}
    {v : ι → ℂ} {ε : ℝ} (h : NearSpace V v ε) (hε : 0 ≤ ε) : ‖V.mkQL v‖ ≤ ε := by
  obtain ⟨u, hu, hclose⟩ := h
  have he : V.mkQL u = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hu
  have hh : ‖V.mkQL (v - u)‖ ≤ ‖v - u‖ := Submodule.Quotient.norm_mk_le V _
  rw [map_sub, he, sub_zero] at hh
  exact hh.trans ((pi_norm_le_iff_of_nonneg hε).mpr hclose)

theorem nearSpace_of_quotient {ι : Type*} [Fintype ι] (V : Submodule ℂ (ι → ℂ))
    {v : ι → ℂ} {ε : ℝ} (hε : 0 < ε) (h : ‖V.mkQL v‖ ≤ ε) : NearSpace V v (2 * ε) := by
  obtain ⟨w, hw, hn⟩ := Submodule.Quotient.norm_mk_lt (V.mkQL v) hε
  have hvw : v - w ∈ V := (Submodule.Quotient.eq V).mp hw.symm
  refine ⟨v - w, hvw, fun j => ?_⟩
  rw [Pi.sub_apply, sub_sub_cancel]
  exact (norm_le_pi_norm w j).trans (by linarith)

theorem jet_nearSpace {ι : Type*} [Fintype ι] {H : ℂ → ι → ℂ} (hH : Differentiable ℂ H)
    {V : Submodule ℂ (ι → ℂ)} {z : ℂ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hb : ∀ w : ℂ, ‖w - z‖ = r → NearSpace V (H w) ε) (n : ℕ) :
    NearSpace V (jet H n z) (2 * (ε / r ^ n)) := by
  let _ : IsClosed (V : Set (ι → ℂ)) := V.closed_of_finiteDimensional
  have h := jet_cauchy (V.mkQL.differentiable.comp hH) hr
    (fun w hw => (hb w hw).quotient hε.le) n
  rw [jet_linear V.mkQL hH] at h
  exact nearSpace_of_quotient V (by positivity) h


/- ## A determinant with rows close to one subspace -/

theorem prod_perturb {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {B ε : ℝ}
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hd : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * ε * B ^ s.card := by
  classical
  have hB0 : 0 ≤ B := by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_succ, pow_succ]
    have hprod : ‖∏ j ∈ s, g j‖ ≤ B ^ s.card := by
      rw [norm_prod]
      simpa only [Finset.prod_const] using
        (Finset.prod_le_prod₀ (s := s) (fun j _ => norm_nonneg (g j)) (fun j _ => hg j))
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * (∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) hB0)
      (mul_le_mul (hd i) hprod (norm_nonneg _) hε)).trans ?_
    have hle := le_mul_of_one_le_right (mul_nonneg hε (pow_nonneg hB0 s.card)) hB
    linarith

theorem det_perturb {ι : Type*} [Fintype ι] [DecidableEq ι] (A C : Matrix ι ι ℂ) {B ε : ℝ}
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ B) (hC : ∀ i j, ‖C i j‖ ≤ B)
    (hd : ∀ i j, ‖A i j - C i j‖ ≤ ε) :
    ‖A.det - C.det‖ ≤ (Fintype.card ι).factorial *
      ((Fintype.card ι : ℝ) * ε * B ^ Fintype.card ι) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have ht (σ : Equiv.Perm ι) :
      ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (∏ i, A (σ i) i) -
        ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (∏ i, C (σ i) i)‖ ≤
        (Fintype.card ι : ℝ) * ε * B ^ Fintype.card ι := by
    have hs : ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [← mul_sub, norm_mul, hs, one_mul]
    simpa only [Finset.card_univ] using prod_perturb Finset.univ
      (fun i => A (σ i) i) (fun i => C (σ i) i) hB hε
      (fun i => hA _ _) (fun i => hC _ _) (fun i => hd _ _)
  have h := Finset.sum_le_card_nsmul Finset.univ _ _ (fun σ _ => ht σ)
  simpa only [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] using h

theorem det_zero_of_rows_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Submodule ℂ (ι → ℂ)} (hV : Module.finrank ℂ V < Fintype.card ι)
    (A : Matrix ι ι ℂ) (hA : ∀ i, A.row i ∈ V) : A.det = 0 := by
  by_contra he
  have hli : LinearIndependent ℂ A.row := Matrix.linearIndependent_rows_of_det_ne_zero he
  have hs : Submodule.span ℂ (Set.range A.row) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hA i
  have hle := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hli] at hle
  exact hV.not_ge hle

theorem det_nearSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Submodule ℂ (ι → ℂ)} (hV : Module.finrank ℂ V < Fintype.card ι)
    (A : Matrix ι ι ℂ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε) (heB : ε ≤ B)
    (hA : ∀ i j, ‖A i j‖ ≤ B) (hne : ∀ i, NearSpace V (A.row i) ε) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial *
      ((Fintype.card ι : ℝ) * ε * (2 * B) ^ Fintype.card ι) := by
  unfold NearSpace at hne
  choose v hv hclose using hne
  let C : Matrix ι ι ℂ := Matrix.of v
  have hC (i j) : ‖C i j‖ ≤ 2 * B := by
    have he : ‖A i j - C i j‖ ≤ ε := hclose i j
    calc
      _ = ‖A i j - (A i j - C i j)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A i j‖ + ‖A i j - C i j‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hA i j]
  have hz := det_zero_of_rows_mem hV C hv
  have h := det_perturb A C (by linarith : 1 ≤ 2 * B) hε
    (fun i j => by linarith [hA i j]) hC hclose
  rwa [hz, sub_zero] at h


/- ## Rows of normalized derivatives -/

theorem differentiable_det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    (hA : ∀ i j, Differentiable ℂ (fun z => A z i j)) : Differentiable ℂ (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  refine Differentiable.fun_sum (fun σ _ => ?_)
  exact (Differentiable.fun_finsetProd (fun i _ => hA (σ i) i)).const_mul _

def jetRow {ι : Type*} [Fintype ι] (H : ℂ → ι → ℂ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ι → ℂ :=
  ∑ k ∈ Finset.range (n + 1), a (n - k) • jet H k z

def scaleSelect {ι κ : Type*} (e : κ → ι) (D : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun v j := D (e j) * v (e j)
  map_add' x y := by funext j; simp [mul_add]
  map_smul' r v := by funext j; simp [mul_left_comm]

def jetMatrix {ι κ : Type*} [Fintype ι] (H D : ℂ → ι → ℂ) (a : ℕ → ℂ)
    (n : κ → ℕ) (e : κ → ι) (z : ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun i => scaleSelect e (D z) (jetRow H a (n i) z)

theorem jetMatrix_apply {ι κ : Type*} [Fintype ι] (H D : ℂ → ι → ℂ) (a : ℕ → ℂ)
    (n : κ → ℕ) (e : κ → ι) (z : ℂ) (i j : κ) :
    jetMatrix H D a n e z i j = D z (e j) * jetRow H a (n i) z (e j) := rfl

theorem jetDet_entire {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H D : ℂ → ι → ℂ} (hH : Differentiable ℂ H) (hD : Differentiable ℂ D)
    (a : ℕ → ℂ) (n : κ → ℕ) (e : κ → ι) :
    Differentiable ℂ (fun z => (jetMatrix H D a n e z).det) := by
  apply differentiable_det
  intro i j
  have hj : Differentiable ℂ (jetRow H a (n i)) :=
    Differentiable.fun_sum fun k _ => (jet_entire hH k).const_smul (a (n i - k))
  exact (differentiable_pi.mp hD (e j)).mul (differentiable_pi.mp hj (e j))

theorem jetRow_zero {ι : Type*} [Fintype ι] {H : ℂ → ι → ℂ} (hH : Differentiable ℂ H)
    {a c : ℕ → ℂ} {f A : ℂ → ℂ} (ha : Expands a A) (hc : Expands c f)
    (u : ι → ℂ) (hfac : ∀ i z, H z i * A z = f (u i * z)) (n : ℕ) (i : ι) :
    jetRow H a n 0 i = c n * u i ^ n := by
  have h := (taylor_expands (differentiable_pi.mp hH i)).mul ha
  rw [funext (hfac i)] at h
  have he := congrFun (h.unique (hc.rotate (u i))) n
  refine Eq.trans ?_ he
  rw [jetRow, Finset.sum_apply, convolution]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Pi.smul_apply, jet_component hH, jet_zero, smul_eq_mul, mul_comm]

theorem jetRow_near {ι : Type*} [Fintype ι] {H : ℂ → ι → ℂ}
    {a : ℕ → ℂ} {z : ℂ} {V : Submodule ℂ (ι → ℂ)} {ε A : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A) {n K : ℕ} (hn : n ≤ K)
    (ha : ∀ j ≤ K, ‖a j‖ ≤ A)
    (hj : ∀ j ≤ K, NearSpace V (jet H j z) ε) :
    NearSpace V (jetRow H a n z) (((K : ℝ) + 1) * (A * ε)) := by
  classical
  have haux (j : ℕ) (h : j ∈ Finset.range (n + 1)) :
      ∃ v ∈ V, ∀ i, ‖jet H j z i - v i‖ ≤ ε :=
    hj j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp h)).trans hn)
  choose! v hv hclose using haux
  refine ⟨∑ j ∈ Finset.range (n + 1), a (n - j) • v j,
    Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (hv j hj)), ?_⟩
  intro i
  rw [jetRow, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (A * ε) ?_).trans ?_
  · intro j h
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
    exact mul_le_mul (ha _ ((Nat.sub_le n j).trans hn)) (hclose j h i) (norm_nonneg _) hA
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) (mul_nonneg hA hε)

theorem near_scaleSelect {ι κ : Type*} {V : Submodule ℂ (ι → ℂ)}
    {v D : ι → ℂ} {ε B : ℝ} (h : NearSpace V v ε) (e : κ → ι)
    (hB : 0 ≤ B) (hD : ∀ i, ‖D i‖ ≤ B) :
    NearSpace (V.map (scaleSelect e D)) (scaleSelect e D v) (B * ε) := by
  obtain ⟨u, hu, hclose⟩ := h
  refine ⟨scaleSelect e D u, ⟨u, hu, rfl⟩, ?_⟩
  intro j
  change ‖D (e j) * v (e j) - D (e j) * u (e j)‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hD _) (hclose _) (norm_nonneg _) hB


theorem jetRow_bound {ι : Type*} [Fintype ι] {H : ℂ → ι → ℂ} {a : ℕ → ℂ}
    {z D : ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {n K : ℕ} (hn : n ≤ K)
    (ha : ∀ j ≤ K, ‖a j‖ ≤ A) (i : ι) (hj : ∀ j ≤ K, ‖D * jet H j z i‖ ≤ B) :
    ‖D * jetRow H a n z i‖ ≤ ((K : ℝ) + 1) * (A * B) := by
  rw [jetRow, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (A * B) ?_).trans ?_
  · intro j h
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, norm_mul]
    exact mul_le_mul (ha _ ((Nat.sub_le n j).trans hn)) (hj _ (hjn.trans hn)) (norm_nonneg _) hA
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) (mul_nonneg hA hB)

theorem scaled_jet_bound {ι : Type*} [Fintype ι] {H : ℂ → ι → ℂ}
    (hH : Differentiable ℂ H) {z D : ℂ} (i : ι) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k K : ℕ} (hk : k ≤ K)
    (hbound : ∀ w : ℂ, ‖w - z‖ = δ → ‖D * H w i‖ ≤ B) :
    ‖D * jet H k z i‖ ≤ B / δ ^ K := by
  let M : ℂ →L[ℂ] ℂ := D • ContinuousLinearMap.id ℂ ℂ
  have h := differentiable_pi.mp hH i
  have hdiff := M.differentiable.comp h
  have hc := jet_cauchy hdiff hδ hbound k
  rw [jet_linear M h] at hc
  rw [jet_component hH]
  exact hc.trans (div_le_div_of_nonneg_left hB (by positivity)
    (pow_le_pow_of_le_one hδ.le hδ1 hk))

theorem jetRow_near_disk {ι : Type*} [Fintype ι] {H : ℂ → ι → ℂ} (hH : Differentiable ℂ H)
    {a : ℕ → ℂ} {z : ℂ} {V : Submodule ℂ (ι → ℂ)} {ε A δ : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n K : ℕ} (hn : n ≤ K)
    (ha : ∀ j ≤ K, ‖a j‖ ≤ A)
    (hnear : ∀ w : ℂ, ‖w - z‖ = δ → NearSpace V (H w) ε) :
    NearSpace V (jetRow H a n z) (((K : ℝ) + 1) * (A * (2 * (ε / δ ^ K)))) := by
  refine jetRow_near (by positivity) hA hn ha ?_
  intro j hj
  refine (jet_nearSpace hH hδ hε hnear j).mono ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε.le (by positivity)
    (pow_le_pow_of_le_one hδ.le hδ1 hj)) (by norm_num)


theorem scaled_minor_lower {m h : ℕ} (hh : 0 < h) (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ i j, M i j ^ h = 1) (hne : M.det ≠ 0)
    (v : Fin m → ℂ) {b : ℝ} (hb : 0 ≤ b) (hv : ∀ i, b ≤ ‖v i‖) :
    b ^ m ≤ ‖(Matrix.of fun i j => v i * M i j).det‖ * (m.factorial : ℝ) ^ h := by
  rw [Matrix.det_mul_column, norm_mul, norm_prod, mul_assoc]
  have ht := root_minor_bound hh M hM hne
  rw [Fintype.card_fin] at ht
  have hp : b ^ m ≤ ∏ i, ‖v i‖ := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hb) (fun i _ => hv i)
  exact hp.trans (le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) ht)

theorem jetDet_lower {I : Finset ℂ} {S : Finset ℕ} {h m : ℕ}
    (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1)
    {c a : ℕ → ℂ} {H D : ℂ → I → ℂ} {A f : ℂ → ℂ} (hH : Differentiable ℂ H)
    (ha : Expands a A) (hc : Expands c f) (hD : ∀ i, D 0 i = 1)
    {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hsize : ∀ j ∈ S, b ≤ ‖c j‖ * r ^ j)
    (hfac : ∀ i : I, ∀ z : ℂ, H z i * A z = f ((r * i.val) * z))
    (n : Fin m → S) (e : Fin m → I) (hne : ((fourier I S).submatrix n e).det ≠ 0) :
    b ^ m ≤ ‖(jetMatrix H D a (fun i => (n i).val) e 0).det‖ * (m.factorial : ℝ) ^ h := by
  let M := (fourier I S).submatrix n e
  let v := fun i => c (n i).val * (r : ℂ) ^ (n i).val
  have hM (i j) : M i j ^ h = 1 := by
    change ((e j).val ^ (n i).val) ^ h = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hI _ (e j).property, one_pow]
  have hv (i) : b ≤ ‖v i‖ := by
    dsimp only [v]
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr]
    exact hsize _ (n i).property
  have he : jetMatrix H D a (fun i => (n i).val) e 0 = Matrix.of (fun i j => v i * M i j) := by
    ext i j
    rw [jetMatrix_apply, hD, one_mul,
      jetRow_zero hH ha hc (fun i : I => (r : ℂ) * i.val) hfac]
    change c _ * ((r : ℂ) * (e j).val) ^ (n i).val =
      (c _ * (r : ℂ) ^ (n i).val) * (e j).val ^ (n i).val
    rw [mul_pow, mul_assoc]
  rw [he]
  exact scaled_minor_lower hh M hM hne v hb hv

theorem jetMatrix_bound {I : Finset ℂ} {m K : ℕ} {H D : ℂ → I → ℂ}
    (hH : Differentiable ℂ H) {z : ℂ} {a : ℕ → ℂ} {A B δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha : ∀ j ≤ K, ‖a j‖ ≤ A)
    (hlocal : ∀ i : I, ∀ w : ℂ, ‖w - z‖ = δ → ‖D z i * H w i‖ ≤ B)
    {n : Fin m → ℕ} (hn : ∀ i, n i ≤ K) (e : Fin m → I) (i j : Fin m) :
    ‖jetMatrix H D a n e z i j‖ ≤ ((K : ℝ) + 1) * (A * (B / δ ^ K)) := by
  rw [jetMatrix_apply]
  refine jetRow_bound hA (by positivity) (hn i) ha _ ?_
  exact fun k hk => scaled_jet_bound hH _ hB hδ hδ1 hk (hlocal _)

theorem jetDet_near_bound {I : Finset ℂ} {m K : ℕ} {H D : ℂ → I → ℂ}
    (hH : Differentiable ℂ H) {z : ℂ} {a : ℕ → ℂ} {A C δ ε B E : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (ha : ∀ j ≤ K, ‖a j‖ ≤ A)
    {V : Submodule ℂ (I → ℂ)} (hV : Module.finrank ℂ V < m)
    (hnear : ∀ w : ℂ, ‖w - z‖ = δ → NearSpace V (H w) ε)
    (hD : ∀ i, ‖D z i‖ ≤ C) {n : Fin m → ℕ} (hn : ∀ i, n i ≤ K) (e : Fin m → I)
    (hB : 1 ≤ B) (hE : 0 ≤ E) (hEB : E ≤ B)
    (hcost : C * (((K : ℝ) + 1) * (A * (2 * (ε / δ ^ K)))) ≤ E)
    (hglobal : ∀ i j, ‖jetMatrix H D a n e z i j‖ ≤ B) :
    ‖(jetMatrix H D a n e z).det‖ ≤ m.factorial * ((m : ℝ) * E * (2 * B) ^ m) := by
  let W := V.map (scaleSelect e (D z))
  have hdim : Module.finrank ℂ W < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Submodule.finrank_map_le _ _) hV
  have hclose (i) : NearSpace W ((jetMatrix H D a n e z).row i) E := by
    exact (near_scaleSelect (jetRow_near_disk hH hε hA hδ hδ1 (hn i) ha hnear) e hC hD).mono hcost
  simpa only [Fintype.card_fin] using det_nearSpace hdim _ hB hE hEB hglobal hclose


/-- Numerical conditions for the derivative determinant argument.
Here δ is the Cauchy radius, s the small circle radius, R the
outer circle radius, and t the distance of the small centre from zero. -/
structure JetBounds (M h K p : ℕ) (R s t δ A B₀ C ε B E b : ℝ) : Prop where
  outer : 0 < R
  small : 0 < s
  inner : s < t
  contained : t + s ≤ R
  cauchy : 0 < δ
  short : δ ≤ 1
  tiny : δ ≤ s
  common : 0 ≤ A
  localBound : 0 ≤ B₀
  scale : 0 ≤ C
  error : 0 < ε
  bound : 1 ≤ B
  near : 0 ≤ E
  near_le : E ≤ B
  weight : 0 ≤ b
  entry : ((K : ℝ) + 1) * (A * (B₀ / δ ^ K)) ≤ B
  correction : C * (((K : ℝ) + 1) * (A * (2 * (ε / δ ^ K)))) ≤ E
  propagation : ∀ m : ℕ, m ≤ M →
    (m.factorial : ℝ) * (m * E * (2 * B) ^ m) * (2 * R / s) ^ p ≤ m.factorial * B ^ m
  contradiction : ∀ m : ℕ, m ≤ M →
    (m.factorial : ℝ) * B ^ m * (m.factorial : ℝ) ^ h < b ^ m * (R / t) ^ p

theorem jetDet_upper {I : Finset ℂ} {h m K p : ℕ} {R s δ A B₀ C ε B E b : ℝ} {z₀ : ℂ}
    (bounds : JetBounds I.card h K p R s ‖z₀‖ δ A B₀ C ε B E b)
    (hm : m ≤ I.card) {H D : ℂ → I → ℂ} (hH : Differentiable ℂ H) (hD : Differentiable ℂ D)
    {a : ℕ → ℂ} (ha : ∀ j ≤ K, ‖a j‖ ≤ A)
    {V : Submodule ℂ (I → ℂ)} (hV : Module.finrank ℂ V < m)
    (hlocal : ∀ z : ℂ, ‖z‖ ≤ R → ∀ i : I, ∀ w : ℂ, ‖w - z‖ = δ → ‖D z i * H w i‖ ≤ B₀)
    (hnear : ∀ w : ℂ, ‖w - z₀‖ ≤ 2 * s → NearSpace V (H w) ε)
    (hscale : ∀ z : ℂ, ‖z - z₀‖ = s → ∀ i, ‖D z i‖ ≤ C)
    {n : Fin m → ℕ} (hn : ∀ i, n i ≤ K) (e : Fin m → I) :
    ‖(jetMatrix H D a n e 0).det‖ * (R / ‖z₀‖) ^ p ≤ m.factorial * B ^ m := by
  have hentry (z : ℂ) (hz : ‖z‖ ≤ R) (i j) : ‖jetMatrix H D a n e z i j‖ ≤ B :=
    (jetMatrix_bound hH bounds.common bounds.localBound bounds.cauchy bounds.short ha
      (hlocal z hz) hn e i j).trans bounds.entry
  have houter (z : ℂ) (hz : ‖z‖ = R) :
      ‖(jetMatrix H D a n e z).det‖ ≤ m.factorial * B ^ m := by
    simpa only [Fintype.card_fin] using det_norm_bound _ (hentry z hz.le)
  have hinner (z : ℂ) (hz : ‖z - z₀‖ = s) :
      ‖(jetMatrix H D a n e z).det‖ ≤ m.factorial * ((m : ℝ) * E * (2 * B) ^ m) := by
    have hzR : ‖z‖ ≤ R := by
      have hzt := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at hzt
      linarith [bounds.contained]
    have hsmall (w : ℂ) (hw : ‖w - z‖ = δ) : NearSpace V (H w) ε := by
      apply hnear
      have ht := norm_add_le (w - z) (z - z₀)
      rw [sub_add_sub_cancel] at ht
      linarith [bounds.tiny]
    exact jetDet_near_bound hH bounds.common bounds.scale bounds.cauchy bounds.short bounds.error
      ha hV hsmall (hscale z hz) hn e bounds.bound bounds.near bounds.near_le
      bounds.correction (hentry z hzR)
  exact propagate_disk (jetDet_entire hH hD a n e) bounds.outer bounds.small
    (by linarith [bounds.contained, bounds.small]) bounds.inner
    houter hinner p (bounds.propagation m hm)

/-- Small values modulo a fixed space on a small disk force an exact
rank bound on the selected Fourier rows. -/
theorem jet_rank {I : Finset ℂ} {S : Finset ℕ} {h K p : ℕ} {R s δ A B₀ C ε B E b r : ℝ}
    {z₀ : ℂ} (bounds : JetBounds I.card h K p R s ‖z₀‖ δ A B₀ C ε B E b)
    (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1) (hr : 0 ≤ r) (hS : ∀ j ∈ S, j ≤ K)
    {c a : ℕ → ℂ} {H D : ℂ → I → ℂ} {F G : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hD : Differentiable ℂ D) (hd0 : ∀ i, D 0 i = 1)
    (ha : Expands a G) (hc : Expands c F) (haA : ∀ j ≤ K, ‖a j‖ ≤ A)
    (hsize : ∀ j ∈ S, b ≤ ‖c j‖ * r ^ j)
    (hfac : ∀ i : I, ∀ z : ℂ, H z i * G z = F ((r * i.val) * z))
    (hlocal : ∀ z : ℂ, ‖z‖ ≤ R → ∀ i : I, ∀ w : ℂ, ‖w - z‖ = δ → ‖D z i * H w i‖ ≤ B₀)
    {V : Submodule ℂ (I → ℂ)}
    (hnear : ∀ w : ℂ, ‖w - z₀‖ ≤ 2 * s → NearSpace V (H w) ε)
    (hscale : ∀ z : ℂ, ‖z - z₀‖ = s → ∀ i, ‖D z i‖ ≤ C) :
    rotRank I S ≤ Module.finrank ℂ V := by
  by_contra! hV
  let m := rotRank I S
  have hm : m ≤ I.card := (fourier I S).rank_le_card_width.trans_eq (Fintype.card_coe _)
  obtain ⟨n, e, hne⟩ := rank_minor (fourier I S) (le_refl m)
  have hlow := jetDet_lower hh hI hH ha hc hd0 hr bounds.weight hsize hfac n e hne
  have hu := jetDet_upper bounds hm hH hD haA hV hlocal hnear hscale
    (n := fun i => (n i).val) (fun i => hS _ (n i).property) e
  apply (bounds.contradiction m hm).not_ge
  refine (mul_le_mul_of_nonneg_right hlow
    (pow_nonneg (div_nonneg bounds.outer.le (norm_nonneg _)) p)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hu (by positivity)


/- ## Logarithmic form of the determinant conditions -/

theorem factorial_exp_bound (m : ℕ) : (m.factorial : ℝ) ≤ Real.exp ((m : ℝ) ^ 2) := by
  have h : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp m]
  calc
    _ ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    _ ≤ Real.exp m ^ m := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [← Real.exp_nat_mul, sq]

theorem propagation_cost {m M p : ℕ} {L F B W : ℝ} (hm : m ≤ M) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hL : W ≤ Real.exp L) (hcost : 2 * (M : ℝ) + F + p * L ≤ 0) :
    (m.factorial : ℝ) * (m * Real.exp F * (2 * B) ^ m) * W ^ p ≤ m.factorial * B ^ m := by
  have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm
  have h₁ : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp m]
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h : (m : ℝ) * Real.exp F * 2 ^ m * W ^ p ≤ 1 := by
    calc
      _ ≤ Real.exp m * Real.exp F * Real.exp 1 ^ m * Real.exp L ^ p := by gcongr
      _ = Real.exp ((m : ℝ) + F + m * 1 + p * L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ = ((m.factorial : ℝ) * B ^ m) * ((m : ℝ) * Real.exp F * 2 ^ m * W ^ p) := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

theorem determinant_cost {m M p h : ℕ} {b W D L : ℝ} (hm : m ≤ M)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hL : Real.exp L ≤ W)
    (hcost : (M : ℝ) ^ 2 + M * b + h * (M : ℝ) ^ 2 + M * D < p * L) :
    (m.factorial : ℝ) * Real.exp b ^ m * (m.factorial : ℝ) ^ h <
      Real.exp (-D) ^ m * W ^ p := by
  have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm
  have hfac := factorial_exp_bound m
  have hsq : (m : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
  have hcmp : (m : ℝ) ^ 2 + m * b + h * (m : ℝ) ^ 2 < (m : ℝ) * (-D) + p * L := by
    linarith [mul_le_mul_of_nonneg_right hm' hb, mul_le_mul_of_nonneg_right hm' hD,
      mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (h : ℝ))]
  calc
    _ ≤ Real.exp ((m : ℝ) ^ 2) * Real.exp b ^ m * Real.exp ((m : ℝ) ^ 2) ^ h := by gcongr
    _ = Real.exp ((m : ℝ) ^ 2 + m * b + h * (m : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    _ < Real.exp ((m : ℝ) * (-D) + p * L) := Real.exp_lt_exp.mpr hcmp
    _ = Real.exp (-D) ^ m * Real.exp L ^ p := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hL _) (by positivity)

theorem jet_bounds_of_logs {M h K p : ℕ} {R s t τ α β γ μ J D b F l L : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hst : s < t) (htR : t + s ≤ R)
    (hτ : 0 ≤ τ) (hδ : Real.exp (-τ) ≤ s)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hF : F ≤ b)
    (hentry : (K : ℝ) + (α + (β + K * τ)) ≤ b)
    (hcor : γ - μ + ((K : ℝ) + (α + (1 + (μ - J + K * τ)))) ≤ F)
    (hL : 2 * R / s ≤ Real.exp L) (hl : Real.exp l ≤ R / t)
    (hprop : 2 * (M : ℝ) + F + p * L ≤ 0)
    (hdet : (M : ℝ) ^ 2 + M * b + h * (M : ℝ) ^ 2 + M * D < p * l) :
    JetBounds M h K p R s t (Real.exp (-τ)) (Real.exp α) (Real.exp β) (Real.exp (γ - μ))
      (Real.exp (μ - J)) (Real.exp b) (Real.exp F) (Real.exp (-D)) := by
  refine ⟨hR, hs, hst, htR, Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith), hδ,
    (Real.exp_pos _).le, (Real.exp_pos _).le, (Real.exp_pos _).le, Real.exp_pos _,
    Real.one_le_exp hb, (Real.exp_pos _).le, Real.exp_le_exp.mpr hF, (Real.exp_pos _).le,
    ?_, ?_, ?_, ?_⟩
  · have h₁ := Real.add_one_le_exp (K : ℝ)
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h₁ := Real.add_one_le_exp (K : ℝ)
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ Real.exp (γ - μ) * (Real.exp K * (Real.exp α *
          (Real.exp 1 * (Real.exp (μ - J) / Real.exp (-τ) ^ K)))) := by gcongr
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, Real.exp_le_exp]
        linarith
  · exact fun _ hm => propagation_cost hm (Real.exp_pos _).le (by positivity) hL hprop
  · exact fun _ hm => determinant_cost hm hb hD hl hdet


/- ## Applying the derivative determinant bound to rotations -/

def phase (g u : ℂ → ℂ) (r : ℝ) (i z : ℂ) := g (((r : ℂ) * i) * z) - u z

def normalizedValues (P : Polynomial ℂ) (g u : ℂ → ℂ) (r : ℝ) (I : Finset ℂ)
    (z : ℂ) (i : I) := P.eval (((r : ℂ) * i.val) * z) * Complex.exp (phase g u r i.val z)

def inversePhase (g u : ℂ → ℂ) (r : ℝ) (I : Finset ℂ) (z : ℂ) (i : I) :=
  Complex.exp (-phase g u r i.val z)

theorem normalized_factor (P : Polynomial ℂ) (g u : ℂ → ℂ) (r : ℝ) (I : Finset ℂ)
    (i : I) (z : ℂ) :
    normalizedValues P g u r I z i * Complex.exp (u z) = productExp P g (((r : ℂ) * i.val) * z) := by
  rw [normalizedValues, productExp, mul_assoc, ← Complex.exp_add, phase, sub_add_cancel]

theorem phase_entire {g u : ℂ → ℂ} (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    (r : ℝ) (i : ℂ) : Differentiable ℂ (phase g u r i) :=
  (hg.comp (differentiable_id.const_mul ((r : ℂ) * i))).sub hu

theorem normalized_entire (P : Polynomial ℂ) {g u : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hu : Differentiable ℂ u) (r : ℝ) (I : Finset ℂ) :
    Differentiable ℂ (normalizedValues P g u r I) := by
  apply differentiable_pi.mpr
  intro i
  exact ((poly_expands P).entire.comp (differentiable_id.const_mul ((r : ℂ) * i.val))).mul
    (phase_entire hg hu r i.val).cexp

theorem inversePhase_entire {g u : ℂ → ℂ} (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    (r : ℝ) (I : Finset ℂ) : Differentiable ℂ (inversePhase g u r I) :=
  differentiable_pi.mpr fun i => (phase_entire hg hu r i.val).neg.cexp

theorem inversePhase_bound {g u : ℂ → ℂ} {r μ : ℝ} {I : Finset ℂ} {z : ℂ} {i : I}
    (h : μ - 1 ≤ (phase g u r i.val z).re) :
    ‖inversePhase g u r I z i‖ ≤ Real.exp (1 - μ) := by
  rw [inversePhase, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
  linarith

theorem phase_product_bound {P : Polynomial ℂ} {g u : ℂ → ℂ} {r β : ℝ} {I : Finset ℂ}
    {z w : ℂ} {i : I}
    (hP : ‖P.eval (((r : ℂ) * i.val) * w)‖ ≤ Real.exp β)
    (hvar : ‖phase g u r i.val w - phase g u r i.val z‖ ≤ 1) :
    ‖inversePhase g u r I z i * normalizedValues P g u r I w i‖ ≤ Real.exp (β + 1) := by
  have he : (phase g u r i.val w - phase g u r i.val z).re ≤ 1 :=
    (Complex.re_le_norm _).trans hvar
  rw [inversePhase, normalizedValues, mul_left_comm, ← Complex.exp_add,
    show -phase g u r i.val z + phase g u r i.val w =
      phase g u r i.val w - phase g u r i.val z by abel, norm_mul, Complex.norm_exp, Real.exp_add]
  exact mul_le_mul hP (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (Real.exp_pos _).le

theorem common_exp_coeff {u : ℂ → ℂ} (hu : Differentiable ℂ u) (hu0 : u 0 = 0)
    {L : ℝ} (hL : 1 ≤ L) (hM : maxMod u 1 ≤ Real.exp (2 * L)) {K j : ℕ}
    (hj : j ≤ K) : ‖taylorCoeff (fun z => Complex.exp (u z)) j‖ ≤ Real.exp (K * (3 * L)) := by
  have hb := exp_coeff_bound (taylor_expands hu) (taylor_expands hu.cexp) hu0
    (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1)
    (fun n => (coeff_le_maxMod hu zero_lt_one n).trans hM) j
  rw [one_pow, mul_one] at hb
  refine hb.trans ((pow_le_pow_left₀ (by positivity) (exp_base hL) _).trans ?_)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by linarith)

theorem active_weight_lower {c : ℕ → ℂ} {r R L X : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hRr : R ≤ r * Real.exp L) {j : ℕ} (hj : j ∈ active c R X) :
    Real.exp (-(X * (1 + L))) ≤ ‖c j‖ * r ^ j := by
  obtain ⟨hjX, hc⟩ := mem_active.mp hj
  apply le_of_mul_le_mul_right _ (Real.exp_pos (X * L))
  calc
    _ = Real.exp (-X) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ ‖c j‖ * R ^ j := hc
    _ ≤ ‖c j‖ * (r * Real.exp L) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRr _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hjX hL)) (by positivity)


theorem disk_lipschitz {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R Δ M : ℝ}
    (hΔ : 0 < Δ) (hM : maxMod f (R + Δ) ≤ M)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖f w - f z‖ ≤ M / Δ * ‖w - z‖ := by
  have hd (x : ℂ) (hx : x ∈ Metric.closedBall (0 : ℂ) R) : ‖deriv f x‖ ≤ M / Δ := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hΔ hf.diffContOnCl
    intro y hy
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    exact (norm_le_maxMod hf.continuous
      (show ‖y‖ ≤ R + Δ by linarith [mem_closedBall_zero_iff.mp hx, norm_le_norm_sub_add y x])).trans hM
  exact (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) hd (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_zero_iff.mpr hw)

theorem local_variation {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R δ Δ M : ℝ}
    (hδ : 0 ≤ δ) (hΔ : 0 < Δ) (hM : maxMod f (R + δ + Δ) ≤ M) (hcost : M / Δ * δ ≤ 1)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w - z‖ = δ) : ‖f w - f z‖ ≤ 1 := by
  have hw' : ‖w‖ ≤ R + δ := by linarith [norm_le_norm_sub_add w z]
  have h := disk_lipschitz hf hΔ hM (hz.trans (le_add_of_nonneg_right hδ)) hw'
  rw [hw] at h
  exact h.trans hcost

theorem rotated_jet_rank {P : Polynomial ℂ} {g u : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 = 0) (hu : Differentiable ℂ u) (hu0 : u 0 = 0)
    {h p : ℕ} (hh : 0 < h) {I : Finset ℂ} (hI : ∀ z ∈ I, z ^ h = 1)
    {R s δ Δ M r r₀ L X β μ J b E : ℝ} {z₀ : ℂ} (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀)
    (hL : 1 ≤ L) (hrL : r₀ ≤ r * Real.exp L)
    (bounds : JetBounds I.card h ⌊X⌋₊ p R s ‖z₀‖ δ
      (Real.exp ((⌊X⌋₊ : ℝ) * (3 * L))) (Real.exp (β + 1))
      (Real.exp (1 - μ)) (Real.exp (μ - J)) b E (Real.exp (-(X * (1 + L)))))
    (hΔ : 0 < Δ) (hcost : M / Δ * δ ≤ 1)
    (hP : ∀ w : ℂ, ‖w‖ ≤ r * (R + δ) → ‖P.eval w‖ ≤ Real.exp β)
    (hM : ∀ i ∈ I, maxMod (phase g u r i) (R + δ + Δ) ≤ M)
    (huM : maxMod u 1 ≤ Real.exp (2 * L))
    (hmin : ∀ z : ℂ, ‖z - z₀‖ = s → ∀ i ∈ I, μ - 1 ≤ (phase g u r i z).re)
    {V : Submodule ℂ (I → ℂ)}
    (hnear : ∀ w : ℂ, ‖w - z₀‖ ≤ 2 * s →
      NearSpace V (normalizedValues P g u r I w) (Real.exp (μ - J))) :
    rotRank I (active (taylorCoeff (productExp P g)) r₀ X) ≤ Module.finrank ℂ V := by
  have hD : ∀ i, inversePhase g u r I 0 i = 1 := by
    intro i
    simp [inversePhase, phase, hg0, hu0]
  refine jet_rank bounds hh hI hr (fun j hj => Nat.le_floor (mem_active.mp hj).1)
    (normalized_entire P hg hu r I) (inversePhase_entire hg hu r I) hD
    (taylor_expands hu.cexp) (taylor_expands (product_entire P hg))
    (fun _ hj => common_exp_coeff hu hu0 hL huM hj)
    (fun _ hj => active_weight_lower hr hr₀ (by linarith) hrL hj)
    (normalized_factor P g u r I) ?_ hnear ?_
  · intro z hz i w hw
    apply phase_product_bound
    · apply hP
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr,
        Complex.norm_eq_one_of_pow_eq_one (hI i.val i.property) hh.ne', mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_le_norm_sub_add w z]) hr
    · exact local_variation (phase_entire hg hu _ _) bounds.cauchy.le hΔ
        (hM _ i.property) hcost hz hw
  · exact fun z hz i => inversePhase_bound (hmin z hz _ i.property)


/- ## Two ways to obtain the local approximation -/

theorem projected_value_near {ω : ℂ} {h : ℕ} (hh : 0 < h) (hω : IsPrimitiveRoot ω h)
    {I : Finset ℂ} (hi : I ⊆ rotations ω h) (B : Finset ℕ)
    {c : ℕ → ℂ} {f : ℂ → ℂ} (hc : Expands c f) (z : ℂ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hproj : ∀ l ∈ Finset.range h \ B, ‖frequencyPart c h l z‖ ≤ ε)
    (hsmall : ∀ u ∈ rotations ω h, u ∉ I → ‖f (u * z)‖ ≤ δ) :
    NearSpace (annihilatorSpace I B h) (fun i : I => f (i.val * z))
      (solveCost h * (h * ε + h * δ)) := by
  classical
  let S := Finset.range h \ B
  let M := fourier I S
  have hm (l : S) (i : I) : M l i ^ h = 1 := by
    change (i.val ^ l.val) ^ h = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, rotations_pow hω (hi i.property), one_pow]
  have hr : M.rank ≤ h := by
    refine M.rank_le_card_width.trans ?_
    rw [Fintype.card_coe]
    exact (Finset.card_le_card hi).trans_eq (rotations_card hω)
  refine kernel_correction hh M hm hr _ (by positivity) ?_
  intro l
  let F := fun u : ℂ => u ^ l.val * f (u * z)
  have hfull : ‖∑ u ∈ rotations ω h, F u‖ ≤ (h : ℝ) * ε := by
    dsimp only [F]
    rw [frequency_sum hc hω, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hproj _ l.property) (by positivity)
  have hrem : ‖∑ u ∈ rotations ω h \ I, F u‖ ≤ (h : ℝ) * δ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ δ ?_).trans ?_
    · intro u hu
      obtain ⟨hu', hnu⟩ := Finset.mem_sdiff.mp hu
      dsimp only [F]
      rw [norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one (rotations_pow hω hu') hh.ne',
        one_pow, one_mul]
      exact hsmall _ hu' hnu
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_le_card Finset.sdiff_subset).trans_eq (rotations_card hω))) hδ
  change ‖∑ i : I, F i.val‖ ≤ _
  rw [Finset.sum_coe_sort]
  have he : ∑ u ∈ I, F u = (∑ u ∈ rotations ω h, F u) - ∑ u ∈ rotations ω h \ I, F u := by
    rw [Finset.sum_sdiff_eq_sub hi, sub_sub_cancel]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hfull hrem)

theorem support_near {I J : Finset ℂ} (hJ : J ⊆ I) {S : Finset ℕ}
    {h : ℕ} (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1) (hcard : I.card ≤ h)
    {v : I → ℂ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hv : NearSpace (rowSpace I S) v ε) (hb : ∀ z : I, z.val ∉ J → ‖v z‖ ≤ δ) :
    NearSpace (supportedRows hJ S) (project hJ v) (ε + solveCost h * (ε + δ)) := by
  obtain ⟨u, hu, hclose⟩ := hv
  have hsmall (z : I) (hz : z.val ∉ J) : ‖u z‖ ≤ ε + δ := by
    have hc := hclose z
    rw [norm_sub_rev] at hc
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hc (hb _ hz))
  obtain ⟨w, hw, hcost⟩ := correct_row_projection hJ S hh hI hcard hu (by positivity) hsmall
  refine ⟨w, hw, ?_⟩
  intro j
  have hd : ‖project hJ v j - project hJ u j‖ ≤ ε := hclose ⟨j.val, hJ j.property⟩
  have ht := norm_add_le (project hJ v j - project hJ u j) (project hJ u j - w j)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add hd (hcost j))

theorem zero_common_near {ω : ℂ} {h : ℕ} (hh : 0 < h) (hω : IsPrimitiveRoot ω h)
    {I : Finset ℂ} (hi : I ⊆ rotations ω h) (B : Finset ℕ)
    {P : Polynomial ℂ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {z : ℂ} {r ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hproj : ∀ l ∈ Finset.range h \ B,
      ‖frequencyPart (taylorCoeff (productExp P g)) h l (r * z)‖ ≤ ε)
    (hsmall : ∀ u ∈ rotations ω h, u ∉ I → ‖productExp P g (u * (r * z))‖ ≤ δ) :
    NearSpace (annihilatorSpace I B h) (normalizedValues P g 0 r I z)
      (solveCost h * (h * ε + h * δ)) := by
  have he : normalizedValues P g 0 r I z = fun i : I => productExp P g (i.val * (r * z)) := by
    funext i
    simp only [normalizedValues, phase, Pi.zero_apply, sub_zero, productExp,
      mul_assoc, mul_left_comm]
  rw [he]
  exact projected_value_near hh hω hi B (taylor_expands (product_entire P hg)) _
    hε hδ hproj hsmall


/- ## Truncation after removal of a common exponential -/

theorem taylor_tail {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hc : ∀ j, ‖taylorCoeff f j‖ ≤ C * q ^ j)
    (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z - ∑ j ∈ Finset.range N, taylorCoeff f j * z ^ j‖ ≤ C * q ^ N * (1 - q)⁻¹ := by
  have h := (hasSum_nat_add_iff' N).mpr (taylor_expands hf z)
  refine h.norm_le_of_bounded ((hasSum_geometric_of_lt_one hq hq1).mul_left (C * q ^ N)) ?_
  intro j
  rw [norm_mul, norm_pow, mul_assoc, ← pow_add, Nat.add_comm N j]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (hc _)

theorem NearSpace.sum {ι κ : Type*} {V : Submodule ℂ (ι → ℂ)} {s : Finset κ}
    {v : κ → ι → ℂ} {ε : ℝ} (h : ∀ k ∈ s, NearSpace V (v k) ε) :
    NearSpace V (∑ k ∈ s, v k) (s.card * ε) := by
  classical
  unfold NearSpace at h
  choose! u hu hc using h
  refine ⟨∑ k ∈ s, u k, Submodule.sum_mem _ hu, ?_⟩
  intro i
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using
    Finset.sum_le_card_nsmul s _ ε (fun k hk => hc k hk i)

theorem NearSpace.smul_unit {ι : Type*} {V : Submodule ℂ (ι → ℂ)}
    {v : ι → ℂ} {ε : ℝ} (h : NearSpace V v ε) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    NearSpace V (c • v) ε := by
  obtain ⟨u, hu, hclose⟩ := h
  refine ⟨c • u, V.smul_mem _ hu, fun i => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hclose i)

theorem NearSpace.perturb {ι : Type*} {V : Submodule ℂ (ι → ℂ)}
    {v w : ι → ℂ} {ε δ : ℝ} (h : NearSpace V v ε) (hc : ∀ i, ‖w i - v i‖ ≤ δ) :
    NearSpace V w (δ + ε) := by
  obtain ⟨u, hu, hclose⟩ := h
  refine ⟨u, hu, fun i => ?_⟩
  have ht := norm_add_le (w i - v i) (v i - u i)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add (hc i) (hclose i))

theorem rotated_term_near {I : Finset ℂ} (hI : ∀ i ∈ I, ‖i‖ = 1) {c : ℕ → ℂ}
    {r R X A : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) {k : ℕ} (hk : (k : ℝ) ≤ X)
    {a : ℂ} (ha : ‖a‖ ≤ A) :
    NearSpace (rowSpace I (active c R X))
      (fun i : I => c k * ((r : ℂ) * i.val) ^ k * a) (Real.exp (-X) * A) := by
  by_cases h : k ∈ active c R X
  · let j : active c R X := ⟨k, h⟩
    let u := (c k * (r : ℂ) ^ k * a) • (fourier I (active c R X)).row j
    have hu : u ∈ rowSpace I (active c R X) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    refine ⟨u, hu, ?_⟩
    intro i
    have he : c k * ((r : ℂ) * i.val) ^ k * a = u i := by
      change _ = c k * (r : ℂ) ^ k * a * i.val ^ k
      rw [mul_pow]
      ring
    simp only [he, sub_self, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans ha)
  · have hsmall : ‖c k‖ * R ^ k < Real.exp (-X) :=
      lt_of_not_ge (fun hl => h (mem_active.mpr ⟨hk, hl⟩))
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro i
    rw [Pi.zero_apply, sub_zero, norm_mul, norm_mul, norm_pow, norm_mul, hI _ i.property,
      mul_one, Complex.norm_of_nonneg hr]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrR _)
      (norm_nonneg _)).trans hsmall.le) ha (norm_nonneg _) (Real.exp_pos _).le

theorem normalized_coeff {P : Polynomial ℂ} {g u : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hu : Differentiable ℂ u) {r : ℝ}
    {I : Finset ℂ} (i : I) (n : ℕ) :
    taylorCoeff (fun z => normalizedValues P g u r I z i) n =
      ∑ j ∈ Finset.range (n + 1), taylorCoeff (productExp P g) j * ((r : ℂ) * i.val) ^ j *
        taylorCoeff (fun z => Complex.exp (-u z)) (n - j) := by
  have hc := ((taylor_expands (product_entire P hg)).rotate ((r : ℂ) * i.val)).mul
    (taylor_expands hu.neg.cexp)
  have he : (fun z => productExp P g ((r * i.val) * z) * Complex.exp ((-u) z)) =
      (fun z => normalizedValues P g u r I z i) := by
    funext z
    rw [normalizedValues, phase, productExp, Pi.neg_apply, mul_assoc, ← Complex.exp_add,
      sub_eq_add_neg]
  rw [he] at hc
  exact congrFun hc.eq_taylor.symm n

theorem normalized_coeff_near {P : Polynomial ℂ} {g u : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    {I : Finset ℂ} (hI : ∀ i ∈ I, ‖i‖ = 1) {r R X A : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    {N n : ℕ} (hN : (N : ℝ) ≤ X) (hn : n < N)
    (ha : ∀ j < N, ‖taylorCoeff (fun z => Complex.exp (-u z)) j‖ ≤ A) :
    NearSpace (rowSpace I (active (taylorCoeff (productExp P g)) R X))
      (fun i : I => taylorCoeff (fun z => normalizedValues P g u r I z i) n)
      ((N : ℝ) * (Real.exp (-X) * A)) := by
  let c := taylorCoeff (productExp P g)
  let a := taylorCoeff (fun z => Complex.exp (-u z))
  let v := fun j (i : I) => c j * ((r : ℂ) * i.val) ^ j * a (n - j)
  have he : (fun i : I => taylorCoeff (fun z => normalizedValues P g u r I z i) n) =
      ∑ j ∈ Finset.range (n + 1), v j := by
    funext i
    rw [Finset.sum_apply]
    exact normalized_coeff hg hu i n
  rw [he]
  have hterm (j) (hj : j ∈ Finset.range (n + 1)) :
      NearSpace (rowSpace I (active c R X)) (v j) (Real.exp (-X) * A) := by
    have hj' := Finset.mem_range.mp hj
    exact rotated_term_near hI hr hrR
      ((Nat.cast_le.mpr (show j ≤ N by omega)).trans hN) (ha _ (by omega))
  refine (NearSpace.sum hterm).mono ?_
  rw [Finset.card_range]
  have hA := (norm_nonneg _).trans (ha n hn)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)


theorem normalized_near_span {P : Polynomial ℂ} {g u : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    {I : Finset ℂ} (hI : ∀ i ∈ I, ‖i‖ = 1) {r R X A q T C : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) {N : ℕ} (hN : (N : ℝ) ≤ X)
    (ha : ∀ j < N, ‖taylorCoeff (fun z => Complex.exp (-u z)) j‖ ≤ A)
    (hq : 0 ≤ q) (hq1 : q < 1) (hT : 0 < T) (hTq : 1 = T * q)
    (hbound : ∀ i : I, maxMod (fun z => normalizedValues P g u r I z i) T ≤ C)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NearSpace (rowSpace I (active (taylorCoeff (productExp P g)) R X))
      (normalizedValues P g u r I z)
      (C * q ^ N * (1 - q)⁻¹ + N * (N * (Real.exp (-X) * A))) := by
  let H := normalizedValues P g u r I
  let v := fun j (i : I) => taylorCoeff (fun w => H w i) j
  have hlow (j) (hj : j ∈ Finset.range N) :
      NearSpace (rowSpace I (active (taylorCoeff (productExp P g)) R X))
        (z ^ j • v j) ((N : ℝ) * (Real.exp (-X) * A)) := by
    have hj' := Finset.mem_range.mp hj
    refine (normalized_coeff_near (P := P) hg hu hI hr hrR hN hj' ha).smul_unit ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  have hlo := NearSpace.sum hlow
  rw [Finset.card_range] at hlo
  refine hlo.perturb ?_
  intro i
  have hd := differentiable_pi.mp (normalized_entire P hg hu r I) i
  have hdecay (j : ℕ) : ‖taylorCoeff (fun w => H w i) j‖ ≤ C * q ^ j := by
    simpa only [one_pow, mul_one] using cauchy_decay hd hT hq hTq (hbound i) j
  rw [Finset.sum_apply]
  have he : (∑ j ∈ Finset.range N, (z ^ j • v j) i) =
      ∑ j ∈ Finset.range N, taylorCoeff (fun w => H w i) j * z ^ j := by
    simp only [Pi.smul_apply, smul_eq_mul, v, mul_comm]
  rw [he]
  exact taylor_tail hd hq hq1 hdecay N hz


/- ## The two rank estimates used in the descent -/

/-- All the disk hypotheses except approximation by a subspace. -/
def RankDisk (P : Polynomial ℂ) (g u : ℂ → ℂ) (I : Finset ℂ) (h : ℕ)
    (r r₀ X : ℝ) (z₀ : ℂ) (s μ J : ℝ) : Prop :=
  ∃ (p : ℕ) (L R δ Δ M β b E : ℝ), 1 ≤ L ∧ r₀ ≤ r * Real.exp L ∧
    JetBounds I.card h ⌊X⌋₊ p R s ‖z₀‖ δ
      (Real.exp ((⌊X⌋₊ : ℝ) * (3 * L))) (Real.exp (β + 1))
      (Real.exp (1 - μ)) (Real.exp (μ - J)) b E (Real.exp (-(X * (1 + L)))) ∧
    0 < Δ ∧ M / Δ * δ ≤ 1 ∧
    (∀ w : ℂ, ‖w‖ ≤ r * (R + δ) → ‖P.eval w‖ ≤ Real.exp β) ∧
    (∀ i ∈ I, maxMod (phase g u r i) (R + δ + Δ) ≤ M) ∧
    maxMod u 1 ≤ Real.exp (2 * L) ∧
    ∀ z : ℂ, ‖z - z₀‖ = s → ∀ i ∈ I, μ - 1 ≤ (phase g u r i z).re

theorem RankDisk.apply {P : Polynomial ℂ} {g u : ℂ → ℂ} {I : Finset ℂ} {h : ℕ}
    {r r₀ X : ℝ} {z₀ : ℂ} {s μ J : ℝ} (hd : RankDisk P g u I h r r₀ X z₀ s μ J)
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hu : Differentiable ℂ u) (hu0 : u 0 = 0)
    (hh : 0 < h) (hI : ∀ z ∈ I, z ^ h = 1) (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀)
    {V : Submodule ℂ (I → ℂ)}
    (hnear : ∀ w : ℂ, ‖w - z₀‖ ≤ 2 * s →
      NearSpace V (normalizedValues P g u r I w) (Real.exp (μ - J))) :
    rotRank I (active (taylorCoeff (productExp P g)) r₀ X) ≤ Module.finrank ℂ V := by
  obtain ⟨p, L, R, δ, Δ, M, β, b, E, hL, hrL, hbounds, hΔ, hc, hP, hM, huM, hmin⟩ := hd
  exact rotated_jet_rank hg hg0 hu hu0 hh hI hr hr₀ hL hrL hbounds hΔ hc hP hM huM hmin hnear

theorem rank_from_projections {P : Polynomial ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) {h : ℕ} (hh : 0 < h) {ω : ℂ}
    (hω : IsPrimitiveRoot ω h) {I : Finset ℂ} (hi : I ⊆ rotations ω h)
    {B : Finset ℕ} (hB : B ⊆ Finset.range h)
    {r X η ε δ s μ J : ℝ} {z₀ : ℂ} (hr : 0 ≤ r) (hη : (B.card : ℝ) ≤ η * h)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hcenter : ‖z₀‖ + 2 * s ≤ 1)
    (hd : RankDisk P g 0 I h r r X z₀ s μ J)
    (hproj : ∀ l ∈ Finset.range h \ B, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖frequencyPart (taylorCoeff (productExp P g)) h l z‖ ≤ ε)
    (hsmall : ∀ w : ℂ, ‖w - z₀‖ ≤ 2 * s →
      ∀ i ∈ rotations ω h, i ∉ I → ‖productExp P g (i * (r * w))‖ ≤ δ)
    (hcost : solveCost h * (h * ε + h * δ) ≤ Real.exp (μ - J)) :
    (rotRank I (active (taylorCoeff (productExp P g)) r X) : ℝ) ≤ η * I.card := by
  have hI (i) (hi' : i ∈ I) := rotations_pow hω (hi hi')
  refine initial_rank_bound hh hI hB hη (hd.apply hg hg0 (differentiable_const _) rfl
    hh hI hr hr ?_)
  intro w hw
  have hw' : ‖w‖ ≤ 1 := by linarith [norm_le_norm_sub_add w z₀]
  have hwr : ‖(r : ℂ) * w‖ ≤ r := by
    rw [norm_mul, Complex.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hw'
  exact (zero_common_near hh hω hi B hg hε hδ (fun l hl => hproj l hl _ hwr)
    (hsmall w hw)).mono hcost

theorem rank_from_separation {P : Polynomial ℂ} {g u : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hu : Differentiable ℂ u) (hu0 : u 0 = 0)
    {h : ℕ} (hh : 0 < h) {I S : Finset ℂ} (hI : ∀ z ∈ I, z ^ h = 1)
    (hcard : I.card ≤ h) (hS : S ⊆ I)
    {r r₀ X Y s μ J A q T C ε δ : ℝ} {z₀ : ℂ} (hr : 0 ≤ r) (hrR : r ≤ r₀)
    (hcenter : ‖z₀‖ + 2 * s ≤ 1) (hd : RankDisk P g u S h r r₀ Y z₀ s μ J)
    {N : ℕ} (hN : (N : ℝ) ≤ X)
    (ha : ∀ j < N, ‖taylorCoeff (fun z => Complex.exp (-u z)) j‖ ≤ A)
    (hq : 0 ≤ q) (hq1 : q < 1) (hT : 0 < T) (hTq : 1 = T * q)
    (hbound : ∀ i : I, maxMod (fun z => normalizedValues P g u r I z i) T ≤ C)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (htail : C * q ^ N * (1 - q)⁻¹ + N * (N * (Real.exp (-X) * A)) ≤ ε)
    (hsmall : ∀ w : ℂ, ‖w - z₀‖ ≤ 2 * s →
      ∀ i : I, i.val ∉ S → ‖normalizedValues P g u r I w i‖ ≤ δ)
    (hcost : ε + solveCost h * (ε + δ) ≤ Real.exp (μ - J)) :
    rotRank S (active (taylorCoeff (productExp P g)) r₀ Y) ≤
      Module.finrank ℂ (supportedRows hS (active (taylorCoeff (productExp P g)) r₀ X)) := by
  refine hd.apply hg hg0 hu hu0 hh (fun z hz => hI z (hS hz)) hr (hr.trans hrR) ?_
  intro w hw
  have hw' : ‖w‖ ≤ 1 := by linarith [norm_le_norm_sub_add w z₀]
  have hnorm (i) (hi : i ∈ I) := Complex.norm_eq_one_of_pow_eq_one (hI i hi) hh.ne'
  have hnear := (normalized_near_span hg hu hnorm hr hrR hN ha hq hq1 hT hTq hbound hw').mono htail
  exact (support_near hS hh hI hcard hε hδ hnear (hsmall w hw)).mono hcost


/- ## Quantitative bounds at the last set of rotations -/

theorem poly_exp_eventually (n : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ n ≤ Real.exp x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Real.tendsto_exp_div_pow_atTop n).eventually (eventually_ge_atTop C)] with x hx h
  exact (le_div_iff₀ (by positivity : 0 < x ^ n)).mp h

theorem inv_exp_gap {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have h : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr h), Real.exp_neg]
  field_simp
  linarith [Real.add_one_le_exp x]

theorem exp_tail_power {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 10 * L ^ 4 ≤ N) :
    Real.exp (-(1 / L ^ 3)) ^ N ≤ Real.exp (-(10 * L)) := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  field_simp
  linarith

theorem terminal_tail {L : ℝ} (hL : 10 ≤ L) (he : 4 * L ^ 27 ≤ Real.exp L)
    {N : ℕ} (hN : 10 * L ^ 4 ≤ N) :
    Real.exp (2 * L) * Real.exp (-(1 / L ^ 3)) ^ N *
      (1 - Real.exp (-(1 / L ^ 3)))⁻¹ ≤ 1 / (2 * L ^ 24) := by
  have hl : 0 < L := by linarith
  have hgap := inv_exp_gap (show 0 < 1 / L ^ 3 by positivity)
  rw [one_div_one_div] at hgap
  have hm : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
  calc
    _ ≤ Real.exp (2 * L) * Real.exp (-(10 * L)) * (1 + L ^ 3) := by
      apply mul_le_mul _ hgap _ (by positivity)
      · exact mul_le_mul_of_nonneg_left (exp_tail_power hl hN) (by positivity)
      · exact inv_nonneg.mpr (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr (by
          exact neg_nonpos.mpr (by positivity)))
    _ ≤ Real.exp (-L) * (2 * L ^ 3) := by
      rw [← Real.exp_add]
      gcongr
      · linarith
      · linarith
    _ ≤ _ := by
      rw [Real.exp_neg]
      field_simp
      linarith

theorem terminal_order {L : ℝ} (hL : 10 ≤ L) :
    (⌈10 * L ^ 4⌉₊ : ℝ) ≤ L ^ 6 := by
  have hl : 1 ≤ L := by linarith
  calc
    _ ≤ 10 * L ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 11 * L ^ 4 := by linarith [one_le_pow₀ (n := 4) hl]
    _ ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

theorem terminal_cut {L X τ V : ℝ} {N : ℕ} (hL : 10 ≤ L) (hX : 1 ≤ X)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1 / L ^ 40) (hN : (N : ℝ) ≤ L ^ 6)
    (hV : V ≤ 1 / (2 * L ^ 24)) :
    (N : ℝ) * (N * (X * τ)) + V ≤ X / L ^ 24 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hx : 0 < X := by linarith
  have h₂ : 2 ≤ L ^ 4 := le_trans (by linarith : 2 ≤ L) (le_self_pow₀ hl (by decide))
  calc
    _ ≤ L ^ 6 * (L ^ 6 * (X * (1 / L ^ 40))) + X / (2 * L ^ 24) := by
      apply add_le_add _ (hV.trans (by gcongr))
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h₂ hx.le]


theorem terminal_lower {L X τ V : ℝ} {h N : ℕ} (hL : 10 ≤ L) (hX : 1 ≤ X)
    (hX' : X ≤ Real.exp (L / 5)) (hh : (h : ℝ) ≤ Real.exp (L / 4))
    (ht : 0 ≤ τ) (ht' : τ ≤ 1 / L ^ 40) (hN : (N : ℝ) ≤ L ^ 6)
    (hV : V ≤ 1 / (2 * L ^ 24)) :
    (N : ℝ) * (h * (X * τ)) + V < Real.exp L := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hx : 0 < X := by linarith
  have hN' : (N : ℝ) * τ ≤ 1 := by
    refine (mul_le_mul hN ht' ht (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hl (by decide)
  have hv : V ≤ 1 := by
    refine hV.trans ((div_le_one (by positivity)).mpr ?_)
    linarith [one_le_pow₀ (n := 24) hl]
  calc
    _ = (N : ℝ) * τ * (h * X) + V := by ring
    _ ≤ 1 * (Real.exp (L / 4) * Real.exp (L / 5)) + 1 := by gcongr
    _ ≤ 2 * Real.exp (L / 2) := by
      rw [one_mul, ← Real.exp_add]
      have h₁ := Real.exp_le_exp.mpr (show L / 4 + L / 5 ≤ L / 2 by linarith)
      linarith [Real.add_one_le_exp (L / 2)]
    _ < Real.exp (L / 2) * Real.exp (L / 2) := by
      exact mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp (L / 2)]) (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add]; ring_nf


def logBand (L : ℝ) := (Real.log L) ^ 4

def splitPower (L : ℝ) := ⌈10 * logBand L⌉₊

theorem split_power_le {L : ℝ} (hl : 1 ≤ Real.log L) :
    (splitPower L : ℝ) ≤ 11 * logBand L := by
  have hp : 1 ≤ logBand L := one_le_pow₀ hl
  refine le_trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ 10 * logBand L)).le ?_
  linarith

theorem split_power_lower (L : ℝ) :
    Real.exp (5 * logBand L) ≤ (2 : ℝ) ^ splitPower L := by
  have ht : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at he
    linarith
  have h : 10 * logBand L ≤ (splitPower L : ℝ) := Nat.le_ceil _
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (splitPower L))]

theorem split_power_budget {L : ℝ} (hL : 0 < L) (hl : 1 ≤ Real.log L)
    (hb : 2200 * (Real.log L) ^ 5 ≤ L) {m : ℕ} (hm : (m : ℝ) ≤ L ^ 4) :
    Real.exp (L / 10) * (m : ℝ) ^ splitPower L ≤ Real.exp (3 * L / 25) := by
  have he : L ^ 4 = Real.exp (4 * Real.log L) := by
    simpa only [Nat.cast_ofNat, Real.exp_log hL] using (Real.exp_nat_mul (Real.log L) 4).symm
  calc
    _ ≤ Real.exp (L / 10) * (L ^ 4) ^ splitPower L := by gcongr
    _ ≤ _ := by
      rw [he, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hp := mul_le_mul_of_nonneg_right (split_power_le hl) (by linarith : 0 ≤ Real.log L)
      unfold logBand at hp
      linarith

theorem small_band {L : ℝ} (hL : 0 < L) (hl : 4 ≤ Real.log L) :
    Real.exp (-logBand L) ≤ 1 / L ^ 40 := by
  have h : 40 ≤ (Real.log L) ^ 3 := by
    exact le_trans (by norm_num : (40 : ℝ) ≤ 4 ^ 3) (by gcongr)
  rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
  calc
    L ^ 40 = Real.exp (40 * Real.log L) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hL] using
        (Real.exp_nat_mul (Real.log L) 40).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by unfold logBand; nlinarith)


structure CutoffScale (P : Polynomial ℂ) (L : ℝ) : Prop where
  level : 10 ≤ L
  logarithm : 4 ≤ Real.log L
  tail : 4 * L ^ 27 ≤ Real.exp L
  budget : 2200 * (Real.log L) ^ 5 ≤ L
  first : ∀ X : ℝ, Real.exp (L / 10) ≤ X → ∀ r : ℝ, 1 ≤ r →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → g 0 = 0 →
        (active (taylorCoeff (productExp P g)) r X).Nonempty

theorem cutoff_scale_eventually {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∀ᶠ L : ℝ in atTop, CutoffScale P L := by
  obtain ⟨X₀, hX⟩ := active_nonempty_threshold hP
  filter_upwards [eventually_ge_atTop (10 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 4), poly_exp_eventually 27 4,
    Real.tendsto_log_atTop.eventually (poly_exp_eventually 5 2200),
    eventually_ge_atTop (10 * X₀)] with L hl hh ht hb hx
  rw [Real.exp_log (show 0 < L by linarith)] at hb
  refine ⟨hl, hh, ht, hb, fun X h => hX X ?_⟩
  linarith [Real.add_one_le_exp (L / 10)]

theorem terminal_data_of_close {P : Polynomial ℂ} {g : ℂ → ℂ} {r B L ζ X : ℝ}
    {h : ℕ} {I : Finset ℂ} (hc : CutoffScale P L)
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hr : 1 ≤ r) (hmax : Real.exp L ≤ maxMod g r)
    (hbig : maxMod g (r * Real.exp (1 / L ^ 3)) ≤ Real.exp (2 * L))
    (hlo : Real.exp (L / 10) ≤ X) (hhi : X ≤ Real.exp (3 * L / 25)) (hB : X ≤ B)
    (hh : 0 < h) (hh' : (h : ℝ) ≤ Real.exp (L / 4))
    (hi : I.Nonempty) (hroots : ∀ z ∈ I, z ^ h = 1)
    (hrank : (rotRank I (active (taylorCoeff (productExp P g)) r X) : ℝ) ≤ ζ * I.card)
    (hclose : SmallDifferences g I r (X * Real.exp (-logBand L))) :
    TerminalData P g r B L ζ X (X / L ^ 4) (r * Real.exp (1 / L ^ 3))
      (X * Real.exp (-logBand L)) (Real.exp (-(1 / L ^ 3))) h ⌈10 * L ^ 4⌉₊ I := by
  have hL := hc.level
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hx : 1 ≤ X := (Real.one_le_exp_iff.mpr (by linarith)).trans hlo
  have hx' := hhi.trans (Real.exp_le_exp.mpr (show 3 * L / 25 ≤ L / 5 by linarith))
  have ht := small_band hp hc.logarithm
  have hN := terminal_order hL
  have hV := terminal_tail hL hc.tail (Nat.le_ceil (10 * L ^ 4))
  have ht' := (Real.exp_pos (-logBand L)).le
  have hcut := terminal_cut hL hx ht' ht hN hV
  have hpos : 0 < X := by linarith
  have hr' : 0 < r := by linarith
  refine ⟨hl, hr', by positivity, ?_, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)), hbig,
    div_le_self hpos.le (one_le_pow₀ hl), hB, ?_, hh, hi, hroots,
    hc.first _ hlo _ hr g hg hg0, hrank, by positivity, hclose,
    (terminal_lower hL hx hx' hh' ht' ht hN hV).trans_le hmax,
    hcut.trans ((div_le_self hpos.le (one_le_pow₀ hl)).trans hx'), ?_⟩
  · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · have hpow : 3 * L + 2 < L ^ 4 :=
      lt_of_lt_of_le (by nlinarith : 3 * L + 2 < L ^ 2) (pow_le_pow_right₀ hl (by decide))
    field_simp
    nlinarith
  · refine (mul_le_mul_of_nonneg_right hcut (by positivity : 0 ≤ L ^ 20)).trans ?_
    field_simp
    exact le_rfl


/-- The information used at the end of the circle argument. -/
structure CircleRanks (P : Polynomial ℂ) (g : ℂ → ℂ) (r L ζ : ℝ)
    (h : ℕ) (J : Finset ℂ) : Prop where
  radius : 1 ≤ r
  peak : Real.exp L ≤ maxMod g r
  outer : maxMod g (r * Real.exp (1 / L ^ 3)) ≤ Real.exp (2 * L)
  order : 0 < h
  size : (h : ℝ) ≤ Real.exp (L / 4)
  nonempty : J.Nonempty
  card : (J.card : ℝ) ≤ L ^ 4
  roots : ∀ z ∈ J, z ^ h = 1
  initial : (rotRank J (active (taylorCoeff (productExp P g)) r
    (Real.exp (3 * L / 25))) : ℝ) ≤ ζ * J.card
  split : Splitting g J (taylorCoeff (productExp P g)) r ζ (Real.exp (L / 10))
    (Real.exp (3 * L / 25)) (Real.exp (-logBand L)) (splitPower L)

theorem CircleRanks.terminal {P : Polynomial ℂ} {G g : ℂ → ℂ} {k : ℕ}
    {T Y₀ a B η b L ζ : ℝ} {h : ℕ} {J : Finset ℂ} (s : Stage P G k T Y₀ g a B η)
    (hL : L ≤ growth g a) (hb : b ≤ a) (hc : CutoffScale P L)
    (hr : CircleRanks P g (Real.exp b) L ζ h J) :
    ∃ (X U R D q : ℝ) (N : ℕ) (I : Finset ℂ),
      TerminalData P g (Real.exp b) B L ζ X U R D q h N I := by
  have hl := hc.level
  have hp := hc.logarithm
  have hbudget := split_power_budget (by linarith : 0 < L) (by linarith) hc.budget hr.card
  obtain ⟨I, X, hIJ, hI, hlo, hhi, hrank, hclose⟩ :=
    rank_reduction hr.nonempty (Real.exp_pos _).le hbudget hr.initial hr.split
  have hmax := hr.peak.trans (maxMod_mono s.entire.continuous (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hb))
  have hB : X ≤ B := by
    refine hhi.trans ((Real.exp_le_exp.mpr (by linarith : 3 * L / 25 ≤ L)).trans ?_)
    exact (hmax.trans (le_mul_of_one_le_right ((Real.exp_pos _).le.trans hmax)
      (one_le_pow₀ (by linarith)))).trans s.cutoff
  exact ⟨X, _, _, _, _, _, I, terminal_data_of_close hc s.entire s.origin hr.radius
    hr.peak hr.outer hlo hhi hB hr.order hr.size hI (fun z hz => hr.roots z (hIJ hz))
    hrank hclose⟩

def RankSelection (P : Polynomial ℂ) (G : ℂ → ℂ) (k : ℕ) (T Y₀ : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ) (a B η : ℝ), Stage P G k T Y₀ g a B η → η < 1 / 4 →
    ∃ (b L ζ : ℝ) (h : ℕ) (J : Finset ℂ),
      (k : ℝ) * T / 2 ≤ L ∧ L ≤ growth g a ∧
      b ≤ a ∧ a - b ≤ loss k T L ∧
      η ≤ ζ ∧ ζ ≤ η * (1 + loss k T L) ∧
      CircleRanks P g (Real.exp b) L ζ h J

theorem step_of_rank_selection {P : Polynomial ℂ} (hP : P ≠ 0) (G : ℂ → ℂ)
    {k : ℕ} (hk : 0 < k) {Y₀ : ℝ} (hY₀ : 0 < Y₀) :
    ∀ᶠ T : ℝ in atTop, RankSelection P G k T Y₀ → DescentStep P G k T Y₀ := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (cutoff_scale_eventually hP)
  filter_upwards [eventually_ge_atTop (2 * M / (k : ℝ))] with T hT hs
  apply step_of_terminal_selection hY₀
  intro g a B η s he
  obtain ⟨b, L, ζ, h, J, hl, hL, hb, hd, hη, hζ, hr⟩ := hs g a B η s he
  have ht := (div_le_iff₀ (by positivity : 0 < (k : ℝ))).mp hT
  obtain ⟨X, U, R, D, q, N, I, t⟩ := hr.terminal s hL hb (hM L (by linarith))
  exact ⟨b, L, ζ, X, U, R, D, q, h, N, I, hl, hL, hb, hd, hη, hζ, t⟩


/- ## Uniform parameters for the two applications of the determinant bound -/

def jetOrder (L X : ℝ) := ⌈X * L ^ 22⌉₊

theorem jet_order_lower {L X : ℝ} (hL : 0 < L) :
    X * L ^ 11 ≤ (jetOrder L X : ℝ) * (1 / L ^ 11) := by
  have h : X * L ^ 22 ≤ (jetOrder L X : ℝ) := Nat.le_ceil _
  field_simp
  exact h

theorem jet_order_upper {L X : ℝ} (hL : 1 ≤ L) (hX : 1 ≤ X) :
    (jetOrder L X : ℝ) ≤ 2 * (X * L ^ 22) := by
  have hp := one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ (n := 22) hL)
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ X * L ^ 22)).le.trans (by linarith)

theorem jet_determinant_budget {L X : ℝ} {M h : ℕ} (hL : 100 ≤ L) (hX : 1 ≤ X)
    (hm : (M : ℝ) ≤ L ^ 4) (hh : (h : ℝ) ≤ X) :
    (M : ℝ) ^ 2 + M * (X * L ^ 3) + h * (M : ℝ) ^ 2 + M * (X * (1 + L)) <
      (jetOrder L X : ℝ) * (1 / L ^ 11) := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hx : 0 < X := by linarith
  have h₁ : 1 + L ≤ L ^ 3 := le_trans (by nlinarith : 1 + L ≤ L ^ 2)
    (pow_le_pow_right₀ hl (by decide))
  have h₂ : 4 < L ^ 3 := lt_of_lt_of_le (by linarith : 4 < L) (le_self_pow₀ hl (by decide))
  have h₃ : L ^ 4 * (X * L ^ 3) ≤ X * L ^ 8 := by
    rw [show L ^ 4 * (X * L ^ 3) = X * L ^ 7 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 7 ≤ 8)) hx.le
  calc
    _ ≤ (L ^ 4) ^ 2 + L ^ 4 * (X * L ^ 3) + X * (L ^ 4) ^ 2 + L ^ 4 * (X * L ^ 3) := by
      gcongr
    _ ≤ 4 * (X * L ^ 8) := by
      linarith [le_mul_of_one_le_left (show 0 ≤ L ^ 8 by positivity) hX]
    _ < L ^ 3 * (X * L ^ 8) := mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = X * L ^ 11 := by ring
    _ ≤ _ := jet_order_lower hp

theorem jet_propagation_budget {L X J : ℝ} {M : ℕ} (hL : 100 ≤ L) (hX : 1 ≤ X)
    (hm : (M : ℝ) ≤ L ^ 4) (hJ : X * L ^ 26 ≤ J) :
    2 * (M : ℝ) + -(J / 2) + (jetOrder L X : ℝ) * (8 * L) ≤ 0 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hx : 0 < X := by linarith
  have h₁ : (M : ℝ) ≤ X * L ^ 23 :=
    hm.trans ((pow_le_pow_right₀ hl (by decide : 4 ≤ 23)).trans
      (le_mul_of_one_le_left (by positivity) hX))
  have h₂ := mul_le_mul_of_nonneg_right (jet_order_upper hl hX) (by positivity : 0 ≤ 8 * L)
  have h₃ := mul_le_mul_of_nonneg_right
    (hL.trans (le_self_pow₀ hl (by decide : 3 ≠ 0))) (by positivity : 0 ≤ X * L ^ 23)
  linarith

theorem jet_entry_budget {L X : ℝ} (hL : 100 ≤ L) (hX : 1 ≤ X) :
    (⌊X⌋₊ : ℝ) + (⌊X⌋₊ * (3 * L) + (L ^ 2 + 1 + ⌊X⌋₊ * (8 * L))) ≤ X * L ^ 3 := by
  have hp : 0 < L := by linarith
  have hx : 0 < X := by linarith
  have hf := Nat.floor_le hx.le
  have h₁ : 1 + (3 * L + (L ^ 2 + 1 + 8 * L)) ≤ L ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  calc
    _ ≤ X + (X * (3 * L) + (X * (L ^ 2 + 1) + X * (8 * L))) := by
      have h := le_mul_of_one_le_left (by positivity : 0 ≤ L ^ 2 + 1) hX
      gcongr
    _ = X * (1 + (3 * L + (L ^ 2 + 1 + 8 * L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hx.le


theorem jet_error_budget {L X J : ℝ} (hL : 100 ≤ L) (hX : 1 ≤ X)
    (hJ : X * L ^ 26 ≤ J) (μ : ℝ) :
    1 - μ + ((⌊X⌋₊ : ℝ) + (⌊X⌋₊ * (3 * L) + (1 + (μ - J + ⌊X⌋₊ * (8 * L))))) ≤
      -(J / 2) := by
  have hl : 1 ≤ L := by linarith
  have h₁ := mul_le_mul_of_nonneg_right
    (hL.trans (le_self_pow₀ hl (by decide : 23 ≠ 0))) (by positivity : 0 ≤ X * L ^ 3)
  have h₂ : 1 ≤ X * L ^ 3 := one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ hl)
  linarith [jet_entry_budget hL hX, sq_nonneg L]

theorem exp_small_increment {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have he := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at he
  rw [inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at he
  apply le_of_mul_le_mul_left _ (by linarith : 0 < -x + 1)
  nlinarith

def jetRadius (L : ℝ) := 1 + 1 / L ^ 10
def tinyRadius (L : ℝ) := Real.exp (-(6 * L))
def jetCenter (L : ℝ) (v : ℂ) := ((1 - 2 * tinyRadius L : ℝ) : ℂ) * v

theorem tiny_lt {L : ℝ} (hL : 100 ≤ L) : tinyRadius L < 1 / 4 := by
  rw [tinyRadius, Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp (6 * L)])

theorem jet_center_norm {L : ℝ} (hL : 100 ≤ L) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖jetCenter L v‖ = 1 - 2 * tinyRadius L := by
  rw [jetCenter, norm_mul, hv, mul_one, Complex.norm_of_nonneg (by linarith [tiny_lt hL])]

theorem jet_center_shift {L : ℝ} {v : ℂ} (hv : ‖v‖ = 1) :
    ‖jetCenter L v - v‖ = 2 * tinyRadius L := by
  have hs : 0 < tinyRadius L := Real.exp_pos _
  have he : jetCenter L v - v = -(((2 * tinyRadius L : ℝ) : ℂ) * v) := by
    unfold jetCenter
    push_cast
    ring
  rw [he, norm_neg, norm_mul, hv, mul_one, Complex.norm_of_nonneg (by positivity)]


theorem jet_radius_upper {L : ℝ} (hL : 100 ≤ L) :
    jetRadius L ≤ 2 := by
  have hh : 1 ≤ L ^ 10 := one_le_pow₀ (by linarith)
  unfold jetRadius
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hh]

theorem jet_radius_exp {L : ℝ} (hL : 100 ≤ L) :
    Real.exp (1 / L ^ 11) ≤ jetRadius L := by
  have hp : 0 < L := by linarith
  have h₂ : 2 ≤ L ^ 11 := le_trans (by linarith : 2 ≤ L)
    (le_self_pow₀ (by linarith) (by decide))
  refine (exp_small_increment (by positivity)
    (one_div_le_one_div_of_le (by norm_num) h₂)).trans ?_
  unfold jetRadius
  apply add_le_add le_rfl
  field_simp
  linarith

theorem jet_radius_ratio {L : ℝ} (hL : 100 ≤ L) :
    2 * jetRadius L / tinyRadius L ≤ Real.exp (8 * L) := by
  unfold tinyRadius
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  linarith [jet_radius_upper hL, Real.add_one_le_exp (8 * L + -(6 * L))]

theorem jet_numerics {L X J μ : ℝ} {M h : ℕ} (hL : 100 ≤ L) (hX : 1 ≤ X)
    (hm : (M : ℝ) ≤ L ^ 4) (hh : (h : ℝ) ≤ X) (hJ : X * L ^ 26 ≤ J)
    {v : ℂ} (hv : ‖v‖ = 1) :
    JetBounds M h ⌊X⌋₊ (jetOrder L X) (jetRadius L) (tinyRadius L) ‖jetCenter L v‖
      (Real.exp (-(8 * L))) (Real.exp ((⌊X⌋₊ : ℝ) * (3 * L))) (Real.exp (L ^ 2 + 1))
      (Real.exp (1 - μ)) (Real.exp (μ - J)) (Real.exp (X * L ^ 3))
      (Real.exp (-(J / 2))) (Real.exp (-(X * (1 + L)))) := by
  have hp : 0 < L := by linarith
  have hx : 0 < X := by linarith
  have hj : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have ht := jet_center_norm hL hv
  have hs : 0 < tinyRadius L := Real.exp_pos _
  have hr : 1 ≤ jetRadius L := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < ‖jetCenter L v‖ := by linarith [tiny_lt hL]
  refine jet_bounds_of_logs (by linarith) hs (by linarith [tiny_lt hL]) (by linarith)
    (by positivity) (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    (by exact le_trans (by linarith : -(J / 2) ≤ 0) (by positivity))
    (jet_entry_budget hL hX) (jet_error_budget hL hX hJ μ)
    (jet_radius_ratio hL) ?_ (jet_propagation_budget hL hX hm hJ)
    (jet_determinant_budget hL hX hm hh)
  exact (jet_radius_exp hL).trans (le_div_iff₀ ht' |>.mpr
    (mul_le_of_le_one_right (by linarith) (by linarith)))


def jetMargin (L : ℝ) := 1 / (2 * L ^ 10)
def phaseRadius (L : ℝ) := 1 + 2 / L ^ 10

theorem margin_cost {L : ℝ} (hL : 100 ≤ L) (he : 8 * L ^ 10 ≤ Real.exp L) :
    Real.exp (3 * L) / jetMargin L * (4 * tinyRadius L) ≤ 1 := by
  have hp : 0 < L := by linarith
  have h : 8 * L ^ 10 ≤ Real.exp (3 * L) :=
    he.trans (Real.exp_le_exp.mpr (by linarith))
  rw [jetMargin, tinyRadius, Real.exp_neg, show 6 * L = 3 * L + 3 * L by ring,
    Real.exp_add]
  field_simp
  linarith

theorem tiny_le_margin {L : ℝ} (hL : 100 ≤ L) (he : 8 * L ^ 10 ≤ Real.exp L) :
    Real.exp (-(8 * L)) ≤ jetMargin L := by
  have hp : 0 < L := by linarith
  rw [Real.exp_neg, inv_eq_one_div, jetMargin]
  apply one_div_le_one_div_of_le (by positivity)
  exact (show 2 * L ^ 10 ≤ Real.exp L by linarith [show 0 < L ^ 10 by positivity]).trans
    (Real.exp_le_exp.mpr (by linarith))

theorem jet_room {L : ℝ} (hL : 100 ≤ L) (he : 8 * L ^ 10 ≤ Real.exp L) :
    jetRadius L + Real.exp (-(8 * L)) + jetMargin L ≤ phaseRadius L := by
  have h := tiny_le_margin hL he
  unfold jetRadius jetMargin phaseRadius at *
  have hp : 0 < L := by linarith
  field_simp at h ⊢
  linarith

theorem phase_radius_le {L : ℝ} (hL : 100 ≤ L) : phaseRadius L ≤ 2 := by
  have h : 2 ≤ L ^ 10 :=
    le_trans (by linarith : 2 ≤ L) (le_self_pow₀ (by linarith) (by decide))
  unfold phaseRadius
  linarith [(div_le_one (by linarith : 0 < L ^ 10)).mpr h]

theorem jet_near_boundary {L : ℝ} (hL : 100 ≤ L) {v w : ℂ} (hv : ‖v‖ = 1)
    (hw : ‖w - jetCenter L v‖ ≤ 2 * tinyRadius L) :
    ‖w‖ ≤ 1 ∧ ‖w - v‖ ≤ 4 * tinyRadius L := by
  constructor
  · linarith [norm_le_norm_sub_add w (jetCenter L v), jet_center_norm hL hv]
  · linarith [norm_sub_le_norm_sub_add_norm_sub w (jetCenter L v) v,
      jet_center_shift (L := L) hv]

theorem phase_stability {L : ℝ} (hL : 100 ≤ L) (he : 8 * L ^ 10 ≤ Real.exp L)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hM : maxMod f (phaseRadius L) ≤ Real.exp (3 * L))
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w - jetCenter L v‖ ≤ 2 * tinyRadius L) :
    |(f w).re - (f v).re| ≤ 1 := by
  have hp : 0 < L := by linarith
  have hΔ : 0 < jetMargin L := by unfold jetMargin; positivity
  have hr : 1 + jetMargin L ≤ phaseRadius L := by
    unfold jetMargin phaseRadius
    field_simp
    linarith
  have hm := (maxMod_mono hf.continuous (by positivity) hr).trans hM
  obtain ⟨hw', hd⟩ := jet_near_boundary hL hv hw
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ((disk_lipschitz hf hΔ hm hv.le hw').trans
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (margin_cost hL he)))


def PolyControl (P : Polynomial ℂ) (L : ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ Real.exp L * 2 → ‖P.eval w‖ ≤ Real.exp (L ^ 2)

theorem poly_control_eventually (P : Polynomial ℂ) :
    ∀ᶠ L : ℝ in atTop, PolyControl P L := by
  let C := ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop C,
    eventually_ge_atTop (2 * (P.natDegree : ℝ) + 1)] with L hL hC hd
  intro w hw
  have hp : 0 < L := by linarith
  have hwe : ‖w‖ ≤ Real.exp (2 * L) := by
    rw [two_mul, Real.exp_add]
    exact hw.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp L]) (by positivity))
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j * w ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
          ‖P.coeff j‖ * Real.exp (2 * L) ^ P.natDegree := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_pow]
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hwe _).trans
        (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity)) hj')) (norm_nonneg _)
    _ = C * Real.exp (2 * L) ^ P.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.exp L * Real.exp (2 * L) ^ P.natDegree := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp L]) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      nlinarith

structure JetScale (P : Polynomial ℂ) (L : ℝ) : Prop where
  level : 100 ≤ L
  room : 8 * L ^ 10 ≤ Real.exp L
  poly : PolyControl P L

theorem jet_scale_eventually (P : Polynomial ℂ) : ∀ᶠ L : ℝ in atTop, JetScale P L := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), poly_exp_eventually 10 8,
    poly_control_eventually P] with L hL he hP
  exact ⟨hL, he, hP⟩

theorem disk_of_peak {P : Polynomial ℂ} {L X J μ r r₀ : ℝ} {I : Finset ℂ} {h : ℕ}
    {g u : ℂ → ℂ} (hs : JetScale P L) (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    (_hr : 0 ≤ r) (hr' : r ≤ Real.exp L) (hr₀ : r₀ ≤ r * Real.exp L)
    (hX : 1 ≤ X) (hm : (I.card : ℝ) ≤ L ^ 4) (hh : (h : ℝ) ≤ X) (hJ : X * L ^ 26 ≤ J)
    (hM : ∀ i ∈ I, maxMod (phase g u r i) (phaseRadius L) ≤ Real.exp (3 * L))
    (huM : maxMod u 1 ≤ Real.exp (2 * L)) {v : ℂ} (hv : ‖v‖ = 1)
    (hμ : ∀ i ∈ I, μ ≤ (phase g u r i v).re) :
    RankDisk P g u I h r r₀ X (jetCenter L v) (tinyRadius L) μ J := by
  have hL := hs.level
  have hp : 0 < L := by linarith
  have hΔ : 0 < jetMargin L := by unfold jetMargin; positivity
  have hb := jet_room hL hs.room
  have hrs : 0 < jetRadius L := by unfold jetRadius; positivity
  refine ⟨jetOrder L X, L, jetRadius L, Real.exp (-(8 * L)), jetMargin L,
    Real.exp (3 * L), L ^ 2, _, _, by linarith, hr₀,
    jet_numerics hL hX hm hh hJ hv, hΔ, ?_, ?_, ?_, huM, ?_⟩
  · have hδ : Real.exp (-(8 * L)) ≤ tinyRadius L := Real.exp_le_exp.mpr (by linarith)
    have ht : 0 < tinyRadius L := Real.exp_pos _
    exact (mul_le_mul_of_nonneg_left (by linarith : Real.exp (-(8 * L)) ≤ 4 * tinyRadius L)
      (by positivity)).trans (margin_cost hL hs.room)
  · intro w hw
    apply hs.poly
    have h' : jetRadius L + Real.exp (-(8 * L)) ≤ 2 := by linarith [phase_radius_le hL]
    exact hw.trans (mul_le_mul hr' h' (by positivity) (by positivity))
  · exact fun i hi => (maxMod_mono (phase_entire hg hu _ _).continuous (by positivity) hb).trans
      (hM i hi)
  · intro w hw i hi
    have ht : 0 < tinyRadius L := Real.exp_pos _
    have h := (abs_le.mp (phase_stability hL hs.room (phase_entire hg hu _ _) (hM i hi)
      hv (show ‖w - jetCenter L v‖ ≤ 2 * tinyRadius L by linarith))).1
    linarith [hμ i hi]


theorem solve_cost_exp {h : ℕ} (hh : 0 < h) :
    solveCost h ≤ Real.exp (3 * (h : ℝ) ^ 3) := by
  have h₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have h₂ : (h : ℝ) ≤ Real.exp h := by linarith [Real.add_one_le_exp (h : ℝ)]
  have h₃ := factorial_exp_bound h
  calc
    solveCost h ≤ Real.exp h * (Real.exp ((h : ℝ) ^ 2) ^ h * Real.exp ((h : ℝ) ^ 2)) := by
      unfold solveCost
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [le_self_pow₀ h₁ (by decide : 3 ≠ 0), pow_le_pow_right₀ h₁ (by decide : 2 ≤ 3)]

theorem solve_cost_scaled {h : ℕ} {J : ℝ} (hh : 0 < h)
    (hj : 3 * (h : ℝ) ^ 3 ≤ J) (μ : ℝ) :
    solveCost h * (h * Real.exp (μ - 3 * J) + h * Real.exp (μ - 3 * J)) ≤ Real.exp (μ - J) ∧
    Real.exp (μ - 3 * J) + solveCost h * (Real.exp (μ - 3 * J) + Real.exp (μ - 3 * J)) ≤
      Real.exp (μ - J) := by
  have h₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have h₂ : 2 * (h : ℝ) + 1 ≤ Real.exp J := by
    linarith [le_self_pow₀ h₁ (by decide : 3 ≠ 0), Real.add_one_le_exp J]
  have h₃ : solveCost h ≤ Real.exp J := (solve_cost_exp hh).trans (Real.exp_le_exp.mpr hj)
  have h₄ : Real.exp J * (Real.exp J * Real.exp (μ - 3 * J)) = Real.exp (μ - J) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h₅ : 1 ≤ Real.exp J := by linarith
  constructor
  · calc
      _ = solveCost h * (2 * h * Real.exp (μ - 3 * J)) := by ring
      _ ≤ Real.exp J * (Real.exp J * Real.exp (μ - 3 * J)) := by
        exact mul_le_mul h₃ (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity) (by positivity)
      _ = _ := h₄
  · calc
      _ = (1 + 2 * solveCost h) * Real.exp (μ - 3 * J) := by ring
      _ ≤ (Real.exp J * Real.exp J) * Real.exp (μ - 3 * J) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      _ = _ := by rw [mul_assoc]; exact h₄

theorem jet_cost_bounds {h : ℕ} {L X J : ℝ} (hL : 100 ≤ L) (hh : 0 < h)
    (hhX : (h : ℝ) ^ 3 ≤ X) (hJ : X * L ^ 26 ≤ J) :
    1 ≤ X ∧ (h : ℝ) ≤ X ∧ 3 * (h : ℝ) ^ 3 ≤ J ∧ L ^ 2 + 1 ≤ J := by
  have h₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hx := (le_self_pow₀ h₁ (by decide : 3 ≠ 0)).trans hhX
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have h₂ : 3 ≤ L ^ 26 := le_trans (by linarith : 3 ≤ L) (le_self_pow₀ hl (by decide))
  have h₃ : L ^ 2 + 1 ≤ L ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  exact ⟨h₁.trans hx, hx, by
    rw [mul_comm (3 : ℝ)]
    exact (mul_le_mul hhX h₂ (by norm_num) (by linarith)).trans hJ,
    h₃.trans ((pow_le_pow_right₀ hl (by decide : 3 ≤ 26)).trans
      ((le_mul_of_one_le_left (by positivity) (h₁.trans hx)).trans hJ))⟩


theorem peak_value_small {P : Polynomial ℂ} {L J μ r : ℝ} {g u : ℂ → ℂ}
    (hs : JetScale P L) (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    (hr : 0 ≤ r) (hr' : r ≤ Real.exp L) (hJ : L ^ 2 + 1 ≤ J)
    {v i w : ℂ} (hv : ‖v‖ = 1) (hi : ‖i‖ = 1)
    (hw : ‖w - jetCenter L v‖ ≤ 2 * tinyRadius L)
    (hM : maxMod (phase g u r i) (phaseRadius L) ≤ Real.exp (3 * L))
    (hlow : (phase g u r i v).re ≤ μ - 4 * J) :
    ‖P.eval (((r : ℂ) * i) * w) * Complex.exp (phase g u r i w)‖ ≤ Real.exp (μ - 3 * J) := by
  have h := (abs_le.mp (phase_stability hs.level hs.room (phase_entire hg hu _ _) hM hv hw)).2
  have hP : ‖P.eval (((r : ℂ) * i) * w)‖ ≤ Real.exp (L ^ 2) := by
    apply hs.poly
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr, hi, mul_one]
    exact mul_le_mul hr' ((jet_near_boundary hs.level hv hw).1.trans (by norm_num))
      (norm_nonneg _) (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem rank_of_peak_projections {P : Polynomial ℂ} {g : ℂ → ℂ}
    {L r X J μ η : ℝ} {h : ℕ} {ω v : ℂ} {I : Finset ℂ} {B : Finset ℕ}
    (hs : JetScale P L) (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hr : 0 ≤ r) (hr' : r ≤ Real.exp L) (hh : 0 < h) (hω : IsPrimitiveRoot ω h)
    (hhX : (h : ℝ) ^ 3 ≤ X) (hJ : X * L ^ 26 ≤ J)
    (hI : I ⊆ rotations ω h) (hcard : (I.card : ℝ) ≤ L ^ 4)
    (hB : B ⊆ Finset.range h) (hη : (B.card : ℝ) ≤ η * h)
    (hM : ∀ i ∈ rotations ω h, maxMod (phase g 0 r i) (phaseRadius L) ≤ Real.exp (3 * L))
    (hv : ‖v‖ = 1) (hμ : ∀ i ∈ I, μ ≤ (phase g 0 r i v).re)
    (hlow : ∀ i ∈ rotations ω h, i ∉ I → (phase g 0 r i v).re ≤ μ - 4 * J)
    (hproj : ∀ l ∈ Finset.range h \ B, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖frequencyPart (taylorCoeff (productExp P g)) h l z‖ ≤ Real.exp (μ - 3 * J)) :
    (rotRank I (active (taylorCoeff (productExp P g)) r X) : ℝ) ≤ η * I.card := by
  have hL := hs.level
  obtain ⟨hx, hhx, hcost, hj⟩ := jet_cost_bounds hL hh hhX hJ
  have hu : Differentiable ℂ (0 : ℂ → ℂ) := differentiable_const _
  have hum : maxMod 0 1 ≤ Real.exp (2 * L) := by
    apply maxMod_le zero_le_one
    exact fun z _ => by simpa using (Real.exp_pos (2 * L)).le
  have hd := disk_of_peak hs hg hu hr hr'
    (le_mul_of_one_le_right hr (Real.one_le_exp_iff.mpr (by linarith))) hx hcard hhx hJ
    (fun i hi => hM i (hI hi)) hum hv hμ
  refine rank_from_projections hg hg0 hh hω hI hB hr hη (Real.exp_pos _).le (Real.exp_pos _).le
    (by rw [jet_center_norm hL hv]; linarith) hd hproj ?_ (solve_cost_scaled hh hcost μ).1
  intro w hw i hi hi'
  have h := peak_value_small hs hg hu hr hr' hj hv
    (Complex.norm_eq_one_of_pow_eq_one (rotations_pow hω hi) hh.ne') hw (hM i hi) (hlow i hi hi')
  simpa only [productExp, phase, Pi.zero_apply, sub_zero, mul_assoc, mul_left_comm, mul_comm] using h


theorem rank_of_peak_separation {P : Polynomial ℂ} {g u : ℂ → ℂ}
    {L r r₀ X Y J μ q T C : ℝ} {h N : ℕ} {v : ℂ} {I S : Finset ℂ}
    (hs : JetScale P L) (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hu : Differentiable ℂ u) (hu0 : u 0 = 0)
    (hr : 0 ≤ r) (hrR : r ≤ r₀) (hr' : r₀ ≤ Real.exp L) (hr₀ : r₀ ≤ r * Real.exp L)
    (hh : 0 < h) (hhY : (h : ℝ) ^ 3 ≤ Y) (hJ : Y * L ^ 26 ≤ J)
    (hI : ∀ i ∈ I, i ^ h = 1) (hcard : I.card ≤ h) (hS : S ⊆ I) (hm : (S.card : ℝ) ≤ L ^ 4)
    (hM : ∀ i ∈ I, maxMod (phase g u r i) (phaseRadius L) ≤ Real.exp (3 * L))
    (huM : maxMod u 1 ≤ Real.exp (2 * L))
    (hv : ‖v‖ = 1) (hμ : ∀ i ∈ S, μ ≤ (phase g u r i v).re)
    (hlow : ∀ i ∈ I, i ∉ S → (phase g u r i v).re ≤ μ - 4 * J)
    (hN : (N : ℝ) ≤ X) (hq : 0 ≤ q) (hq1 : q < 1) (hT : 0 < T) (hTq : 1 = T * q)
    (hbound : ∀ i : I, maxMod (fun z => normalizedValues P g u r I z i) T ≤ C)
    (htail : C * q ^ N * (1 - q)⁻¹ +
      N * (N * (Real.exp (-X) * Real.exp (N * (3 * L)))) ≤ Real.exp (μ - 3 * J)) :
    rotRank S (active (taylorCoeff (productExp P g)) r₀ Y) ≤
      Module.finrank ℂ (supportedRows hS (active (taylorCoeff (productExp P g)) r₀ X)) := by
  have hL := hs.level
  obtain ⟨hy, hhy, hcost, hj⟩ := jet_cost_bounds hL hh hhY hJ
  have hd := disk_of_peak hs hg hu hr (hrR.trans hr') hr₀ hy hm hhy hJ
    (fun i hi => hM i (hS hi)) huM hv hμ
  have hneg : maxMod (fun z => -u z) 1 ≤ Real.exp (2 * L) := by
    apply maxMod_le zero_le_one
    intro z hz
    rw [norm_neg]
    exact (norm_le_maxMod hu.continuous hz).trans huM
  refine rank_from_separation hg hg0 hu hu0 hh hI hcard hS hr hrR
    (by rw [jet_center_norm hL hv]; linarith) hd hN ?_ hq hq1 hT hTq hbound
    (Real.exp_pos _).le (Real.exp_pos _).le htail ?_ (solve_cost_scaled hh hcost μ).2
  · exact fun _ hj' => common_exp_coeff hu.neg (by simp [hu0]) (by linarith) hneg hj'.le
  · intro w hw i hi
    exact peak_value_small hs hg hu hr (hrR.trans hr') hj hv
      (Complex.norm_eq_one_of_pow_eq_one (hI i i.property) hh.ne') hw (hM i i.property)
      (hlow i i.property hi)


/- ## Separating levels of the real parts -/

def highSet (I : Finset ℂ) (f : ℂ → ℝ) (a : ℝ) := I.filter fun i => a ≤ f i

theorem mem_highSet {I : Finset ℂ} {f : ℂ → ℝ} {a : ℝ} {i : ℂ} :
    i ∈ highSet I f a ↔ i ∈ I ∧ a ≤ f i := Finset.mem_filter

theorem gap_in_values (I : Finset ℂ) (f : ℂ → ℝ) {a b d : ℝ} (hd : 0 < d)
    (hb : a + ((highSet I f a).card + 1 : ℝ) * d ≤ b) :
    ∃ μ : ℝ, a ≤ μ ∧ μ ≤ b ∧ ∀ i ∈ I, μ ≤ f i ∨ f i ≤ μ - d := by
  let n := (highSet I f a).card
  by_contra! h
  have hx (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ∃ i ∈ I, f i < a + (j + 1 : ℝ) * d ∧ a + (j : ℝ) * d < f i := by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlo : a ≤ a + (j + 1 : ℝ) * d := le_add_of_nonneg_right (by positivity)
    have hhi : a + (j + 1 : ℝ) * d ≤ b := by
      refine le_trans ?_ hb
      change a + (j + 1 : ℝ) * d ≤ a + (n + 1 : ℝ) * d
      gcongr
    obtain ⟨i, hi, hi₁, hi₂⟩ := h _ hlo hhi
    exact ⟨i, hi, hi₁, by linarith⟩
  choose! c hc using hx
  have he : (Finset.range (n + 1)).card ≤ (highSet I f a).card := by
    apply Finset.card_le_card_of_injOn c
    · intro j hj
      obtain ⟨hi, _, hl⟩ := hc j hj
      exact mem_highSet.mpr ⟨hi, (le_add_of_nonneg_right (by positivity)).trans hl.le⟩
    · have hsep (i j : ℕ) (hi : i ∈ Finset.range (n + 1)) (hj : j ∈ Finset.range (n + 1))
          (hij : i < j) : f (c i) < f (c j) := by
        have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
        exact (hc i hi).2.1.trans_le ((add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hcast hd.le)).trans (hc j hj).2.2.le)
      intro i hi j hj he
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim ((hsep i j hi hj hlt).ne (congrArg f he))
      · exact heq
      · exact False.elim ((hsep j i hj hi hgt).ne (congrArg f he.symm))
  rw [Finset.card_range] at he
  exact Nat.not_succ_le_self n he

theorem select_high {I : Finset ℂ} {f : ℂ → ℝ} {a b d : ℝ} (hd : 0 < d)
    (hb : a + ((highSet I f a).card + 1 : ℝ) * d ≤ b) (hpeak : ∃ i ∈ I, b ≤ f i) :
    ∃ (S : Finset ℂ) (μ : ℝ), S ⊆ I ∧ S.Nonempty ∧ S ⊆ highSet I f a ∧
      a ≤ μ ∧ μ ≤ b ∧ (∀ i ∈ S, μ ≤ f i) ∧ (∀ i ∈ I, i ∉ S → f i ≤ μ - d) := by
  obtain ⟨μ, ha, hb', hsep⟩ := gap_in_values I f hd hb
  obtain ⟨i, hi, hf⟩ := hpeak
  have hμ := hb'.trans hf
  refine ⟨highSet I f μ, μ, Finset.filter_subset _ _, ⟨i, mem_highSet.mpr ⟨hi, hμ⟩⟩,
    ?_, ha, hb', fun _ h => (mem_highSet.mp h).2, ?_⟩
  · intro j hj
    obtain ⟨hj, h⟩ := mem_highSet.mp hj
    exact mem_highSet.mpr ⟨hj, ha.trans h⟩
  · intro j hj hn
    exact (hsep j hj).resolve_left fun h => hn (mem_highSet.mpr ⟨hj, h⟩)


/- ## The two scales of the rotation argument -/

theorem poly_exp_div_eventually (n : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, C * L ^ n ≤ Real.exp (L / c) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (poly_exp_eventually n (C * c ^ n))
  filter_upwards [eventually_ge_atTop (M * c)] with L hL
  have h := hM (L / c) ((le_div_iff₀ hc).mpr hL)
  rwa [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hc.ne'] at h

structure RotationScale (P : Polynomial ℂ) (L : ℝ) : Prop extends JetScale P L where
  logarithm : 4 ≤ Real.log L
  budget : 2200 * (Real.log L) ^ 5 ≤ L
  large : L ^ 60 ≤ Real.exp (L / 10)

theorem rotation_scale_eventually (P : Polynomial ℂ) :
    ∀ᶠ L : ℝ in atTop, RotationScale P L := by
  filter_upwards [jet_scale_eventually P, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    Real.tendsto_log_atTop.eventually (poly_exp_eventually 5 2200),
    poly_exp_div_eventually 60 1 (by norm_num : (0 : ℝ) < 10)] with L hs hl hb he
  have hL := hs.level
  rw [Real.exp_log (by linarith : 0 < L)] at hb
  rw [one_mul] at he
  exact ⟨hs, hl, hb, he⟩

theorem RotationScale.band {P : Polynomial ℂ} {L : ℝ} (s : RotationScale P L) :
    5 * logBand L ≤ L / 50 := by
  have h := s.logarithm
  have hb := s.budget
  unfold logBand
  linarith [pow_le_pow_right₀ (by linarith : 1 ≤ Real.log L) (by decide : 4 ≤ 5),
    show 0 ≤ Real.log L ^ 4 by positivity]

def nextCut (L X : ℝ) := X * Real.exp (-(5 * logBand L))

theorem next_cut_bounds {P : Polynomial ℂ} {L X : ℝ} {h : ℕ}
    (s : RotationScale P L) (hh : (h : ℝ) ≤ Real.exp (L / 100))
    (hx : Real.exp (L / 10) ≤ X) :
    (h : ℝ) ^ 3 ≤ nextCut L X ∧ nextCut L X ≤ X ∧
      X ≤ (2 : ℝ) ^ splitPower L * nextCut L X := by
  have hL := s.level
  have hp := (Real.exp_pos _).trans_le hx
  have ht : 0 ≤ logBand L := by unfold logBand; positivity
  unfold nextCut
  refine ⟨?_, mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr (by linarith)), ?_⟩
  · calc
      _ ≤ Real.exp (L / 100) ^ 3 := by gcongr
      _ ≤ Real.exp (L / 10) * Real.exp (-(5 * logBand L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        norm_num
        linarith [s.band]
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (split_power_lower L)
      (by positivity : 0 ≤ X * Real.exp (-(5 * logBand L))))
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem next_cut_gap {P : Polynomial ℂ} {L X D : ℝ} (s : RotationScale P L)
    (hx : 0 ≤ X) (hd : X * Real.exp (-(3 * logBand L)) ≤ D) :
    (L ^ 4 + 1) * (4 * (nextCut L X * L ^ 26)) ≤ D / 10 := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have hl : 1 ≤ L := by linarith
  have ht : 0 ≤ logBand L := by unfold logBand; positivity
  have hs : Real.exp (-(2 * logBand L)) ≤ 1 / L ^ 40 :=
    (Real.exp_le_exp.mpr (by linarith : -(2 * logBand L) ≤ -logBand L)).trans
      (small_band hp s.logarithm)
  have hb : 80 ≤ L ^ 10 := le_trans (by linarith : 80 ≤ L) (le_self_pow₀ hl (by decide))
  have h₁ := one_le_pow₀ (n := 4) hl
  have ha : (L ^ 4 + 1) * (4 * ((1 / L ^ 40) * L ^ 26)) ≤ 1 / 10 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ L ^ 4)]
  have he : nextCut L X = X * Real.exp (-(3 * logBand L)) * Real.exp (-(2 * logBand L)) := by
    rw [nextCut, mul_assoc, ← Real.exp_add]
    ring_nf
  rw [he]
  calc
    _ ≤ (L ^ 4 + 1) * (4 * (X * Real.exp (-(3 * logBand L)) * (1 / L ^ 40) * L ^ 26)) := by
      gcongr
    _ = X * Real.exp (-(3 * logBand L)) * ((L ^ 4 + 1) * (4 * ((1 / L ^ 40) * L ^ 26))) := by ring
    _ ≤ D * (1 / 10) := mul_le_mul hd ha (by positivity) ((by positivity : 0 ≤ X *
      Real.exp (-(3 * logBand L))).trans hd)
    _ = _ := by ring


theorem first_cut_gap {P : Polynomial ℂ} {L : ℝ} (s : RotationScale P L) :
    (L ^ 4 + 1) * (4 * (Real.exp (3 * L / 25) * L ^ 26)) ≤ Real.exp (2 * L / 5) := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have hl : 1 ≤ L := by linarith
  have h₁ : 8 ≤ L ^ 30 := le_trans (by linarith : 8 ≤ L) (le_self_pow₀ hl (by decide))
  calc
    _ ≤ (L ^ 4 + L ^ 4) * (4 * (Real.exp (3 * L / 25) * L ^ 26)) := by
      have h₂ := one_le_pow₀ (n := 4) hl
      gcongr
    _ = 8 * L ^ 30 * Real.exp (3 * L / 25) := by ring
    _ ≤ L ^ 30 * L ^ 30 * Real.exp (3 * L / 25) := by gcongr
    _ = L ^ 60 * Real.exp (3 * L / 25) := by ring
    _ ≤ Real.exp (L / 10) * Real.exp (3 * L / 25) := by
      exact mul_le_mul_of_nonneg_right s.large (by positivity)
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

theorem first_cut_errors {P : Polynomial ℂ} {L : ℝ} (s : RotationScale P L) :
    2 * Real.exp (2 * L / 5) + 3 * (Real.exp (3 * L / 25) * L ^ 26) ≤ Real.exp (L / 2) := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have h₁ := first_cut_gap s
  have h₂ : 1 ≤ L ^ 4 + 1 := le_add_of_nonneg_left (by positivity)
  have h₃ : 4 * (Real.exp (3 * L / 25) * L ^ 26) ≤ Real.exp (2 * L / 5) :=
    (le_mul_of_one_le_left (by positivity) h₂).trans h₁
  calc
    _ ≤ 3 * Real.exp (2 * L / 5) := by
      linarith [show 0 < Real.exp (3 * L / 25) * L ^ 26 by positivity]
    _ ≤ Real.exp (L / 10) * Real.exp (2 * L / 5) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (L / 10)]) (by positivity)
    _ = _ := by rw [← Real.exp_add]; ring_nf


theorem phase_radius_room {L : ℝ} (hL : 100 ≤ L) :
    phaseRadius L ≤ Real.exp (1 / L ^ 3) := by
  have hp : 0 < L := by linarith
  have h₂ : 2 ≤ L ^ 7 := le_trans (by linarith : 2 ≤ L) (le_self_pow₀ (by linarith) (by decide))
  have hh : 2 / L ^ 10 ≤ 1 / L ^ 3 := by field_simp; exact h₂
  unfold phaseRadius
  linarith [Real.add_one_le_exp (1 / L ^ 3)]

theorem phase_zero_bound {L r : ℝ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hL : 100 ≤ L) (hr : 0 ≤ r)
    (hM : maxMod g (r * Real.exp (1 / L ^ 3)) ≤ Real.exp (2 * L))
    {i : ℂ} (hi : ‖i‖ = 1) :
    maxMod (phase g 0 r i) (phaseRadius L) ≤ Real.exp (3 * L) := by
  apply maxMod_le (by unfold phaseRadius; positivity)
  intro z hz
  rw [phase, Pi.zero_apply, sub_zero]
  refine (norm_le_maxMod hg.continuous ?_).trans (hM.trans (Real.exp_le_exp.mpr (by linarith)))
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr, hi, mul_one]
  exact mul_le_mul_of_nonneg_left (hz.trans (phase_radius_room hL)) hr

structure ProjectionCircle (P : Polynomial ℂ) (g : ℂ → ℂ) (r L ζ : ℝ)
    (h : ℕ) (ω v : ℂ) (u : ℝ) (B : Finset ℕ) : Prop where
  radius : 1 ≤ r
  upper : r ≤ Real.exp L
  peak : Real.exp L ≤ maxMod g r
  outer : maxMod g (r * Real.exp (1 / L ^ 3)) ≤ Real.exp (2 * L)
  order : 0 < h
  size : (h : ℝ) ≤ Real.exp (L / 100)
  primitive : IsPrimitiveRoot ω h
  unit : ‖v‖ = 1
  attained : ∃ i ∈ rotations ω h, u ≤ (phase g 0 r i v).re
  cluster : ((highSet (rotations ω h) (fun i => (phase g 0 r i v).re)
    (u - 2 * Real.exp (2 * L / 5))).card : ℝ) ≤ L ^ 4
  residues : B ⊆ Finset.range h
  density : (B.card : ℝ) ≤ ζ * h
  projections : ∀ l ∈ Finset.range h \ B, ∀ z : ℂ, ‖z‖ ≤ r →
    ‖frequencyPart (taylorCoeff (productExp P g)) h l z‖ ≤ Real.exp (u - Real.exp (L / 2))

theorem ProjectionCircle.initial {P : Polynomial ℂ} {g : ℂ → ℂ} {r L ζ u : ℝ}
    {h : ℕ} {ω v : ℂ} {B : Finset ℕ} (c : ProjectionCircle P g r L ζ h ω v u B)
    (s : RotationScale P L) (hg : Differentiable ℂ g) (hg0 : g 0 = 0) :
    ∃ I ⊆ rotations ω h, I.Nonempty ∧ (I.card : ℝ) ≤ L ^ 4 ∧
      (rotRank I (active (taylorCoeff (productExp P g)) r (Real.exp (3 * L / 25))) : ℝ) ≤
        ζ * I.card := by
  let f := fun i => (phase g 0 r i v).re
  let X := Real.exp (3 * L / 25)
  let A := Real.exp (2 * L / 5)
  let J := X * L ^ 26
  have hL := s.level
  have hp : 0 < L := by linarith
  have ha : 0 < A := Real.exp_pos _
  have hj : 0 < J := by unfold J X; positivity
  have hc : ((highSet (rotations ω h) f (u - 2 * A)).card : ℝ) ≤ L ^ 4 := c.cluster
  have hb : u - 2 * A + ((highSet (rotations ω h) f (u - 2 * A)).card + 1 : ℝ) *
      (4 * J) ≤ u - A := by
    have hq : (L ^ 4 + 1) * (4 * J) ≤ A := first_cut_gap s
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 4 * J by positivity)]
  obtain ⟨i, hi, hi'⟩ := c.attained
  obtain ⟨I, μ, hI, hn, hsub, hμ, _, hkeep, hlow⟩ :=
    select_high (by positivity) hb ⟨i, hi, (show u - A ≤ u by linarith).trans hi'⟩
  have hm := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hc
  have hr := zero_le_one.trans c.radius
  have hhX : (h : ℝ) ^ 3 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) c.size _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    norm_num
    linarith
  refine ⟨I, hI, hn, hm, rank_of_peak_projections s.toJetScale hg hg0 hr c.upper c.order
    c.primitive hhX (le_refl J) hI hm c.residues c.density ?_ c.unit hkeep hlow ?_⟩
  · intro j hj'
    exact phase_zero_bound hg hL hr c.outer
      (Complex.norm_eq_one_of_pow_eq_one (rotations_pow c.primitive hj') c.order.ne')
  · intro l hl z hz
    have he : 2 * A + 3 * J ≤ Real.exp (L / 2) := first_cut_errors s
    exact (c.projections l hl z hz).trans (Real.exp_le_exp.mpr (by linarith))


/- ## Truncation after factoring out the common exponential -/

def splitOrder (L X : ℝ) := ⌈X / L ^ 3⌉₊

theorem split_order_bounds {L X : ℝ} (hL : 100 ≤ L) (hx : L ^ 60 ≤ X) :
    X / L ^ 3 ≤ (splitOrder L X : ℝ) ∧ (splitOrder L X : ℝ) ≤ X ∧
    (splitOrder L X : ℝ) * (2 + 3 * L) ≤ X / 2 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have ha : 1 ≤ X / L ^ 3 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ hl (by decide : 3 ≤ 60)).trans hx)
  have hb : (splitOrder L X : ℝ) ≤ 2 * (X / L ^ 3) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ X / L ^ 3)).le.trans (by linarith)
  have hc : 4 * (2 + 3 * L) ≤ L ^ 3 :=
    le_trans (by nlinarith : 4 * (2 + 3 * L) ≤ L ^ 2) (pow_le_pow_right₀ hl (by decide))
  have hd : (splitOrder L X : ℝ) * (2 + 3 * L) ≤ X / 2 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 + 3 * L)).trans ?_
    field_simp
    linarith
  exact ⟨Nat.le_ceil _, by nlinarith [Nat.cast_nonneg (α := ℝ) (splitOrder L X)], hd⟩

theorem truncation_bound {L X : ℝ} {N : ℕ} (hN : (N : ℝ) * (2 + 3 * L) ≤ X / 2) :
    (N : ℝ) * (N * (Real.exp (-X) * Real.exp (N * (3 * L)))) ≤ Real.exp (-(X / 2)) := by
  have hn : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc
    _ ≤ Real.exp N * (Real.exp N * (Real.exp (-X) * Real.exp (N * (3 * L)))) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith

theorem split_geometric_tail {L X D : ℝ} {N : ℕ} (hL : 100 ≤ L) (hN : X / L ^ 3 ≤ N) :
    Real.exp (L ^ 2 + 2 * D) * Real.exp (-(1 / L ^ 11)) ^ N *
      (1 - Real.exp (-(1 / L ^ 11)))⁻¹ ≤ Real.exp (L ^ 2 + 2 * D - X / L ^ 14 + L ^ 11) := by
  have hp : 0 < L := by linarith
  have hh := inv_exp_gap (show 0 < 1 / L ^ 11 by positivity)
  rw [one_div_one_div, add_comm] at hh
  have hq : Real.exp (-(1 / L ^ 11)) ^ N ≤ Real.exp (-(X / L ^ 14)) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    field_simp at hN ⊢
    linarith
  rw [sub_eq_add_neg _ (X / L ^ 14), Real.exp_add _ (L ^ 11), Real.exp_add _ (-(X / L ^ 14))]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity))
    (hh.trans (Real.add_one_le_exp _)) ?_ (by positivity)
  exact inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))


theorem exp_add_absorb {a b c : ℝ} (ha : a ≤ c - 1) (hb : b ≤ c - 1) :
    Real.exp a + Real.exp b ≤ Real.exp c := by
  calc
    _ ≤ Real.exp (c - 1) + Real.exp (c - 1) := by gcongr
    _ = Real.exp (c - 1) * 2 := by ring
    _ ≤ Real.exp (c - 1) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

theorem split_tail_cost {P : Polynomial ℂ} {L X D J μ : ℝ}
    (s : RotationScale P L) (hx : Real.exp (L / 10) ≤ X)
    (hd : D ≤ X * Real.exp (-(2 * logBand L))) (hj : J ≤ D) (hμ : -2 * D ≤ μ) :
    Real.exp (L ^ 2 + 2 * D) * Real.exp (-(1 / L ^ 11)) ^ splitOrder L X *
      (1 - Real.exp (-(1 / L ^ 11)))⁻¹ + (splitOrder L X : ℝ) *
      (splitOrder L X * (Real.exp (-X) * Real.exp (splitOrder L X * (3 * L)))) ≤
      Real.exp (μ - 3 * J) := by
  have hL := s.level
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hx' := (Real.exp_pos _).trans_le hx
  obtain ⟨hN, _, hN'⟩ := split_order_bounds hL (s.large.trans hx)
  have h₁ : L ^ 11 ≤ X / L ^ 15 := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact (pow_le_pow_right₀ hl (by decide : 11 + 15 ≤ 60)).trans (s.large.trans hx)
  have h₂ : D ≤ X / L ^ 15 := by
    have ht : 0 ≤ logBand L := by unfold logBand; positivity
    have hs : Real.exp (-(2 * logBand L)) ≤ 1 / L ^ 15 :=
      (Real.exp_le_exp.mpr (by linarith : -(2 * logBand L) ≤ -logBand L)).trans
        ((small_band hp s.logarithm).trans (one_div_le_one_div_of_le
          (by positivity) (pow_le_pow_right₀ hl (by decide : 15 ≤ 40))))
    exact hd.trans ((mul_le_mul_of_nonneg_left hs hx'.le).trans (by rw [← mul_div_assoc, mul_one]))
  have h₃ : 100 * (X / L ^ 15) ≤ X / L ^ 14 := by field_simp; linarith
  have h₄ : X / L ^ 14 ≤ X := div_le_self hx'.le (one_le_pow₀ hl)
  have h₅ : 1 ≤ L ^ 11 := one_le_pow₀ hl
  have h₆ : L ^ 2 ≤ L ^ 11 := pow_le_pow_right₀ hl (by decide)
  refine (add_le_add (split_geometric_tail hL hN) (truncation_bound hN')).trans ?_
  exact exp_add_absorb (by linarith) (by linarith)


theorem normalized_circle_bound {P : Polynomial ℂ} {g u : ℂ → ℂ} {r L D : ℝ}
    {I : Finset ℂ} (s : JetScale P L) (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    (hr : 0 ≤ r) (hr' : r ≤ Real.exp L) (hi : ∀ i ∈ I, ‖i‖ = 1)
    (hM : ∀ i ∈ I, maxMod (phase g u r i) (phaseRadius L) ≤ 2 * D) (i : I) :
    maxMod (fun z => normalizedValues P g u r I z i) (Real.exp (1 / L ^ 11)) ≤
      Real.exp (L ^ 2 + 2 * D) := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have h₁ : jetRadius L ≤ phaseRadius L := by
    unfold jetRadius phaseRadius
    gcongr
    norm_num
  apply maxMod_le (Real.exp_pos _).le
  intro z hz
  have hzr := hz.trans ((jet_radius_exp hL).trans h₁)
  have hv := (norm_le_maxMod (phase_entire hg hu r i.val).continuous hzr).trans
    (hM i i.property)
  rw [normalizedValues, norm_mul, Complex.norm_exp, Real.exp_add]
  refine mul_le_mul (s.poly _ ?_) (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hv))
    (Real.exp_pos _).le (Real.exp_pos _).le
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr, hi i i.property, mul_one]
  exact mul_le_mul hr' (hzr.trans (phase_radius_le hL)) (norm_nonneg _) (Real.exp_pos _).le

structure SplitCircle (g u : ℂ → ℂ) (I : Finset ℂ) (r₀ L X r D m : ℝ) (v : ℂ) : Prop where
  radius : 1 ≤ r
  smaller : r ≤ r₀
  lower : X * Real.exp (-(3 * logBand L)) ≤ D
  upper : D ≤ X * Real.exp (-(2 * logBand L))
  entire : Differentiable ℂ u
  origin : u 0 = 0
  common : maxMod u 1 ≤ Real.exp (2 * L)
  differences : ∀ i ∈ I, maxMod (phase g u r i) (phaseRadius L) ≤ 2 * D
  unit : ‖v‖ = 1
  positive : 0 ≤ m
  peak : ∃ i ∈ I, m ≤ (phase g u r i v).re
  half : 2 * (highSet I (fun i => (phase g u r i v).re) (m - D / 5)).card ≤ I.card

theorem split_select {P : Polynomial ℂ} {g u : ℂ → ℂ} {I : Finset ℂ} {r₀ L X r D m : ℝ}
    {v : ℂ} (s : RotationScale P L) (c : SplitCircle g u I r₀ L X r D m v)
    (hx : 0 < X) (hm : (I.card : ℝ) ≤ L ^ 4) :
    ∃ (S : Finset ℂ) (μ : ℝ), S ⊆ I ∧ S.Nonempty ∧ 2 * S.card ≤ I.card ∧
      -2 * D ≤ μ ∧ (∀ i ∈ S, μ ≤ (phase g u r i v).re) ∧
      (∀ i ∈ I, i ∉ S → (phase g u r i v).re ≤ μ - 4 * (nextCut L X * L ^ 26)) := by
  let f := fun i => (phase g u r i v).re
  let J := nextCut L X * L ^ 26
  have hL := s.level
  have hp : 0 < L := by linarith
  have hj : 0 < J := by unfold J nextCut; positivity
  have hd := lt_of_lt_of_le (by positivity) c.lower
  have hcard : ((highSet I f (m - D / 5)).card : ℝ) ≤ L ^ 4 :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hm
  have hb : m - D / 5 + ((highSet I f (m - D / 5)).card + 1 : ℝ) * (4 * J) ≤ m - D / 10 := by
    have hq : (L ^ 4 + 1) * (4 * J) ≤ D / 10 := next_cut_gap s hx.le c.lower
    linarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4 * J)]
  obtain ⟨i, hi, hi'⟩ := c.peak
  obtain ⟨S, μ, hS, hn, hsub, hμ, _, hkeep, hlow⟩ :=
    select_high (by positivity) hb ⟨i, hi, (show m - D / 10 ≤ m by linarith).trans hi'⟩
  exact ⟨S, μ, hS, hn, (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans c.half,
    by linarith [c.positive], hkeep, hlow⟩


theorem split_circle_rank {P : Polynomial ℂ} {g u : ℂ → ℂ} {I : Finset ℂ}
    {r₀ L X r D m : ℝ} {v : ℂ} {h : ℕ}
    (s : RotationScale P L) (c : SplitCircle g u I r₀ L X r D m v)
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hx : Real.exp (L / 10) ≤ X) (hx' : X ≤ Real.exp (3 * L / 25)) (hr' : r₀ ≤ Real.exp L)
    (hh : 0 < h) (hh' : (h : ℝ) ≤ Real.exp (L / 100))
    (hi : ∀ i ∈ I, i ^ h = 1) (hcard : I.card ≤ h) (hm : (I.card : ℝ) ≤ L ^ 4) :
    ∃ (S : Finset ℂ) (Y : ℝ) (h : S ⊆ I), S.Nonempty ∧ 2 * S.card ≤ I.card ∧
      Y ≤ X ∧ X ≤ (2 : ℝ) ^ splitPower L * Y ∧
      rotRank S (active (taylorCoeff (productExp P g)) r₀ Y) ≤
        Module.finrank ℂ (supportedRows h (active (taylorCoeff (productExp P g)) r₀ X)) := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have hx₀ := (Real.exp_pos _).trans_le hx
  obtain ⟨S, μ, hS, hn, hhalf, hμ, hkeep, hlow⟩ := split_select s c hx₀ hm
  obtain ⟨hy, hy', hy''⟩ := next_cut_bounds s hh' hx
  have hr := zero_le_one.trans c.radius
  have hr₀ := hr'.trans (le_mul_of_one_le_left (Real.exp_pos _).le c.radius)
  have hnorm (i) (hii : i ∈ I) := Complex.norm_eq_one_of_pow_eq_one (hi i hii) hh.ne'
  have hJ : nextCut L X * L ^ 26 ≤ D := by
    have hq := next_cut_gap s hx₀.le c.lower
    have h₁ : 1 ≤ L ^ 4 + 1 := le_add_of_nonneg_left (by positivity)
    have h₂ : 0 < nextCut L X * L ^ 26 := by unfold nextCut; positivity
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ 4 * (nextCut L X * L ^ 26)) h₁]
  have ht : 0 ≤ logBand L := by unfold logBand; positivity
  have hd : D ≤ Real.exp (3 * L / 25) := c.upper.trans
    ((mul_le_of_le_one_right hx₀.le (Real.exp_le_one_iff.mpr (by linarith))).trans hx')
  have hd' : 2 * D ≤ Real.exp (3 * L) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (3 * L / 25) :=
        mul_le_mul_of_nonneg_left hd (by norm_num) |>.trans
          (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity))
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hsmall := split_tail_cost s hx c.upper hJ hμ
  have hb := normalized_circle_bound s.toJetScale hg c.entire hr (c.smaller.trans hr')
    hnorm c.differences
  have hN := (split_order_bounds hL (s.large.trans hx)).2.1
  refine ⟨S, nextCut L X, hS, hn, hhalf, hy', hy'',
    rank_of_peak_separation s.toJetScale hg hg0 c.entire c.origin hr c.smaller hr' hr₀ hh hy
      le_rfl hi hcard hS ((Nat.cast_le.mpr (Finset.card_le_card hS)).trans hm)
      (fun i hi' => (c.differences i hi').trans hd') c.common c.unit hkeep hlow hN
      (Real.exp_pos _).le ?_ (Real.exp_pos _ ) ?_ hb hsmall⟩
  · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

def SplitSelection (g : ℂ → ℂ) (r₀ L : ℝ) : Prop :=
  ∀ (I : Finset ℂ), I.Nonempty → (∀ i ∈ I, ‖i‖ = 1) → ∀ X : ℝ,
    Real.exp (L / 10) ≤ X → X ≤ Real.exp (3 * L / 25) →
    ¬SmallDifferences g I r₀ (X * Real.exp (-logBand L)) →
    ∃ (u : ℂ → ℂ) (r D m : ℝ) (v : ℂ), SplitCircle g u I r₀ L X r D m v

theorem ProjectionCircle.ranks {P : Polynomial ℂ} {g : ℂ → ℂ} {r L ζ u : ℝ}
    {h : ℕ} {ω v : ℂ} {B : Finset ℕ} (c : ProjectionCircle P g r L ζ h ω v u B)
    (s : RotationScale P L) (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hsplit : SplitSelection g r L) : ∃ I, CircleRanks P g r L ζ h I := by
  obtain ⟨J, hj, hn, hm, hr⟩ := c.initial s hg hg0
  have hL := s.level
  have hroots : ∀ i ∈ J, i ^ h = 1 := fun i hi => rotations_pow c.primitive (hj hi)
  refine ⟨J, c.radius, c.peak, c.outer, c.order,
    c.size.trans (Real.exp_le_exp.mpr (by linarith)), hn, hm, hroots, hr, ?_⟩
  intro I X hc hfar
  have hi : ∀ i ∈ I, i ^ h = 1 := fun i hi => hroots i (hc.sub hi)
  have hx := hc.lower (Real.exp_pos _).le
  obtain ⟨w, R, D, m, z, ht⟩ := hsplit I hc.nonempty
    (fun i hi' => Complex.norm_eq_one_of_pow_eq_one (hi i hi') c.order.ne') X hx hc.upper hfar
  exact split_circle_rank s ht hg hg0 hx hc.upper c.upper c.order c.size hi
    ((Finset.card_le_card (hc.sub.trans hj)).trans_eq (rotations_card c.primitive))
    ((Nat.cast_le.mpr (Finset.card_le_card hc.sub)).trans hm)


/- ## Maximum modulus on logarithmic circles -/

theorem maxMod_sphere {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ C) : maxMod f r ≤ C := by
  apply maxMod_le hr
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall hf.diffContOnCl
    (fun w hw => h w (mem_sphere_zero_iff_norm.mp (Metric.frontier_closedBall_subset_sphere hw)))
    (subset_closure (mem_closedBall_zero_iff.mpr hz))

theorem scaled_unit {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = r) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ z = (r : ℂ) * w := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact ⟨z / (r : ℂ), by rw [norm_div, Complex.norm_of_nonneg hr.le, hz, div_self hr.ne'],
    (mul_div_cancel₀ z hr').symm⟩

theorem maxMod_sphere_attained {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, ‖z‖ = r ∧ ‖f z‖ = maxMod f r := by
  have hn : (Metric.sphere (0 : ℂ) r).Nonempty :=
    ⟨r, mem_sphere_zero_iff_norm.mpr (Complex.norm_of_nonneg hr.le)⟩
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hn hf.continuous.norm.continuousOn
  have hzr := mem_sphere_zero_iff_norm.mp hz
  exact ⟨z, hzr, le_antisymm (norm_le_maxMod hf.continuous hzr.le)
    (maxMod_sphere hf hr.le fun w hw => hm (mem_sphere_zero_iff_norm.mpr hw))⟩

theorem continuous_log_radius {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Continuous fun t : ℝ => maxMod f (Real.exp t) := by
  have hf' := hf.continuous
  let H := fun (t : ℝ) (z : ℂ) => ‖f ((Real.exp t : ℂ) * z)‖
  have hc : Continuous ↿H := by
    change Continuous fun x : ℝ × ℂ => ‖f ((Real.exp x.1 : ℂ) * x.2)‖
    fun_prop
  have hn : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  have he (t : ℝ) : maxMod f (Real.exp t) = sSup (H t '' Metric.sphere 0 1) := by
    have hc' : Continuous (H t) := by unfold H; fun_prop
    obtain ⟨z, hz, he, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_sSup_image_eq_and_ge hn
      hc'.continuousOn
    rw [he]
    apply le_antisymm
    · refine maxMod_sphere hf (Real.exp_pos _).le ?_
      intro w hw
      obtain ⟨v, hv, rfl⟩ := scaled_unit (Real.exp_pos t) hw
      exact hm v (mem_sphere_zero_iff_norm.mpr hv)
    · apply norm_le_maxMod hf.continuous
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mem_sphere_zero_iff_norm.mp hz,
        mul_one]
  rw [funext he]
  exact (isCompact_sphere (0 : ℂ) 1).continuous_sSup hc

theorem three_circles {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {x y t A B : ℝ} (hxy : x < y) (hxt : x ≤ t) (hty : t ≤ y)
    (hx : maxMod f (Real.exp x) ≤ Real.exp A) (hy : maxMod f (Real.exp y) ≤ Real.exp B) :
    maxMod f (Real.exp t) ≤ Real.exp (A + (B - A) * ((t - x) / (y - x))) := by
  apply maxMod_le (Real.exp_pos _).le
  intro z hz
  let F := fun w : ℂ => f (z * Complex.exp (w - t))
  have hd : Differentiable ℂ F := hf.comp (differentiable_const _ |>.mul
    ((differentiable_id.sub (differentiable_const _)).cexp))
  have hb (w : ℂ) (a : ℝ) (hw : w.re ≤ a) : ‖F w‖ ≤ maxMod f (Real.exp a) := by
    apply norm_le_maxMod hf.continuous
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := F) (z := (t : ℂ)) (a := Real.exp A) (b := Real.exp B) hxy
    (show t ∈ Icc x y from ⟨hxt, hty⟩) hd.diffContOnCl
    ⟨Real.exp B, by rintro _ ⟨w, hw, rfl⟩; exact (hb w y hw.2).trans hy⟩
    (fun w hw => (hb w x (le_of_eq hw)).trans hx) (fun w hw => (hb w y (le_of_eq hw)).trans hy)
  rw [Complex.ofReal_re, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h
  have he : F (t : ℂ) = f z := by simp [F]
  rw [he] at h
  exact h.trans_eq (congrArg Real.exp (by ring))


/-- Pairs of rotated functions and their common maximum modulus. -/
def rotDiff (g : ℂ → ℂ) (i j z : ℂ) := g (i * z) - g (j * z)

theorem rotDiff_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) (i j : ℂ) :
    Differentiable ℂ (rotDiff g i j) :=
  (hg.comp (differentiable_id.const_mul i)).sub (hg.comp (differentiable_id.const_mul j))

def rotDomain (I : Finset ℂ) : Set ((ℂ × ℂ) × ℂ) :=
  ((I : Set ℂ) ×ˢ (I : Set ℂ)) ×ˢ Metric.sphere 0 1

theorem rotDomain_compact (I : Finset ℂ) : IsCompact (rotDomain I) :=
  (I.finite_toSet.isCompact.prod I.finite_toSet.isCompact).prod (isCompact_sphere _ _)

theorem rotDomain_nonempty {I : Finset ℂ} (hi : I.Nonempty) : (rotDomain I).Nonempty := by
  obtain ⟨i, hii⟩ := hi
  exact ⟨((i, i), 1), ⟨hii, hii⟩, mem_sphere_zero_iff_norm.mpr norm_one⟩

def rotValue (g : ℂ → ℂ) (t : ℝ) (p : (ℂ × ℂ) × ℂ) :=
  ‖rotDiff g p.1.1 p.1.2 ((Real.exp t : ℂ) * p.2)‖

def rotDiameter (g : ℂ → ℂ) (I : Finset ℂ) (t : ℝ) :=
  sSup (rotValue g t '' rotDomain I)

theorem rotDiameter_continuous {g : ℂ → ℂ} (hg : Continuous g) (I : Finset ℂ) :
    Continuous (rotDiameter g I) := by
  apply (rotDomain_compact I).continuous_sSup (f := rotValue g)
  change Continuous fun x : ℝ × ((ℂ × ℂ) × ℂ) => rotValue g x.1 x.2
  unfold rotValue rotDiff
  fun_prop

theorem rotDiameter_attained {g : ℂ → ℂ} {I : Finset ℂ} (hg : Continuous g)
    (hi : I.Nonempty) (t : ℝ) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ z : ℂ, ‖z‖ = Real.exp t ∧
      ‖rotDiff g i j z‖ = rotDiameter g I t := by
  have hc : Continuous (rotValue g t) := by unfold rotValue rotDiff; fun_prop
  obtain ⟨⟨⟨i, j⟩, v⟩, ⟨⟨hi, hj⟩, hv⟩, he, _⟩ :=
    (rotDomain_compact I).exists_sSup_image_eq_and_ge (rotDomain_nonempty hi) hc.continuousOn
  refine ⟨i, hi, j, hj, (Real.exp t : ℂ) * v, ?_, he.symm⟩
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    mem_sphere_zero_iff_norm.mp (show v ∈ Metric.sphere (0 : ℂ) 1 from hv), mul_one]

theorem le_rotDiameter {g : ℂ → ℂ} {I : Finset ℂ} (hg : Continuous g) (t : ℝ) :
    SmallDifferences g I (Real.exp t) (rotDiameter g I t) := by
  intro i hi j hj z hz
  obtain ⟨v, hv, rfl⟩ := scaled_unit (Real.exp_pos t) hz
  have hc : Continuous (rotValue g t) := by unfold rotValue rotDiff; fun_prop
  exact le_csSup ((rotDomain_compact I).bddAbove_image hc.continuousOn)
    ⟨((i, j), v), ⟨⟨hi, hj⟩, mem_sphere_zero_iff_norm.mpr hv⟩, rfl⟩

theorem rotDiameter_le_iff {g : ℂ → ℂ} {I : Finset ℂ} {t C : ℝ} (hg : Differentiable ℂ g)
    (hi : I.Nonempty) : rotDiameter g I t ≤ C ↔
      ∀ i ∈ I, ∀ j ∈ I, maxMod (rotDiff g i j) (Real.exp t) ≤ C := by
  constructor
  · intro h i hi' j hj
    exact maxMod_sphere (rotDiff_entire hg i j) (Real.exp_pos _).le
      (fun z hz => (le_rotDiameter hg.continuous t i hi' j hj z hz).trans h)
  · intro h
    obtain ⟨i, hi', j, hj, z, hz, he⟩ := rotDiameter_attained hg.continuous hi t
    exact he.symm.trans_le ((norm_le_maxMod (rotDiff_entire hg i j).continuous hz.le).trans
      (h i hi' j hj))

theorem rotDiameter_mono {g : ℂ → ℂ} {I : Finset ℂ} (hg : Differentiable ℂ g)
    (hi : I.Nonempty) : Monotone (rotDiameter g I) := by
  intro s t hst
  refine (rotDiameter_le_iff hg hi).mpr fun i hi' j hj => ?_
  exact (maxMod_mono (rotDiff_entire hg i j).continuous (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hst)).trans ((rotDiameter_le_iff hg hi).mp le_rfl i hi' j hj)


def LogInterpolation (F : ℝ → ℝ) : Prop :=
  ∀ {x y t A B : ℝ}, x < y → x ≤ t → t ≤ y → F x ≤ Real.exp A → F y ≤ Real.exp B →
    F t ≤ Real.exp (A + (B - A) * ((t - x) / (y - x)))

theorem rotDiameter_interpolation {g : ℂ → ℂ} {I : Finset ℂ}
    (hg : Differentiable ℂ g) (hi : I.Nonempty) : LogInterpolation (rotDiameter g I) := by
  intro x y t A B hxy hxt hty hx hy
  refine (rotDiameter_le_iff hg hi).mpr fun i hi' j hj => ?_
  exact three_circles (rotDiff_entire hg i j) hxy hxt hty
    ((rotDiameter_le_iff hg hi).mp hx i hi' j hj) ((rotDiameter_le_iff hg hi).mp hy i hi' j hj)

theorem LogInterpolation.slope_le {F : ℝ → ℝ} (h : LogInterpolation F)
    {x y z A B C : ℝ} (hxy : x < y) (hyz : y ≤ z)
    (hx : F x ≤ Real.exp A) (hy : Real.exp B ≤ F y) (hz : F z ≤ Real.exp C) :
    (B - A) / (y - x) ≤ (C - A) / (z - x) := by
  have hxz := hxy.trans_le hyz
  have h₁ := Real.exp_le_exp.mp (hy.trans (h hxz hxy.le hyz hx hz))
  rw [div_le_iff₀ (by linarith : 0 < y - x)]
  rw [div_mul_eq_mul_div]
  rw [← mul_div_assoc] at h₁
  linarith

theorem LogInterpolation.line {F : ℝ → ℝ} (h : LogInterpolation F) {x y t A B : ℝ}
    (hxy : x < y) (hxt : x ≤ t) (hty : t ≤ y) (hx : F x ≤ Real.exp A)
    (hy : F y ≤ Real.exp B) :
    F t ≤ Real.exp (A + ((B - A) / (y - x)) * (t - x)) := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact h hxy hxt hty hx hy

theorem outer_slope {L b x A : ℝ} (hp : 0 < L) (hxb : x ≤ b) (ha : 0 ≤ A) :
    (3 * L - A) / (b + 1 / L ^ 3 - x) ≤ 3 * L ^ 4 := by
  have hpos : 0 < 1 / L ^ 3 := by positivity
  rw [div_le_iff₀ (by linarith : 0 < b + 1 / L ^ 3 - x)]
  have h := mul_le_mul_of_nonneg_left (by linarith : 1 / L ^ 3 ≤ b + 1 / L ^ 3 - x)
    (by positivity : 0 ≤ 3 * L ^ 4)
  refine le_trans ?_ h
  rw [show 3 * L ^ 4 * (1 / L ^ 3) = 3 * L by field_simp]
  linarith

theorem LogInterpolation.outer {F : ℝ → ℝ} (h : LogInterpolation F) {L b x A : ℝ}
    (hL : 100 ≤ L) (hxb : x ≤ b) (ha : 0 ≤ A) (hx : F x ≤ Real.exp A)
    (hb : F (b + 1 / L ^ 3) ≤ Real.exp (3 * L)) :
    F (x + 2 / L ^ 10) ≤ 2 * Real.exp A := by
  have hp : 0 < L := by linarith
  have hl : 1 ≤ L := by linarith
  have h₂ : 2 ≤ L ^ 7 := le_trans (by linarith : 2 ≤ L) (le_self_pow₀ hl (by decide))
  have hsmall : 2 / L ^ 10 ≤ 1 / L ^ 3 := by field_simp; exact h₂
  have hpos : 0 < 1 / L ^ 3 := by positivity
  have hxb' : x < b + 1 / L ^ 3 := by linarith
  have hs := outer_slope hp hxb ha
  have h₁ : 3 * L ^ 4 * (2 / L ^ 10) ≤ 1 / 2 := by
    have h₃ : 12 ≤ L ^ 6 := le_trans (by linarith : 12 ≤ L) (le_self_pow₀ hl (by decide))
    field_simp
    linarith
  have ht := h.line hxb' (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / L ^ 10))
    (by linarith) hx hb
  rw [add_sub_cancel_left] at ht
  refine ht.trans ?_
  calc
    _ ≤ Real.exp (A + 1 / 2) := Real.exp_le_exp.mpr (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right hs (by positivity)).trans h₁))
    _ ≤ _ := by
      rw [Real.exp_add, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by
        linarith [exp_small_increment (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl]) (by positivity)


/- ## A regular part of a prescribed band of values -/

def bandCount (L : ℝ) := ⌈100000000 * Real.log L⌉₊
def bandRatio : ℝ := 1 + 1 / 1000000

theorem band_count_length {L : ℝ} (hl : 10000 ≤ Real.log L) :
    ((bandCount L : ℝ) + 1) * 1000 ≤ logBand L := by
  have hh : (bandCount L : ℝ) < 100000000 * Real.log L + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h₁ : (10000 : ℝ) ^ 3 ≤ Real.log L ^ 3 := by gcongr
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ Real.log L)
  unfold logBand
  linarith

theorem band_count_ratio {L : ℝ} (hL : 1 ≤ L) : L ^ 8 ≤ bandRatio ^ bandCount L := by
  have hp : 0 < L := by linarith
  have h₁ : 100000000 * Real.log L ≤ (bandCount L : ℝ) := Nat.le_ceil _
  have h₂ : Real.exp (1 / 10000000) ≤ bandRatio := by
    unfold bandRatio
    refine (exp_small_increment (by norm_num) (by norm_num)).trans ?_
    norm_num
  calc
    L ^ 8 = Real.exp ((8 : ℕ) * Real.log L) := by rw [Real.exp_nat_mul, Real.exp_log hp]
    _ ≤ Real.exp ((bandCount L : ℝ) * (1 / 10000000)) := by
      rw [Real.exp_le_exp]
      norm_num
      linarith [Real.log_nonneg hL]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h₂ _

theorem consecutive_widths {L : ℝ} (hL : 100 ≤ L) (d : ℕ → ℝ) (h₀ : d 0 ≤ L)
    (hn : 1 / L ^ 5 ≤ d (bandCount L)) :
    ∃ j < bandCount L, d j ≤ bandRatio * d (j + 1) := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hb : 0 < bandRatio := by unfold bandRatio; norm_num
  by_contra! h
  have he (j : ℕ) (hj : j ≤ bandCount L) : bandRatio ^ j * d j ≤ d 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h j hj).le (by positivity)).trans
        (ih (Nat.le_of_succ_le hj))
  have hlt : L < L ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  apply hlt.not_ge
  calc
    L ^ 3 = L ^ 8 * (1 / L ^ 5) := by field_simp
    _ ≤ bandRatio ^ bandCount L * d (bandCount L) :=
      mul_le_mul (band_count_ratio hl) hn (by positivity) (by positivity)
    _ ≤ L := (he _ le_rfl).trans h₀


theorem log_last_width {L b x y A : ℝ} {F : ℝ → ℝ} (h : LogInterpolation F)
    (hL : 100 ≤ L) (hxy : x < y) (hy : y ≤ b) (ha : 0 ≤ A)
    (hx : F x ≤ Real.exp A) (hy' : Real.exp (A + 1000) ≤ F y)
    (hb : F (b + 1 / L ^ 3) ≤ Real.exp (3 * L)) :
    1 / L ^ 5 ≤ y - x := by
  have hp : 0 < L := by linarith
  have h₀ : 0 < 1 / L ^ 3 := by positivity
  have hs := (h.slope_le hxy (by linarith : y ≤ b + 1 / L ^ 3) hx hy' hb).trans
    (outer_slope hp (hxy.le.trans hy) ha)
  rw [div_le_iff₀ (sub_pos.mpr hxy)] at hs
  rw [div_le_iff₀ (by positivity : 0 < L ^ 5)]
  have hq : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hxy.le)]

structure BandTriple (F : ℝ → ℝ) (x t y C : ℝ) : Prop where
  xt : x < t
  ty : t < y
  widths : t - x ≤ bandRatio * (y - t)
  left : F x = Real.exp (C - 1000)
  center : F t = Real.exp C
  right : F y = Real.exp (C + 1000)

theorem select_band_triple {L b A : ℝ} {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (h : LogInterpolation F) (hL : 100 ≤ L) (hl : 10000 ≤ Real.log L)
    (hb : 0 ≤ b) (hb' : b ≤ L) (ha : 0 ≤ A)
    (h₀ : F 0 ≤ Real.exp A) (h₁ : Real.exp (A + logBand L) ≤ F b)
    (h₂ : F (b + 1 / L ^ 3) ≤ Real.exp (3 * L)) :
    ∃ x t y C : ℝ, 0 ≤ x ∧ y ≤ b ∧ A ≤ C ∧ C ≤ A + logBand L ∧ BandTriple F x t y C := by
  let V := fun j : ℕ => A + j * (1000 : ℝ)
  have hv (j : ℕ) (hj : j ≤ bandCount L + 1) : A ≤ V j ∧ V j ≤ A + logBand L := by
    have he : (j : ℝ) ≤ (bandCount L : ℝ) + 1 := by exact_mod_cast hj
    unfold V
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith [band_count_length hl]⟩
  have hx (j : ℕ) (hj : j ≤ bandCount L + 1) :
      ∃ x ∈ Icc (0 : ℝ) b, F x = Real.exp (V j) := by
    obtain ⟨ha', hb''⟩ := hv j hj
    exact intermediate_value_Icc hb hc.continuousOn
      ⟨h₀.trans (Real.exp_le_exp.mpr ha'), (Real.exp_le_exp.mpr hb'').trans h₁⟩
  choose! t ht using hx
  have hn (j : ℕ) (hj : j ≤ bandCount L) : t j < t (j + 1) := by
    apply lt_of_not_ge
    intro hge
    have hle := hm hge
    rw [(ht _ (Nat.succ_le_succ hj)).2, (ht _ (by omega)).2, Real.exp_le_exp] at hle
    unfold V at hle
    push_cast at hle
    linarith
  have hv' (j : ℕ) : V (j + 1) = V j + 1000 := by unfold V; push_cast; ring
  let d := fun j => t (j + 1) - t j
  have hd₀ : d 0 ≤ L := by
    unfold d
    linarith [(ht 0 (by omega)).1.1, (ht (0 + 1) (by omega)).1.2]
  have hdn : 1 / L ^ 5 ≤ d (bandCount L) := by
    apply log_last_width h hL (hn _ le_rfl) (ht _ le_rfl).1.2
      (ha.trans (hv (bandCount L) (by omega)).1) (ht _ (by omega)).2.le _ h₂
    rw [← hv', (ht _ le_rfl).2]
  obtain ⟨j, hj, hd⟩ := consecutive_widths hL d hd₀ hdn
  obtain ⟨ha', hb''⟩ := hv (j + 1) (by omega)
  refine ⟨t j, t (j + 1), t (j + 1 + 1), V (j + 1), (ht _ (by omega)).1.1,
    (ht _ (by omega)).1.2, ha', hb'', hn _ hj.le, hn _ hj, hd, ?_,
    (ht _ (by omega)).2, ?_⟩
  · rw [hv', add_sub_cancel_right, (ht _ (by omega)).2]
  · rw [← hv', (ht _ (by omega)).2]


theorem BandTriple.bound {F : ℝ → ℝ} {x t y C : ℝ} (a : BandTriple F x t y C)
    (h : LogInterpolation F) {u : ℝ} (hu : |u| ≤ 500) :
    F (t + ((t - x) / 1000) * u) ≤ Real.exp (C + u + 1 / 1000) := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  have hxt := a.xt
  have hty := a.ty
  have hw := a.widths
  unfold bandRatio at hw
  have hx : x ≤ t + ((t - x) / 1000) * u := by
    nlinarith [mul_le_mul_of_nonneg_left hu₁ (sub_nonneg.mpr hxt.le)]
  have hy : t + ((t - x) / 1000) * u ≤ y := by
    nlinarith [mul_le_mul_of_nonneg_left hu₂ (sub_nonneg.mpr hxt.le)]
  rcases le_total u 0 with hneg | hpos
  · have ht : t + ((t - x) / 1000) * u ≤ t := by nlinarith
    refine (h.line hxt hx ht a.left.le a.center.le).trans (Real.exp_le_exp.mpr ?_)
    have he : (C - 1000) + (C - (C - 1000)) / (t - x) *
        (t + ((t - x) / 1000) * u - x) = C + u := by
      field_simp [sub_ne_zero.mpr hxt.ne']
      ring
    linarith
  · have ht : t ≤ t + ((t - x) / 1000) * u := by nlinarith
    refine (h.line hty ht hy a.center.le a.right.le).trans (Real.exp_le_exp.mpr ?_)
    rw [add_sub_cancel_left, add_sub_cancel_left, div_mul_eq_mul_div]
    have he : 1000 * ((t - x) / 1000 * u) / (y - t) ≤ (1 + 1 / 1000000) * u := by
      rw [div_le_iff₀ (sub_pos.mpr hty)]
      linarith [mul_le_mul_of_nonneg_right hw hpos]
    linarith

theorem regular_band {L b A : ℝ} {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (h : LogInterpolation F) (hL : 100 ≤ L) (hl : 10000 ≤ Real.log L)
    (hb : 0 ≤ b) (hb' : b ≤ L) (ha : 0 ≤ A)
    (h₀ : F 0 ≤ Real.exp A) (h₁ : Real.exp (A + logBand L) ≤ F b)
    (h₂ : F (b + 1 / L ^ 3) ≤ Real.exp (3 * L)) :
    ∃ t C d : ℝ, 0 ≤ t ∧ t ≤ b ∧ A ≤ C ∧ C ≤ A + logBand L ∧ F t = Real.exp C ∧
      (∀ u : ℝ, |u| ≤ 500 → F (t + d * u) ≤ Real.exp (C + u + 1 / 1000)) ∧
      F (t + 2 / L ^ 10) ≤ 2 * Real.exp C := by
  obtain ⟨x, t, y, C, hx, hy, ha', hc', a⟩ := select_band_triple hc hm h hL hl hb hb' ha h₀ h₁ h₂
  have ht := a.ty.le.trans hy
  exact ⟨t, C, (t - x) / 1000, hx.trans a.xt.le, ht, ha', hc', a.center,
    fun _ hu => a.bound h hu, h.outer hL ht (ha.trans ha') a.center.le h₂⟩


/- ## Rotation through opposite phases -/

def logShift (z : ℂ) (d : ℝ) (w : ℂ) := z * Complex.exp ((d : ℂ) * w)

def compensated (f : ℂ → ℂ) (z : ℂ) (d : ℝ) (w : ℂ) :=
  Complex.exp (-w) * f (logShift z d w)

theorem logShift_norm {z : ℂ} {t : ℝ} (hz : ‖z‖ = Real.exp t) (d : ℝ) (w : ℂ) :
    ‖logShift z d w‖ = Real.exp (t + d * w.re) := by
  rw [logShift, norm_mul, hz, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Real.exp_add]

theorem compensated_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) (d : ℝ) :
    Differentiable ℂ (compensated f z d) := by
  unfold compensated logShift
  fun_prop

theorem compensated_zero (f : ℂ → ℂ) (z : ℂ) (d : ℝ) : compensated f z d 0 = f z := by
  simp [compensated, logShift]

theorem compensated_estimate {f : ℂ → ℂ} {z : ℂ} {t C d : ℝ}
    (hz : ‖z‖ = Real.exp t)
    (hb : ∀ u : ℝ, |u| ≤ 500 → ∀ v : ℂ, ‖v‖ = Real.exp (t + d * u) →
      ‖f v‖ ≤ Real.exp (C + u + 1 / 1000)) :
    maxMod (compensated f z d) 500 ≤ 2 * Real.exp C := by
  apply maxMod_le (by norm_num)
  intro w hw
  have h := hb w.re ((Complex.abs_re_le_norm _).trans hw) _ (logShift_norm hz d w)
  rw [compensated, norm_mul, Complex.norm_exp, Complex.neg_re]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show -w.re + (C + w.re + 1 / 1000) = 1 / 1000 + C by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by
    linarith [exp_small_increment (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num)]) (by positivity)

theorem rotated_approx {f : ℂ → ℂ} {z w : ℂ} {t C d : ℝ}
    (hf : Differentiable ℂ f) (hz : ‖z‖ = Real.exp t)
    (hb : ∀ u : ℝ, |u| ≤ 500 → ∀ v : ℂ, ‖v‖ = Real.exp (t + d * u) →
      ‖f v‖ ≤ Real.exp (C + u + 1 / 1000)) (hw : ‖w‖ ≤ 10) (hre : w.re = 0) :
    |(f (logShift z d w)).re - (Complex.exp w * f z).re| ≤ Real.exp C / 20 := by
  have hm : maxMod (compensated f z d) (10 + 490) ≤ 2 * Real.exp C := by
    norm_num
    exact compensated_estimate hz hb
  have h := disk_lipschitz (compensated_entire hf z d) (by norm_num : (0 : ℝ) < 490)
    hm (by norm_num : ‖(0 : ℂ)‖ ≤ 10) hw
  rw [compensated_zero, sub_zero] at h
  have he : f (logShift z d w) - Complex.exp w * f z =
      Complex.exp w * (compensated f z d w - f z) := by
    rw [mul_sub, compensated, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [he, norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
  have hp := Real.exp_pos C
  linarith [mul_le_mul_of_nonneg_left hw hp.le]


theorem opposite_angles (a : ℂ) :
    ∃ w w' : ℂ, ‖w‖ ≤ 10 ∧ ‖w'‖ ≤ 10 ∧ w.re = 0 ∧ w'.re = 0 ∧
      Complex.exp w * a = (‖a‖ : ℂ) ∧ Complex.exp w' = -Complex.exp w := by
  let w := -((a.arg : ℂ) * Complex.I)
  have hw : ‖w‖ ≤ Real.pi := by
    rw [show w = -((a.arg : ℂ) * Complex.I) from rfl, norm_neg, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_arg_le_pi _
  have hp : ‖(Real.pi : ℂ) * Complex.I‖ = Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg Real.pi_pos.le]
  have hw' : w.re = 0 := by simp [w]
  refine ⟨w, w + Real.pi * Complex.I, by linarith [Real.pi_lt_four],
    (norm_add_le _ _).trans (by linarith [Real.pi_lt_four]), hw', by simp [hw'], ?_, ?_⟩
  · calc
      _ = Complex.exp w * ((‖a‖ : ℂ) * Complex.exp (a.arg * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_left_comm, ← Complex.exp_add, show w + a.arg * Complex.I = 0 by
          exact neg_add_cancel _, Complex.exp_zero, mul_one]
  · rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem opposite_points {g : ℂ → ℂ} {I : Finset ℂ} {t C d : ℝ}
    (hg : Differentiable ℂ g) (hi : I.Nonempty) (he : rotDiameter g I t = Real.exp C)
    (hb : ∀ u : ℝ, |u| ≤ 500 → rotDiameter g I (t + d * u) ≤ Real.exp (C + u + 1 / 1000)) :
    ∃ z₁ z₂ : ℂ, ‖z₁‖ = Real.exp t ∧ ‖z₂‖ = Real.exp t ∧
      (∃ i ∈ I, ∃ j ∈ I, 9 * Real.exp C / 10 ≤ (rotDiff g i j z₁).re) ∧
      ∀ i ∈ I, ∀ j ∈ I, |(rotDiff g i j z₁).re + (rotDiff g i j z₂).re| ≤ Real.exp C / 10 := by
  obtain ⟨i, hi', j, hj, z, hz, hmax⟩ := rotDiameter_attained hg.continuous hi t
  rw [he] at hmax
  obtain ⟨w, w', hw, hw', hr, hr', hrot, hneg⟩ := opposite_angles (rotDiff g i j z)
  have happrox (k : ℂ) (hk : k ∈ I) (l : ℂ) (hl : l ∈ I) (a : ℂ) (ha : ‖a‖ ≤ 10)
      (har : a.re = 0) :
      |(rotDiff g k l (logShift z d a)).re - (Complex.exp a * rotDiff g k l z).re| ≤
        Real.exp C / 20 := by
    apply rotated_approx (rotDiff_entire hg _ _) hz _ ha har
    intro u hu v hv
    exact (le_rotDiameter hg.continuous _ k hk l hl v hv).trans (hb _ hu)
  refine ⟨logShift z d w, logShift z d w', by rw [logShift_norm hz, hr, mul_zero, add_zero],
    by rw [logShift_norm hz, hr', mul_zero, add_zero], ⟨i, hi', j, hj, ?_⟩, ?_⟩
  · have h := (abs_le.mp (happrox i hi' j hj w hw hr)).1
    rw [hrot, Complex.ofReal_re, hmax] at h
    linarith [Real.exp_pos C]
  · intro k hk l hl
    obtain ⟨h₁, h₂⟩ := abs_le.mp (happrox k hk l hl w hw hr)
    have h := happrox k hk l hl w' hw' hr'
    rw [hneg, neg_mul, Complex.neg_re] at h
    obtain ⟨h₃, h₄⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem half_high {I : Finset ℂ} {D : ℝ} (hd : 0 < D) (hi : I.Nonempty) (f g : ℂ → ℝ)
    (hs : ∃ i ∈ I, ∃ j ∈ I, 9 * D / 10 ≤ f i - f j)
    (hop : ∀ i ∈ I, ∀ j ∈ I, |(f i - f j) + (g i - g j)| ≤ D / 10) :
    ∃ a b : ℝ, (∃ i ∈ I, a ≤ f i) ∧ (∃ i ∈ I, b ≤ g i) ∧
      (∀ i ∈ I, f i ≤ a) ∧ (∀ i ∈ I, g i ≤ b) ∧
      (2 * (highSet I f (a - D / 5)).card ≤ I.card ∨
        2 * (highSet I g (b - D / 5)).card ≤ I.card) := by
  classical
  obtain ⟨i, hi', j, hj, hdiff⟩ := hs
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image I f hi
  obtain ⟨q, hq, hmax'⟩ := Finset.exists_max_image I g hi
  refine ⟨f p, g q, ⟨p, hp, le_rfl⟩, ⟨q, hq, le_rfl⟩, hmax, hmax', ?_⟩
  let U := highSet I f (f p - D / 5)
  let V := highSet I g (g q - D / 5)
  have hv : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨hkI, hfk⟩ := mem_highSet.mp hk
    have hgk := (mem_highSet.mp hk').2
    have h := (abs_le.mp (hop j hj k hkI)).1
    linarith [hmax i hi', hmax' j hj]
  have hsub : U ∪ V ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hv] at h
  change 2 * U.card ≤ I.card ∨ 2 * V.card ≤ I.card
  omega

def commonRotation (g : ℂ → ℂ) (r : ℝ) (j z : ℂ) := g (((r : ℂ) * j) * z)

theorem commonRotation_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) (r : ℝ) (j : ℂ) :
    Differentiable ℂ (commonRotation g r j) :=
  hg.comp (differentiable_id.const_mul _)

theorem phase_common (g : ℂ → ℂ) (r : ℝ) (j i w : ℂ) :
    phase g (commonRotation g r j) r i w = rotDiff g i j ((r : ℂ) * w) := by
  simp only [phase, commonRotation, rotDiff, mul_left_comm, mul_comm]

theorem phase_common_sub (g : ℂ → ℂ) (r : ℝ) (j i k w : ℂ) :
    (phase g (commonRotation g r j) r i w).re - (phase g (commonRotation g r j) r k w).re =
      (rotDiff g i k ((r : ℂ) * w)).re := by
  rw [phase_common, phase_common]
  simp only [rotDiff, Complex.sub_re]
  ring

theorem half_peak {g : ℂ → ℂ} {I : Finset ℂ} {t C d : ℝ} {p : ℂ}
    (hg : Differentiable ℂ g) (hp : p ∈ I) (he : rotDiameter g I t = Real.exp C)
    (hb : ∀ u : ℝ, |u| ≤ 500 → rotDiameter g I (t + d * u) ≤ Real.exp (C + u + 1 / 1000)) :
    ∃ (m : ℝ) (v : ℂ), ‖v‖ = 1 ∧ 0 ≤ m ∧
      (∃ i ∈ I, m ≤ (phase g (commonRotation g (Real.exp t) p) (Real.exp t) i v).re) ∧
      2 * (highSet I (fun i => (phase g (commonRotation g (Real.exp t) p)
        (Real.exp t) i v).re) (m - Real.exp C / 5)).card ≤ I.card := by
  obtain ⟨z, w, hz, hw, hs, hop⟩ := opposite_points hg ⟨p, hp⟩ he hb
  obtain ⟨v, hv, rfl⟩ := scaled_unit (Real.exp_pos t) hz
  obtain ⟨v', hv', rfl⟩ := scaled_unit (Real.exp_pos t) hw
  let f := fun v i => (phase g (commonRotation g (Real.exp t) p) (Real.exp t) i v).re
  have h₁ : ∃ i ∈ I, ∃ j ∈ I, 9 * Real.exp C / 10 ≤ f v i - f v j := by
    simpa only [f, phase_common_sub] using hs
  have h₂ : ∀ i ∈ I, ∀ j ∈ I,
      |(f v i - f v j) + (f v' i - f v' j)| ≤ Real.exp C / 10 := by
    simpa only [f, phase_common_sub] using hop
  obtain ⟨a, b, ha, hb', hmax, hmax', hhalf⟩ := half_high (Real.exp_pos C) ⟨p, hp⟩ (f v) (f v') h₁ h₂
  have hzero (z : ℂ) : f z p = 0 := by simp [f, phase, commonRotation]
  rcases hhalf with hhalf | hhalf
  · exact ⟨a, v, hv, (hzero _).symm.trans_le (hmax p hp), ha, hhalf⟩
  · exact ⟨b, v', hv', (hzero _).symm.trans_le (hmax' p hp), hb', hhalf⟩


theorem diameter_upper {g : ℂ → ℂ} {I : Finset ℂ} {t M : ℝ} (hg : Differentiable ℂ g)
    (hi : I.Nonempty) (hn : ∀ i ∈ I, ‖i‖ = 1) (hm : maxMod g (Real.exp t) ≤ M) :
    rotDiameter g I t ≤ 2 * M := by
  refine (rotDiameter_le_iff hg hi).mpr ?_
  intro i hii j hj
  apply maxMod_le (Real.exp_pos _).le
  intro z hz
  have hb (k : ℂ) (hk : k ∈ I) : ‖g (k * z)‖ ≤ M := by
    exact (norm_le_maxMod hg.continuous (by rw [norm_mul, hn k hk, one_mul]; exact hz)).trans hm
  exact (norm_sub_le _ _).trans (by linarith [hb i hii, hb j hj])

theorem common_circle_bound {g : ℂ → ℂ} {b t L : ℝ} (hg : Differentiable ℂ g)
    (hL : 0 < L) (ht : t ≤ b) (hM : maxMod g (Real.exp b * Real.exp (1 / L ^ 3)) ≤ Real.exp (2 * L))
    {j : ℂ} (hj : ‖j‖ = 1) :
    maxMod (commonRotation g (Real.exp t) j) 1 ≤ Real.exp (2 * L) := by
  apply maxMod_le zero_le_one
  intro z hz
  apply le_trans _ hM
  apply norm_le_maxMod hg.continuous
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, hj, mul_one]
  exact mul_le_mul (Real.exp_le_exp.mpr ht)
    (hz.trans (Real.one_le_exp_iff.mpr (by positivity))) (norm_nonneg _) (Real.exp_pos _).le

theorem common_difference_bound {g : ℂ → ℂ} {I : Finset ℂ} {t L D : ℝ}
    (hg : Differentiable ℂ g) (hL : 100 ≤ L)
    (hb : rotDiameter g I (t + 2 / L ^ 10) ≤ 2 * D) {i j : ℂ} (hi : i ∈ I) (hj : j ∈ I) :
    maxMod (phase g (commonRotation g (Real.exp t) j) (Real.exp t) i)
      (phaseRadius L) ≤ 2 * D := by
  have hp : 0 < L := by linarith
  have h := (rotDiameter_le_iff hg ⟨i, hi⟩).mp hb i hi j hj
  apply maxMod_le (by unfold phaseRadius; positivity)
  intro z hz
  rw [phase_common]
  refine (norm_le_maxMod (rotDiff_entire hg i j).continuous ?_).trans h
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine hz.trans ?_
  unfold phaseRadius
  linarith [Real.add_one_le_exp (2 / L ^ 10)]


theorem split_selection {P : Polynomial ℂ} {g : ℂ → ℂ} {b L : ℝ}
    (s : RotationScale P L) (hl : 10000 ≤ Real.log L) (hg : Differentiable ℂ g)
    (hg0 : g 0 = 0) (hb : 0 ≤ b) (hb' : b ≤ L)
    (hsmall : 2 * maxMod g 1 ≤ Real.exp (L / 20))
    (hM : maxMod g (Real.exp b * Real.exp (1 / L ^ 3)) ≤ Real.exp (2 * L)) :
    SplitSelection g (Real.exp b) L := by
  intro I hi hn X hx _ hfar
  have hL := s.level
  have hp : 0 < L := by linarith
  have hx' := (Real.exp_pos _).trans_le hx
  let A := Real.log X - 3 * logBand L
  have ht : 0 ≤ logBand L := by unfold logBand; positivity
  have ha : L / 20 ≤ A := by
    have h := (Real.le_log_iff_exp_le hx').mpr hx
    unfold A
    linarith [s.band]
  have he : Real.exp A = X * Real.exp (-(3 * logBand L)) := by
    rw [show A = Real.log X + -(3 * logBand L) by unfold A; ring, Real.exp_add, Real.exp_log hx']
  have he' : Real.exp (A + logBand L) = X * Real.exp (-(2 * logBand L)) := by
    rw [show A + logBand L = Real.log X + -(2 * logBand L) by unfold A; ring,
      Real.exp_add, Real.exp_log hx']
  have h₀ : rotDiameter g I 0 ≤ Real.exp A := by
    have h := diameter_upper hg hi hn (t := 0) le_rfl
    rw [Real.exp_zero] at h
    exact h.trans (hsmall.trans (Real.exp_le_exp.mpr ha))
  have h₁ : Real.exp (A + logBand L) ≤ rotDiameter g I b := by
    rw [he']
    have hd : X * Real.exp (-logBand L) ≤ rotDiameter g I b := by
      by_contra! h
      exact hfar fun i hi' j hj z hz => (le_rotDiameter hg.continuous b i hi' j hj z hz).trans h.le
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx'.le).trans hd
  have h₂ : rotDiameter g I (b + 1 / L ^ 3) ≤ Real.exp (3 * L) := by
    rw [← Real.exp_add] at hM
    refine (diameter_upper hg hi hn hM).trans ?_
    rw [show (3 : ℝ) * L = L + 2 * L by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp L]) (by positivity)
  obtain ⟨t, C, d, ht₀, htb, hC, hC', hdiam, hband, hout⟩ := regular_band
    (rotDiameter_continuous hg.continuous I) (rotDiameter_mono hg hi)
    (rotDiameter_interpolation hg hi) hL hl hb hb' (by linarith : 0 ≤ A) h₀ h₁ h₂
  obtain ⟨p, hpi⟩ := hi
  obtain ⟨m, v, hv, hm, hpeak, hhalf⟩ := half_peak hg hpi hdiam hband
  refine ⟨commonRotation g (Real.exp t) p, Real.exp t, Real.exp C, m, v,
    Real.one_le_exp_iff.mpr ht₀, Real.exp_le_exp.mpr htb,
    he.symm.trans_le (Real.exp_le_exp.mpr hC), (Real.exp_le_exp.mpr hC').trans_eq he',
    commonRotation_entire hg _ _, by simp [commonRotation, hg0],
    common_circle_bound hg hp htb hM (hn _ hpi),
    fun _ hi' => common_difference_bound hg hL hout hi' hpi, hv, hm, hpeak, hhalf⟩

theorem ranks_of_projections {P : Polynomial ℂ} {g : ℂ → ℂ} {b L ζ u : ℝ}
    {h : ℕ} {ω v : ℂ} {B : Finset ℕ} (c : ProjectionCircle P g (Real.exp b) L ζ h ω v u B)
    (s : RotationScale P L) (hl : 10000 ≤ Real.log L)
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hsmall : 2 * maxMod g 1 ≤ Real.exp (L / 20)) :
    ∃ I, CircleRanks P g (Real.exp b) L ζ h I :=
  c.ranks s hg hg0 (split_selection s hl hg hg0 (Real.one_le_exp_iff.mp c.radius)
    (Real.exp_le_exp.mp c.upper) hsmall c.outer)


/- ## Reduction of the theorem to the projection estimates -/

def ProjectionSelection (P : Polynomial ℂ) (G : ℂ → ℂ) (k : ℕ) (T Y₀ : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ) (a B η : ℝ), Stage P G k T Y₀ g a B η → η < 1 / 4 →
    ∃ (b L ζ : ℝ) (h : ℕ) (ω v : ℂ) (u : ℝ) (S : Finset ℕ),
      (k : ℝ) * T / 2 ≤ L ∧ L ≤ growth g a ∧
      b ≤ a ∧ a - b ≤ loss k T L ∧
      η ≤ ζ ∧ ζ ≤ η * (1 + loss k T L) ∧
      ProjectionCircle P g (Real.exp b) L ζ h ω v u S

def ProjectionPrinciple : Prop :=
  ∀ P : Polynomial ℂ, P ≠ 0 → ∀ G : ℂ → ℂ, Differentiable ℂ G → G 0 = 0 →
    UnboundedSupport (taylorCoeff G) → ∀ᶠ k : ℕ in atTop, taylorCoeff G k ≠ 0 →
      ∀ Y₀ : ℝ, 0 < Y₀ → ∀ᶠ T : ℝ in atTop, ProjectionSelection P G k T Y₀

theorem uniform_rotation_scale (P : Polynomial ℂ) {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    ∀ᶠ L : ℝ in atTop, RotationScale P L ∧ 10000 ≤ Real.log L ∧
      ∀ g : ℂ → ℂ, Differentiable ℂ g → Subseries g G →
        2 * maxMod g 1 ≤ Real.exp (L / 20) := by
  let M := ∑' j, ‖taylorCoeff G j‖ * (1 : ℝ) ^ j
  filter_upwards [rotation_scale_eventually P, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 10000), eventually_ge_atTop (40 * M)] with L hs hl hM
  refine ⟨hs, hl, ?_⟩
  intro g hg hsub
  have h : maxMod g 1 ≤ M := subseries_bound hg hG hsub zero_le_one
  linarith [Real.add_one_le_exp (L / 20)]

theorem descent_of_projections (h : ProjectionPrinciple) : DescentPrinciple := by
  intro P hP G hG hg0 hsup
  filter_upwards [h P hP G hG hg0 hsup, eventually_gt_atTop (0 : ℕ)] with k hp hk
  intro hkG Y₀ hY₀
  obtain ⟨M, hM⟩ := eventually_atTop.mp (uniform_rotation_scale P hG)
  filter_upwards [hp hkG Y₀ hY₀, step_of_rank_selection hP G hk hY₀,
    eventually_ge_atTop (2 * M / (k : ℝ))] with T hs hstep hT
  apply hstep
  intro g a B η s he
  obtain ⟨b, L, ζ, h, ω, v, u, S, hl, hL, hb, hd, hη, hζ, c⟩ := hs g a B η s he
  have ht := (div_le_iff₀ (by positivity : 0 < (k : ℝ))).mp hT
  obtain ⟨hr, hlog, hsmall⟩ := hM L (by linarith)
  obtain ⟨I, hc⟩ := ranks_of_projections c hr hlog s.entire s.origin (hsmall g s.entire s.subseries)
  exact ⟨b, L, ζ, h, I, hl, hL, hb, hd, hη, hζ, hc⟩


/- ## Quantitative interpolation by repeated divided differences -/

theorem dslope_bound_two {F : ℂ → ℂ} {a z : ℂ} {δ M : ℝ}
    (hd : 0 < δ) (hz : δ ≤ ‖z - a‖) (haM : ‖F a‖ ≤ M) (hzM : ‖F z‖ ≤ M) :
    ‖dslope F a z‖ ≤ 2 * M / δ := by
  have hne : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le hz))
  rw [dslope_of_ne _ hne, slope_def_field, norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) hd hz).trans ?_
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) hd.le

theorem dslope_bound_disk {F : ℂ → ℂ} {a : ℂ} {R M : ℝ} (hr : 0 < R)
    (ha : ‖a‖ ≤ R / 2) (hf : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hb : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ M) :
    DifferentiableOn ℂ (dslope F a) (Metric.closedBall 0 R) ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖dslope F a z‖ ≤ 4 * M / R := by
  have h := (Complex.differentiableOn_dslope (Metric.closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr (by linarith : ‖a‖ < R)))).mpr hf
  refine ⟨h, ?_⟩
  intro z hz
  have hd : DiffContOnCl ℂ (dslope F a) (Metric.closedBall 0 R) :=
    DifferentiableOn.diffContOnCl (by rw [Metric.isClosed_closedBall.closure_eq]; exact h)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall hd ?_
    (subset_closure (mem_closedBall_zero_iff.mpr hz))
  intro w hw
  have hwr := mem_sphere_zero_iff_norm.mp (Metric.frontier_closedBall_subset_sphere hw)
  have hwa : R / 2 ≤ ‖w - a‖ := by linarith [norm_sub_norm_le w a]
  refine (dslope_bound_two (by linarith : 0 < R / 2) hwa (hb a (by linarith)) (hb w hwr.le)).trans ?_
  exact le_of_eq (by ring)

theorem interpolation_recurrence {D R δ M ε : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (n : ℕ) :
    2 * D * (2 * ε / δ * (1 + 4 * D / δ) ^ n + 4 * M / R * (8 * D / R) ^ n) + ε ≤
      ε * (1 + 4 * D / δ) ^ (n + 1) + M * (8 * D / R) ^ (n + 1) := by
  have h := le_mul_of_one_le_right hε (one_le_pow₀ (n := n)
    (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * D / δ) : 1 ≤ 1 + 4 * D / δ))
  rw [pow_succ, pow_succ]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem disk_interpolation {ι : Type*} (I : Finset ι) (x : ι → ℂ) {D R δ M ε : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hdr : D ≤ R / 2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hx : ∀ i ∈ I, ‖x i‖ ≤ D)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ ‖x i - x j‖)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hb : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ M) (hs : ∀ i ∈ I, ‖F (x i)‖ ≤ ε)
    {w : ℂ} (hw : ‖w‖ ≤ D) :
    ‖F w‖ ≤ ε * (1 + 4 * D / δ) ^ I.card + M * (8 * D / R) ^ I.card := by
  classical
  induction I using Finset.induction_on generalizing F M ε with
  | empty =>
    simpa using (hb w (by linarith)).trans (le_add_of_nonneg_left hε)
  | @insert i I hi ih =>
    have ha := hx i (Finset.mem_insert_self _ _)
    have he := hs i (Finset.mem_insert_self _ _)
    obtain ⟨hd, hm⟩ := dslope_bound_disk hR (ha.trans hdr) hf hb
    have hsub := Finset.subset_insert i I
    have h₁ := ih (F := dslope F (x i)) (M := 4 * M / R) (ε := 2 * ε / δ)
      (by positivity) (by positivity) (fun j hj => hx j (hsub hj))
      (fun j hj k hk => hsep j (hsub hj) k (hsub hk)) hd hm
      (fun j hj => dslope_bound_two hδ
        (hsep j (hsub hj) i (Finset.mem_insert_self _ _) (by rintro rfl; contradiction))
        he (hs j (hsub hj)))
    have h₂ : ‖w - x i‖ ≤ 2 * D := (norm_sub_le _ _).trans (by linarith)
    rw [Finset.card_insert_of_notMem hi]
    refine (norm_le_norm_sub_add (F w) (F (x i))).trans ?_
    rw [← sub_smul_dslope, norm_smul]
    exact (add_le_add (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)) he).trans
      (interpolation_recurrence hD hδ hε _)


/- ## Recovering coefficients from finite samples -/

def rootMean (Q : ℕ) (ω : ℂ) (f : ℂ → ℂ) : ℂ :=
  (Q : ℂ)⁻¹ * ∑ u ∈ rotations ω Q, f u

theorem rootMean_bound {Q : ℕ} {ω : ℂ} (hQ : 0 < Q) (hω : IsPrimitiveRoot ω Q)
    {M : ℝ} {f : ℂ → ℂ} (hf : ∀ u ∈ rotations ω Q, ‖f u‖ ≤ M) :
    ‖rootMean Q ω f‖ ≤ M := by
  have hp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  rw [rootMean, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  simpa only [rotations_card hω, nsmul_eq_mul] using
    (Finset.sum_le_card_nsmul (rotations ω Q) (fun u => ‖f u‖) M hf)

theorem rootMean_sub (Q : ℕ) (ω : ℂ) (f g : ℂ → ℂ) :
    rootMean Q ω f - rootMean Q ω g = rootMean Q ω (fun u => f u - g u) := by
  rw [rootMean, rootMean, rootMean, Finset.sum_sub_distrib, mul_sub]

theorem short_period_eq {m n Q : ℕ} (hm : m < Q) (hn : n < Q) :
    Q ∣ Q - m + n ↔ n = m := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp at hk
      omega
    · simp at hk
      omega
    · have h := Nat.mul_le_mul_left Q (show 2 ≤ k + 1 + 1 by omega)
      omega
  · rintro rfl
    rw [Nat.sub_add_cancel hm.le]

theorem root_sample_eq {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : Expands c f) {Q m : ℕ}
    {ω : ℂ} (hω : IsPrimitiveRoot ω Q) (hm : m < Q) (r : ℝ) :
    rootMean Q ω (fun u => (u ^ m)⁻¹ * f (u * (r : ℂ))) =
      frequencyPart c Q (Q - m) r := by
  have hQ : 0 < Q := (Nat.zero_le m).trans_lt hm
  have h₁ (u : ℂ) (hu : u ∈ rotations ω Q) : (u ^ m)⁻¹ = u ^ (Q - m) := by
    have h : u ^ m * u ^ (Q - m) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hm.le, rotations_pow hω hu]
    exact inv_eq_of_mul_eq_one_right h
  rw [rootMean]
  have h₂ : ∑ u ∈ rotations ω Q, (u ^ m)⁻¹ * f (u * (r : ℂ)) =
      ∑ u ∈ rotations ω Q, u ^ (Q - m) * f (u * (r : ℂ)) :=
    Finset.sum_congr rfl (fun u hu => by rw [h₁ u hu])
  rw [h₂, frequency_sum hf hω, inv_mul_cancel_left₀ (by exact_mod_cast hQ.ne' : (Q : ℂ) ≠ 0)]

theorem root_sample_error {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : Expands c f) {Q m : ℕ}
    {ω : ℂ} (hω : IsPrimitiveRoot ω Q) (hm : m < Q) {r : ℝ} (hr : 0 ≤ r) :
    ‖rootMean Q ω (fun u => (u ^ m)⁻¹ * f (u * (r : ℂ))) - c m * (r : ℂ) ^ m‖ ≤
      ∑' j, ‖c (j + Q)‖ * r ^ (j + Q) := by
  rw [root_sample_eq hf hω hm]
  have h := (hasSum_nat_add_iff' Q).mpr (frequency_expands hf Q (Q - m) (r : ℂ))
  have he : (∑ j ∈ Finset.range Q, (if Q ∣ Q - m + j then c j else 0) * (r : ℂ) ^ j) =
      c m * (r : ℂ) ^ m := by
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
    · rw [ite_eq_left ((short_period_eq hm hm).mpr rfl)]
    · intro j hj hne
      rw [ite_eq_right (mt (short_period_eq hm (Finset.mem_range.mp hj)).mp hne), zero_mul]
  rw [he] at h
  refine h.norm_le_of_bounded ((summable_nat_add_iff Q).mpr (hf.abs_sum hr)).hasSum ?_
  intro j
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (by
    by_cases hd : Q ∣ Q - m + (j + Q) <;> simp [hd]) (by positivity)

theorem fine_sampling {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : Expands c f) {r : ℝ} (hr : 0 ≤ r)
    (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : ℕ) (ω : ℂ), 0 < Q ∧ IsPrimitiveRoot ω Q ∧ ∀ m : ℕ, (m : ℝ) ≤ N →
      ‖rootMean Q ω (fun u => (u ^ m)⁻¹ * f (u * (r : ℂ))) - c m * (r : ℂ) ^ m‖ ≤ ε := by
  obtain ⟨Q, hQ, he⟩ := ((eventually_gt_atTop ⌈N⌉₊).and
    ((tendsto_sum_nat_add (fun j => ‖c j‖ * r ^ j)).eventually (gt_mem_nhds hε))).exists
  have hQ' := (Nat.zero_le _).trans_lt hQ
  have hω := Complex.isPrimitiveRoot_exp Q hQ'.ne'
  exact ⟨Q, _, hQ', hω, fun m hm => (root_sample_error hf hω
    ((Nat.cast_le.mp (hm.trans (Nat.le_ceil _))).trans_lt hQ) hr).trans he.le⟩


def sampleNode (h : ℕ) (n : ℝ) (m : ℕ) := ((m : ℝ) - n) / h

def arcWeight (a c : ℝ) (w : ℂ) := Complex.exp (-((a : ℂ) * Complex.I) * (w + c))

theorem arcWeight_norm (a c : ℝ) (w : ℂ) :
    ‖arcWeight a c w‖ = Real.exp (a * w.im) := by
  rw [arcWeight, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem arcWeight_magnitude {a σ R : ℝ} (ha : |a| ≤ σ) {w : ℂ} (hw : ‖w‖ ≤ R) (c : ℝ) :
    ‖arcWeight a c w‖ ≤ Real.exp (σ * R) := by
  rw [arcWeight_norm, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul ha ((Complex.abs_im_le_norm _).trans hw) (abs_nonneg _)
    ((abs_nonneg _).trans ha)

theorem arcWeight_real (a c w : ℝ) : ‖arcWeight a c w‖ = 1 := by
  rw [arcWeight_norm, Complex.ofReal_im, mul_zero, Real.exp_zero]

theorem sampleNode_center {h l m k : ℕ} (hh : 0 < h) (hk : l + m = h * k) (n : ℝ) :
    sampleNode h n m + (n + l) / h = k := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have h : (l : ℝ) + m = (h : ℝ) * k := by exact_mod_cast hk
  unfold sampleNode
  field_simp
  linarith

theorem arcWeight_exact {u : ℂ} {a : ℝ} {h l m : ℕ} (hh : 0 < h) (hl : h ∣ l + m)
    (hu : ‖u‖ = 1) (ha : Complex.exp ((a : ℂ) * Complex.I) = u ^ h) (n : ℝ) :
    u ^ l * arcWeight a ((n + l) / h) (sampleNode h n m) = (u ^ m)⁻¹ := by
  obtain ⟨k, hk⟩ := hl
  have he : (sampleNode h n m : ℂ) + (((n + l) / h : ℝ) : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_add, sampleNode_center hh hk, Complex.ofReal_natCast]
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rw [arcWeight, he, neg_mul, Complex.exp_neg, mul_comm _ (k : ℂ), Complex.exp_nat_mul, ha,
    ← pow_mul, ← hk, pow_add, mul_inv_rev]
  field_simp

def arcSample (Q : ℕ) (ω : ℂ) (F : ℂ → ℂ) (r : ℝ) (β : ℂ → ℝ) (l : ℕ) (c : ℝ) (w : ℂ) :=
  rootMean Q ω (fun u => u ^ l * arcWeight (β u) c w * F (u * (r : ℂ)))

theorem arcSample_entire (Q : ℕ) (ω : ℂ) (F : ℂ → ℂ) (r : ℝ) (β : ℂ → ℝ) (l : ℕ) (c : ℝ) :
    Differentiable ℂ (arcSample Q ω F r β l c) := by
  unfold arcSample rootMean arcWeight
  fun_prop

theorem arcSample_bound {Q : ℕ} {ω : ℂ} (hQ : 0 < Q) (hω : IsPrimitiveRoot ω Q)
    {F : ℂ → ℂ} {r σ U R : ℝ} {β : ℂ → ℝ}
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ‖F (u * (r : ℂ))‖ ≤ Real.exp U)
    (hβ : ∀ u : ℂ, ‖u‖ = 1 → |β u| ≤ σ) (l : ℕ) (c : ℝ) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖arcSample Q ω F r β l c w‖ ≤ Real.exp (U + σ * R) := by
  apply rootMean_bound hQ hω
  intro u hu
  have h := Complex.norm_eq_one_of_pow_eq_one (rotations_pow hω hu) hQ.ne'
  rw [norm_mul, norm_mul, norm_pow, h, one_pow, one_mul, Real.exp_add, mul_comm]
  exact mul_le_mul (hb u h) (arcWeight_magnitude (hβ u h) hw c) (norm_nonneg _) (by positivity)


/-- On the unit circle either the function is small or the h-th power
has a small choice of argument. -/
structure ArcBounds (F : ℂ → ℂ) (r : ℝ) (h : ℕ) (β : ℂ → ℝ) (σ U ε : ℝ) : Prop where
  bound : ∀ u : ℂ, ‖u‖ = 1 → ‖F (u * (r : ℂ))‖ ≤ Real.exp U
  phase : ∀ u : ℂ, ‖u‖ = 1 → |β u| ≤ σ
  arc : ∀ u : ℂ, ‖u‖ = 1 →
    ‖F (u * (r : ℂ))‖ ≤ ε ∨ Complex.exp ((β u : ℂ) * Complex.I) = u ^ h

theorem arcSample_error {Q h l m : ℕ} {ω : ℂ} (hQ : 0 < Q) (hω : IsPrimitiveRoot ω Q)
    {F : ℂ → ℂ} {r σ U ε : ℝ} {β : ℂ → ℝ} (hε : 0 ≤ ε)
    (ha : ArcBounds F r h β σ U ε) (hh : 0 < h) (hl : h ∣ l + m) (n : ℝ) :
    ‖arcSample Q ω F r β l ((n + l) / h) (sampleNode h n m) -
      rootMean Q ω (fun u => (u ^ m)⁻¹ * F (u * (r : ℂ)))‖ ≤ 2 * ε := by
  rw [arcSample, rootMean_sub]
  apply rootMean_bound hQ hω
  intro u hu
  have h := Complex.norm_eq_one_of_pow_eq_one (rotations_pow hω hu) hQ.ne'
  rcases ha.arc u h with hlo | hhi
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, norm_pow, h, one_pow, one_pow,
      arcWeight_real, inv_one]
    linarith
  · rw [arcWeight_exact hh hl h hhi, sub_self, norm_zero]
    positivity

theorem sampleNode_le {h m : ℕ} {W n : ℝ} (hm : |(m : ℝ) - n| ≤ W) :
    ‖(sampleNode h n m : ℂ)‖ ≤ W / h := by
  rw [sampleNode, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
  exact div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)

theorem sampleNode_sep {h i j : ℕ} (hne : i ≠ j) (n : ℝ) :
    1 / (h : ℝ) ≤ ‖(sampleNode h n i : ℂ) - (sampleNode h n j : ℂ)‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sampleNode, sampleNode,
    ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact (le_trans (by linarith) (neg_le_abs _))
  · have hlt : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    exact (le_trans (by linarith) (le_abs_self _))

theorem sampled_interpolant {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : Expands c f) {h : ℕ}
    {r σ U ε : ℝ} {β : ℂ → ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (ha : ArcBounds f r h β σ U ε) (hh : 0 < h) (l : ℕ) (n W : ℝ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      (∀ R : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ‖H w‖ ≤ Real.exp (U + σ * R)) ∧
      ∀ m : ℕ, |(m : ℝ) - n| ≤ W → h ∣ l + m →
        ‖H (sampleNode h n m) - c m * (r : ℂ) ^ m‖ ≤ 3 * ε := by
  obtain ⟨Q, ω, hQ, hω, hs⟩ := fine_sampling hf hr (n + W) hε
  let H := arcSample Q ω f r β l ((n + l) / h)
  refine ⟨H, arcSample_entire _ _ _ _ _ _ _, fun R _ hw =>
    arcSample_bound hQ hω ha.bound ha.phase _ _ hw, ?_⟩
  intro m hm hl
  have h₁ := arcSample_error hQ hω hε.le ha hh hl n
  have h₂ := hs m (by linarith [(abs_le.mp hm).2])
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith))


theorem interpolation_ratio {D : ℝ} (hd : 0 < D) (p : ℕ) :
    (8 * D / (64 * D)) ^ p ≤ Real.exp (-(p : ℝ)) := by
  have h₁ : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    have h := exp_small_increment (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    nlinarith [Real.exp_pos (1 / 2)]
  rw [show -(p : ℝ) = (p : ℝ) * (-1) by ring, Real.exp_nat_mul, Real.exp_neg]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  linarith

theorem interpolate_residue {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : Expands c f) {h l : ℕ}
    {r σ U ε n W : ℝ} {β : ℂ → ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (ha : ArcBounds f r h β σ U ε) (hh : 0 < h) (hW : 0 < W)
    {I : Finset ℕ} (hx : ∀ i ∈ I, |(i : ℝ) - n| ≤ W)
    (hi : ∀ i ∈ I, h ∣ l + i) (hs : ∀ i ∈ I, ‖c i‖ * r ^ i ≤ ε)
    {m : ℕ} (hm : |(m : ℝ) - n| ≤ W) (hl : h ∣ l + m) :
    ‖c m‖ * r ^ m ≤ 7 * ε * (1 + 4 * W) ^ I.card +
      Real.exp (U + σ * (64 * (W / h)) - I.card) := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  let D := W / h
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨H, hH, hb, he⟩ := sampled_interpolant hf hr hε ha hh l n W
  have ht (i : ℕ) (hii : i ∈ I) : ‖H (sampleNode h n i)‖ ≤ 4 * ε := by
    have h := norm_le_norm_sub_add (H (sampleNode h n i)) (c i * (r : ℂ) ^ i)
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr] at h
    linarith [he i (hx _ hii) (hi _ hii), hs i hii]
  have hdisk := disk_interpolation I (fun i => (sampleNode h n i : ℂ))
    (D := D) (R := 64 * D) (δ := 1 / h) (by positivity) hd.le (by linarith)
    (by positivity) (Real.exp_pos _).le (by positivity : 0 ≤ 4 * ε)
    (fun i hii => sampleNode_le (hx i hii))
    (fun i _ j _ hne => sampleNode_sep hne n) hH.differentiableOn (hb _) ht
    (sampleNode_le (h := h) hm)
  have hfactor : 4 * D / (1 / (h : ℝ)) = 4 * W := by unfold D; field_simp
  rw [hfactor] at hdisk
  have hme := norm_le_norm_sub_add (c m * (r : ℂ) ^ m) (H (sampleNode h n m))
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr, norm_sub_rev] at hme
  have h₁ := mul_le_mul_of_nonneg_left (interpolation_ratio hd I.card)
    (Real.exp_pos (U + σ * (64 * D))).le
  rw [← Real.exp_add, ← sub_eq_add_neg] at h₁
  have h₂ : ε ≤ ε * (1 + 4 * W) ^ I.card :=
    le_mul_of_one_le_right hε.le (one_le_pow₀ (by linarith))
  change _ ≤ _ + Real.exp (U + σ * (64 * D) - I.card)
  linarith [he m hm hl]


/- ## Counting missing indices in a window -/

def window (S : Finset ℕ) (n W : ℝ) := S.filter fun (j : ℕ) => |(j : ℝ) - n| ≤ W

def periodBlock (a M h l : ℕ) : Finset ℕ :=
  (Finset.range M).image (fun j => a + (h - (l + a) % h) + j * h)

theorem periodBlock_card (a M l : ℕ) {h : ℕ} (hh : 0 < h) :
    (periodBlock a M h l).card = M := by
  unfold periodBlock
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j he
  exact Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel he)

theorem periodBlock_spec {a M h l i : ℕ} (hh : 0 < h) (hi : i ∈ periodBlock a M h l) :
    a ≤ i ∧ i ≤ a + M * h ∧ h ∣ l + i := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have hj' := Nat.mul_le_mul_right h (show j + 1 ≤ M from Finset.mem_range.mp hj)
  rw [Nat.add_mul, one_mul] at hj'
  refine ⟨by omega, by omega, ?_⟩
  have h₁ := Nat.mod_lt (l + a) hh
  have h₂ := Nat.mod_le (l + a) h
  rw [show l + (a + (h - (l + a) % h) + j * h) =
      (l + a - (l + a) % h) + h + j * h by omega]
  exact dvd_add (dvd_add (Nat.dvd_sub_mod _) (dvd_refl _)) (dvd_mul_left _ _)

theorem periodBlock_disjoint {a M h l k : ℕ} (hh : 0 < h) (hl : l < h) (hk : k < h)
    (hne : l ≠ k) : Disjoint (periodBlock a M h l) (periodBlock a M h k) := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  have hd := (periodBlock_spec hh hi).2.2
  have he := (periodBlock_spec hh hi').2.2
  have h₁ : h ∣ l - k := by
    rw [← Nat.add_sub_add_right l i k]
    exact Nat.dvd_sub hd he
  have h₂ : h ∣ k - l := by
    rw [← Nat.add_sub_add_right k i l]
    exact Nat.dvd_sub he hd
  have h₃ := Nat.eq_zero_of_dvd_of_lt h₁ (by omega)
  have h₄ := Nat.eq_zero_of_dvd_of_lt h₂ (by omega)
  omega

def exceptional (S : Finset ℕ) (a M h p : ℕ) :=
  (Finset.range h).filter fun l => (periodBlock a M h l \ S).card < p

theorem exceptional_count (S : Finset ℕ) (a M p : ℕ) {h : ℕ} (hh : 0 < h) :
    (exceptional S a M h p).card * (M - p) ≤ S.card := by
  let B := exceptional S a M h p
  let T := fun l => periodBlock a M h l ∩ S
  have hlt (l : ℕ) (hl : l ∈ B) := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  have hd : (B : Set ℕ).PairwiseDisjoint T := by
    intro l hl k hk hne
    exact (periodBlock_disjoint hh (hlt l hl) (hlt k hk) hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hu : B.biUnion T ⊆ S := by
    intro i hi
    obtain ⟨l, _, hil⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp hil).2
  have hc (l : ℕ) (hl : l ∈ B) : M - p ≤ (T l).card := by
    have he := Finset.card_sdiff_add_card_inter (periodBlock a M h l) S
    rw [periodBlock_card _ _ _ hh] at he
    have h := (Finset.mem_filter.mp hl).2
    unfold T
    omega
  refine le_trans ?_ (Finset.card_le_card hu)
  rw [Finset.card_biUnion hd]
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hc

theorem periodBlock_window {n W : ℝ} {M h l i : ℕ} (hh : 0 < h) (hn : W ≤ n)
    (hm : (M : ℝ) * h ≤ 2 * W - 1)
    (hi : i ∈ periodBlock ⌈n - W⌉₊ M h l) : |(i : ℝ) - n| ≤ W := by
  obtain ⟨hl, hu, _⟩ := periodBlock_spec hh hi
  have h₁ : n - W ≤ (i : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hl)
  have h₂ : (i : ℝ) ≤ (⌈n - W⌉₊ : ℝ) + M * (h : ℝ) := by exact_mod_cast hu
  have h₃ := Nat.ceil_lt_add_one (sub_nonneg.mpr hn)
  exact abs_le.mpr ⟨by linarith, by linarith⟩


def blockCount (W : ℝ) (h : ℕ) := ⌊(2 * W - 1) / (h : ℝ)⌋₊
def missingCount (W τ : ℝ) (h : ℕ) := ⌈W / (h : ℝ) / τ⌉₊

theorem block_count_bounds {W : ℝ} {h : ℕ} (hh : 0 < h) (hw : 1 ≤ W) :
    (blockCount W h : ℝ) * h ≤ 2 * W - 1 ∧
      2 * (W / h) - 2 ≤ (blockCount W h : ℝ) ∧ (blockCount W h : ℝ) ≤ 2 * W := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hp : 0 < (h : ℝ) := by linarith
  have hw' : 0 ≤ 2 * W - 1 := by linarith
  have h₁ : (blockCount W h : ℝ) ≤ (2 * W - 1) / h := Nat.floor_le (by positivity)
  have h₂ : (2 * W - 1) / h < (blockCount W h : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : 1 / (h : ℝ) ≤ 1 := div_le_self zero_le_one hh'
  rw [sub_div, mul_div_assoc] at h₂
  exact ⟨(le_div_iff₀ hp).mp h₁, by linarith,
    h₁.trans ((div_le_self hw' hh').trans (by linarith))⟩

theorem counting_factor {D τ : ℝ} (hd : 0 ≤ D) (ht : 2 ≤ τ) :
    2 * D ≤ (2 * D - 2 * (D / τ)) * (1 + 2 / τ) := by
  have hp : 0 < τ := by linarith
  field_simp
  nlinarith

theorem missing_count_bound {W τ : ℝ} {h : ℕ} (hh : 0 < h) (hw : 1 ≤ W) (ht : 2 ≤ τ)
    (hd : 3 ≤ W / h / τ) :
    2 * W ≤ ((blockCount W h - missingCount W τ h : ℕ) : ℝ) * (1 + 2 / τ) * h := by
  have hp : 0 < τ := by linarith
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hw' : 0 < W := by linarith
  have h₁ := (block_count_bounds hh hw).2.1
  have h₂ : (missingCount W τ h : ℝ) < W / h / τ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : (blockCount W h : ℝ) ≤ ((blockCount W h - missingCount W τ h : ℕ) : ℝ) +
      (missingCount W τ h : ℝ) := by
    have h : blockCount W h ≤ blockCount W h - missingCount W τ h + missingCount W τ h := by omega
    exact_mod_cast h
  rw [← div_le_iff₀ hh', mul_div_assoc]
  exact (counting_factor (by positivity) ht).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem exceptional_density {W τ ζ : ℝ} {h a : ℕ} {S : Finset ℕ}
    (hh : 0 < h) (hw : 1 ≤ W) (ht : 2 ≤ τ) (hd : 3 ≤ W / h / τ)
    (hs : (S.card : ℝ) * (1 + 2 / τ) ≤ 2 * W * ζ) :
    ((exceptional S a (blockCount W h) h (missingCount W τ h)).card : ℝ) ≤ ζ * h := by
  let B := exceptional S a (blockCount W h) h (missingCount W τ h)
  let m := blockCount W h - missingCount W τ h
  have hp : 0 < τ := by linarith
  have hw' : 0 < W := by linarith
  have hc : (B.card : ℝ) * m ≤ (S.card : ℝ) := by
    exact_mod_cast exceptional_count S a (blockCount W h) (missingCount W τ h) hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * W)
  change 2 * W * B.card ≤ _
  calc
    _ ≤ (m : ℝ) * (1 + 2 / τ) * h * B.card :=
      mul_le_mul_of_nonneg_right (missing_count_bound hh hw ht hd) (by positivity)
    _ = (B.card * (m : ℝ)) * (1 + 2 / τ) * h := by ring
    _ ≤ S.card * (1 + 2 / τ) * h := by gcongr
    _ ≤ 2 * W * ζ * h := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring


theorem window_nodes {c : ℕ → ℂ} {R r B n W τ ζ ε : ℝ} {h : ℕ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hh : 0 < h) (hw : 1 ≤ W) (hn : W ≤ n)
    (ht : 2 ≤ τ) (hd : 3 ≤ W / h / τ)
    (hb : n + W ≤ B) (he : Real.exp (-B) ≤ ε)
    (hs : ((window (active c R B) n W).card : ℝ) * (1 + 2 / τ) ≤ 2 * W * ζ) :
    ∃ S ⊆ Finset.range h, (S.card : ℝ) ≤ ζ * h ∧ ∀ l ∈ Finset.range h \ S,
      ∃ I : Finset ℕ, W / h / τ ≤ (I.card : ℝ) ∧ (I.card : ℝ) ≤ 2 * W ∧
        (∀ i ∈ I, |(i : ℝ) - n| ≤ W) ∧ (∀ i ∈ I, h ∣ l + i) ∧ (∀ i ∈ I, ‖c i‖ * r ^ i ≤ ε) := by
  let T := window (active c R B) n W
  let a := ⌈n - W⌉₊
  let M := blockCount W h
  let p := missingCount W τ h
  let S := exceptional T a M h p
  refine ⟨S, Finset.filter_subset _ _, exceptional_density hh hw ht hd hs, ?_⟩
  intro l hl
  obtain ⟨hlh, hls⟩ := Finset.mem_sdiff.mp hl
  let I := periodBlock a M h l \ T
  have hc : p ≤ I.card := le_of_not_gt fun hlt => hls (Finset.mem_filter.mpr ⟨hlh, hlt⟩)
  have hcard : I.card ≤ M :=
    (Finset.card_le_card Finset.sdiff_subset).trans_eq (periodBlock_card _ _ _ hh)
  have hx (i : ℕ) (hi : i ∈ I) : |(i : ℝ) - n| ≤ W :=
    periodBlock_window hh hn (block_count_bounds hh hw).1 (Finset.mem_sdiff.mp hi).1
  refine ⟨I, (Nat.le_ceil _).trans (Nat.cast_le.mpr hc),
    (Nat.cast_le.mpr hcard).trans (block_count_bounds hh hw).2.2, hx,
    fun i hi => (periodBlock_spec hh (Finset.mem_sdiff.mp hi).1).2.2, ?_⟩
  intro i hi
  have hi' := hx i hi
  have hiB : (i : ℝ) ≤ B := by linarith [(abs_le.mp hi').2]
  have hn : i ∉ active c R B :=
    fun hia => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hia, hi'⟩)
  have hlt : ‖c i‖ * R ^ i < Real.exp (-B) :=
    lt_of_not_ge fun hle => hn (mem_active.mpr ⟨hiB, hle⟩)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrR _) (norm_nonneg _)).trans
    (hlt.le.trans he)

theorem window_interpolation {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : Expands c f)
    {R r B n W τ ζ σ U ε : ℝ} {β : ℂ → ℝ} {h : ℕ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hh : 0 < h) (hw : 1 ≤ W) (hn : W ≤ n)
    (ht : 2 ≤ τ) (hd : 3 ≤ W / h / τ)
    (hb : n + W ≤ B) (he : Real.exp (-B) ≤ ε) (ha : ArcBounds f r h β σ U ε)
    (hs : ((window (active c R B) n W).card : ℝ) * (1 + 2 / τ) ≤ 2 * W * ζ) :
    ∃ S ⊆ Finset.range h, (S.card : ℝ) ≤ ζ * h ∧ ∀ l ∈ Finset.range h \ S,
      ∀ m : ℕ, |(m : ℝ) - n| ≤ W → h ∣ l + m →
        ‖c m‖ * r ^ m ≤ 7 * ε * Real.exp (2 * W * Real.log (1 + 4 * W)) +
          Real.exp (U + σ * (64 * (W / h)) - W / h / τ) := by
  have hε := (Real.exp_pos _).trans_le he
  obtain ⟨S, hS, hc, hnodes⟩ := window_nodes hr hrR hh hw hn ht hd hb he hs
  refine ⟨S, hS, hc, ?_⟩
  intro l hl m hm hdvd
  obtain ⟨I, hlo, hhi, hx, hi, hsmall⟩ := hnodes l hl
  refine (interpolate_residue hf hr hε ha hh (by linarith) hx hi hsmall hm hdvd).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.exp_le_exp.mpr (sub_le_sub_left hlo _))
  have hpos : 1 ≤ 1 + 4 * W := by linarith
  calc
    _ = Real.exp ((I.card : ℝ) * Real.log (1 + 4 * W)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhi (Real.log_nonneg hpos))


/- ## The parts of a frequency projection outside the window -/

theorem shifted_cauchy {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b δ A : ℝ}
    (hm : maxMod f (Real.exp (b + δ)) ≤ Real.exp A) (j : ℕ) :
    ‖taylorCoeff f j‖ * Real.exp b ^ j ≤ Real.exp A * Real.exp (-δ) ^ j :=
  cauchy_decay hf (Real.exp_pos _) (Real.exp_pos _).le
    (by rw [← Real.exp_add, add_neg_cancel_right]) hm j

theorem frequency_cutoff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {b δ n W V : ℝ} {h l : ℕ} (hd : 0 < δ)
    (hleft : maxMod f (Real.exp (b - δ)) ≤ Real.exp (V - (n - W) * δ))
    (hright : maxMod f (Real.exp (b + δ)) ≤ Real.exp (V + (n + W) * δ))
    (hwindow : ∀ m : ℕ, |(m : ℝ) - n| ≤ W → h ∣ l + m →
      ‖taylorCoeff f m‖ * Real.exp b ^ m ≤ Real.exp V) :
    maxMod (frequencyPart (taylorCoeff f) h l) (Real.exp b) ≤
      ((⌈n + W⌉₊ : ℝ) + (1 + 1 / δ)) * Real.exp V := by
  let N := ⌈n + W⌉₊
  have hF := frequency_expands (taylor_expands hf) h l
  have hq : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htail : Real.exp (V + (n + W) * δ) * Real.exp (-δ) ^ N ≤ Real.exp V := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hN : n + W ≤ (N : ℝ) := Nat.le_ceil _
    nlinarith
  refine (maxMod_from_coefficients hF.entire (Real.exp_pos b).le N
    (C := Real.exp V) (A := Real.exp (V + (n + W) * δ)) (Real.exp_pos _).le hq ?_ ?_).trans ?_
  · intro j hj
    simp only [← hF.eq_taylor]
    split
    next hdiv =>
      by_cases hlo : n - W ≤ (j : ℝ)
      · have hhi : (j : ℝ) < n + W := Nat.lt_ceil.mp hj
        exact hwindow _ (abs_le.mpr ⟨by linarith, by linarith⟩) hdiv
      · rw [sub_eq_add_neg b] at hleft
        refine (shifted_cauchy hf hleft j).trans ?_
        rw [neg_neg, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        nlinarith
    next => rw [norm_zero, zero_mul]; positivity
  · intro j
    simp only [← hF.eq_taylor]
    split
    · exact shifted_cauchy hf hright _
    · rw [norm_zero, zero_mul]; positivity
  · rw [add_mul _ (1 + 1 / δ), mul_comm (1 + 1 / δ)]
    apply add_le_add le_rfl
    exact mul_le_mul htail (inv_exp_gap hd) (inv_nonneg.mpr (sub_nonneg.mpr hq.le))
      (Real.exp_pos _).le


/- ## Numerical parameters for the projections -/

def amp (L : ℝ) := Real.exp (L / 100)

theorem amp_pos (L : ℝ) : 0 < amp L := Real.exp_pos _

theorem amp_pow (L : ℝ) (n : ℕ) : amp L ^ n = Real.exp (n * (L / 100)) :=
  (Real.exp_nat_mul _ _).symm

theorem amp_whole (L : ℝ) : amp L ^ 100 = Real.exp L := by
  rw [amp_pow]
  congr 1
  norm_num
  ring

theorem amp_half (L : ℝ) : amp L ^ 50 = Real.exp (L / 2) := by
  rw [amp_pow]
  congr 1
  norm_num
  ring

structure ProjectionScale (L : ℝ) : Prop where
  level : 100 ≤ L
  growth : L ^ 2 + 1 ≤ amp L

theorem projection_scale_eventually : ∀ᶠ L : ℝ in atTop, ProjectionScale L := by
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    poly_exp_div_eventually 2 2 (by norm_num : (0 : ℝ) < 100)] with L hL he
  exact ⟨hL, (by nlinarith : L ^ 2 + 1 ≤ 2 * L ^ 2).trans he⟩

theorem ProjectionScale.le {L : ℝ} (s : ProjectionScale L) : L ≤ amp L :=
  (by nlinarith [s.level] : L ≤ L ^ 2 + 1).trans s.growth

theorem ProjectionScale.large {L : ℝ} (s : ProjectionScale L) : 100 ≤ amp L :=
  s.level.trans s.le

theorem ProjectionScale.one {L : ℝ} (s : ProjectionScale L) : 1 ≤ amp L :=
  le_trans (by norm_num : (1 : ℝ) ≤ 100) s.large

theorem ProjectionScale.gap {L : ℝ} (s : ProjectionScale L) {j k : ℕ} (h : j < k) :
    100 * amp L ^ j ≤ amp L ^ k := by
  calc
    _ ≤ amp L * amp L ^ j := mul_le_mul_of_nonneg_right s.large (pow_nonneg (amp_pos L).le _)
    _ = amp L ^ (j + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ s.one h

theorem ProjectionScale.nodes {L τ : ℝ} (_s : ProjectionScale L) {h : ℕ}
    (hh : 0 < h) (hh' : (h : ℝ) ≤ amp L) (ht : 2 ≤ τ) (ht' : τ ≤ amp L) :
    amp L ^ 78 ≤ amp L ^ 80 / h / τ := by
  have hp := amp_pos L
  rw [le_div_iff₀ (by linarith : 0 < τ), le_div_iff₀ (by positivity)]
  calc
    _ ≤ amp L ^ 78 * amp L * amp L := by gcongr
    _ = _ := by ring

theorem ProjectionScale.logwidth {L : ℝ} (s : ProjectionScale L) :
    Real.log (1 + 4 * amp L ^ 80) ≤ L := by
  have hp := amp_pos L
  rw [Real.log_le_iff_le_exp (by positivity), ← amp_whole]
  linarith [s.gap (by decide : 80 < 100), one_le_pow₀ (n := 80) s.one]


theorem ProjectionScale.first_error {L : ℝ} (s : ProjectionScale L) (u : ℝ) :
    7 * Real.exp (u - amp L ^ 88) * Real.exp (2 * amp L ^ 80 * Real.log (1 + 4 * amp L ^ 80)) ≤
      Real.exp (u - 4 * amp L ^ 50 - 1) := by
  have hp := amp_pos L
  have h₁ : (7 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp 7]
  have h₂ : 2 * amp L ^ 80 * Real.log (1 + 4 * amp L ^ 80) ≤ 2 * amp L ^ 81 := by
    refine (mul_le_mul_of_nonneg_left (s.logwidth.trans s.le)
      (by positivity : 0 ≤ 2 * amp L ^ 80)).trans ?_
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [s.gap (by decide : 81 < 88), pow_le_pow_right₀ s.one (by decide : 50 ≤ 81),
    one_le_pow₀ (n := 81) s.one]

theorem ProjectionScale.second_error {L τ : ℝ} (s : ProjectionScale L) {h : ℕ}
    (hh : 0 < h) (hh' : (h : ℝ) ≤ amp L) (ht : 2 ≤ τ) (ht' : τ ≤ amp L) (u : ℝ) :
    u + L ^ 2 + 1 / (256 * τ) * (64 * (amp L ^ 80 / h)) - amp L ^ 80 / h / τ ≤
      u - 4 * amp L ^ 50 - 1 := by
  have hp : 0 < τ := by linarith
  have h₁ : 1 / (256 * τ) * (64 * (amp L ^ 80 / h)) = amp L ^ 80 / h / τ / 4 := by ring
  rw [h₁]
  linarith [s.nodes hh hh' ht ht', s.gap (by decide : 50 < 78), s.growth,
    le_self_pow₀ s.one (by decide : 50 ≠ 0)]

theorem ProjectionScale.window_cost {L τ : ℝ} (s : ProjectionScale L) {h : ℕ}
    (hh : 0 < h) (hh' : (h : ℝ) ≤ amp L) (ht : 2 ≤ τ) (ht' : τ ≤ amp L) (u : ℝ) :
    7 * Real.exp (u - amp L ^ 88) * Real.exp (2 * amp L ^ 80 * Real.log (1 + 4 * amp L ^ 80)) +
      Real.exp (u + L ^ 2 + 1 / (256 * τ) * (64 * (amp L ^ 80 / h)) - amp L ^ 80 / h / τ) ≤
      Real.exp (u - 4 * amp L ^ 50) := by
  exact (add_le_add (s.first_error u) (Real.exp_le_exp.mpr (s.second_error hh hh' ht ht' u))).trans
    (exp_add_absorb le_rfl le_rfl)

theorem ProjectionScale.sum_cost {L n δ : ℝ} (s : ProjectionScale L) (u : ℝ)
    (hn : 0 ≤ n) (hn' : n + amp L ^ 80 ≤ Real.exp (2 * L))
    (hd : 1 / δ ≤ Real.exp (2 * L)) :
    ((⌈n + amp L ^ 80⌉₊ : ℝ) + (1 + 1 / δ)) * Real.exp (u - 4 * amp L ^ 50) ≤
      Real.exp (u - Real.exp (L / 2)) := by
  have hL := s.level
  have hp := amp_pos L
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ n + amp L ^ 80)
  calc
    _ ≤ 4 * Real.exp (2 * L) * Real.exp (u - 4 * amp L ^ 50) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * L)]) (by positivity)
    _ ≤ Real.exp L * Real.exp (2 * L) * Real.exp (u - 4 * amp L ^ 50) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp L]) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← amp_half]
      linarith [s.le, le_self_pow₀ s.one (by decide : 50 ≠ 0)]


theorem projected_frequencies {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {L b a B n τ ζ u δ : ℝ} {h : ℕ} {β : ℂ → ℝ} (s : ProjectionScale L)
    (hba : b ≤ a) (hh : 0 < h) (hh' : (h : ℝ) ≤ amp L) (ht : 2 ≤ τ) (ht' : τ ≤ amp L)
    (hn : amp L ^ 80 ≤ n) (hn' : n + amp L ^ 80 ≤ Real.exp (2 * L))
    (hb : n + amp L ^ 80 ≤ B) (he : -B ≤ u - amp L ^ 88) (hd : 0 < δ)
    (hd' : 1 / δ ≤ Real.exp (2 * L))
    (ha : ArcBounds f (Real.exp b) h β (1 / (256 * τ)) (u + L ^ 2) (Real.exp (u - amp L ^ 88)))
    (hleft : maxMod f (Real.exp (b - δ)) ≤ Real.exp (u - 4 * amp L ^ 50 - (n - amp L ^ 80) * δ))
    (hright : maxMod f (Real.exp (b + δ)) ≤ Real.exp (u - 4 * amp L ^ 50 + (n + amp L ^ 80) * δ))
    (hs : ((window (active (taylorCoeff f) (Real.exp a) B) n (amp L ^ 80)).card : ℝ) *
      (1 + 2 / τ) ≤ 2 * amp L ^ 80 * ζ) :
    ∃ S ⊆ Finset.range h, (S.card : ℝ) ≤ ζ * h ∧ ∀ l ∈ Finset.range h \ S,
      ∀ z : ℂ, ‖z‖ ≤ Real.exp b →
        ‖frequencyPart (taylorCoeff f) h l z‖ ≤ Real.exp (u - Real.exp (L / 2)) := by
  have h₁ : 3 ≤ amp L ^ 80 / h / τ := by
    refine le_trans ?_ (s.nodes hh hh' ht ht')
    linarith [s.large, le_self_pow₀ s.one (by decide : 78 ≠ 0)]
  obtain ⟨S, hS, hc, hwin⟩ := window_interpolation (taylor_expands hf) (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hba) hh (one_le_pow₀ s.one) hn ht h₁ hb (Real.exp_le_exp.mpr he) ha hs
  refine ⟨S, hS, hc, ?_⟩
  intro l hl z hz
  refine (norm_le_maxMod (frequency_expands (taylor_expands hf) h l).entire.continuous hz).trans ?_
  refine (frequency_cutoff hf hd hleft hright ?_).trans (s.sum_cost u
    ((pow_nonneg (amp_pos L).le _).trans hn) hn' hd')
  exact fun m hm hdiv => (hwin l hl m hm hdiv).trans (s.window_cost hh hh' ht ht' u)

/-- The circular maximum of the real part. -/
def realPeak (g : ℂ → ℂ) := growth (fun z => Complex.exp (g z))

theorem exp_maxMod_pos {g : ℂ → ℂ} (hg : Differentiable ℂ g) (t : ℝ) :
    0 < maxMod (fun z => Complex.exp (g z)) (Real.exp t) :=
  (norm_pos_iff.mpr (Complex.exp_ne_zero (g 0))).trans_le
    (norm_le_maxMod hg.cexp.continuous (by rw [norm_zero]; exact (Real.exp_pos _).le))

theorem re_le_peak {g : ℂ → ℂ} (hg : Differentiable ℂ g) {z : ℂ} {t : ℝ}
    (hz : ‖z‖ ≤ Real.exp t) : (g z).re ≤ realPeak g t := by
  apply (Real.le_log_iff_exp_le (exp_maxMod_pos hg t)).mpr
  rw [← Complex.norm_exp]
  exact norm_le_maxMod hg.cexp.continuous hz

theorem peak_attained {g : ℂ → ℂ} (hg : Differentiable ℂ g) (t : ℝ) :
    ∃ z : ℂ, ‖z‖ = Real.exp t ∧ (g z).re = realPeak g t := by
  obtain ⟨z, hz, he⟩ := maxMod_sphere_attained hg.cexp (Real.exp_pos t)
  refine ⟨z, hz, ?_⟩
  rw [realPeak, growth, ← he, Complex.norm_exp, Real.log_exp]

theorem peak_product_bound {P : Polynomial ℂ} {g : ℂ → ℂ} {L t : ℝ}
    (hp : PolyControl P L) (hg : Differentiable ℂ g) (ht : Real.exp t ≤ Real.exp L * 2) :
    maxMod (productExp P g) (Real.exp t) ≤ Real.exp (realPeak g t + L ^ 2) := by
  apply maxMod_le (Real.exp_pos _).le
  intro z hz
  rw [productExp, norm_mul, Complex.norm_exp, Real.exp_add, mul_comm]
  exact mul_le_mul (Real.exp_le_exp.mpr (re_le_peak hg hz)) (hp z (hz.trans ht))
    (norm_nonneg _) (Real.exp_pos _).le

def ArcCover (g : ℂ → ℂ) (b L τ : ℝ) (h : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 →
    realPeak g b - amp L ^ 90 ≤ (g (z * (Real.exp b : ℂ))).re →
      ∃ θ : ℝ, |θ| ≤ 1 / (256 * τ) ∧ Complex.exp ((θ : ℂ) * Complex.I) = z ^ h

theorem arc_bounds_of_cover {P : Polynomial ℂ} {g : ℂ → ℂ} {L b τ : ℝ} {h : ℕ}
    (s : ProjectionScale L) (hp : PolyControl P L) (hg : Differentiable ℂ g)
    (hb : b ≤ L) (ht : 2 ≤ τ) (ha : ArcCover g b L τ h) :
    ∃ β, ArcBounds (productExp P g) (Real.exp b) h β (1 / (256 * τ))
      (realPeak g b + L ^ 2) (Real.exp (realPeak g b - amp L ^ 88)) := by
  let r := Real.exp b
  have hpos : 0 < τ := by linarith
  have hz (z : ℂ) (h : ‖z‖ = 1) : ‖z * (r : ℂ)‖ ≤ r := by
    rw [norm_mul, h, one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hr : r ≤ Real.exp L * 2 := (Real.exp_le_exp.mpr hb).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (by norm_num))
  have hex (z : ℂ) (hu : ‖z‖ = 1) : ∃ θ : ℝ, |θ| ≤ 1 / (256 * τ) ∧
      (‖productExp P g (z * (r : ℂ))‖ ≤ Real.exp (realPeak g b - amp L ^ 88) ∨
        Complex.exp ((θ : ℂ) * Complex.I) = z ^ h) := by
    by_cases hh : realPeak g b - amp L ^ 90 ≤ (g (z * (r : ℂ))).re
    · obtain ⟨θ, hθ, he⟩ := ha z hu hh
      exact ⟨θ, hθ, Or.inr he⟩
    refine ⟨0, by rw [abs_zero]; positivity, Or.inl ?_⟩
    rw [productExp, norm_mul, Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_right (hp _ ((hz z hu).trans hr)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [s.gap (by decide : 88 < 90), s.growth, s.large, le_self_pow₀ s.one (by decide : 88 ≠ 0)]
  choose! β hβ using hex
  exact ⟨β, fun z h => (norm_le_maxMod (product_entire P hg).continuous (hz z h)).trans
    (peak_product_bound hp hg hr), fun z h => (hβ z h).1, fun z h => (hβ z h).2⟩


def windowShift (L : ℝ) := 1 / amp L ^ 26

theorem ProjectionScale.shift {L : ℝ} (s : ProjectionScale L) :
    0 < windowShift L ∧ windowShift L ≤ 1 / 2 ∧ 1 / windowShift L ≤ Real.exp (2 * L) := by
  have hp := amp_pos L
  have hL := s.level
  have h₁ : 2 ≤ amp L ^ 26 := by
    linarith [s.large, le_self_pow₀ s.one (by decide : 26 ≠ 0)]
  unfold windowShift
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h₁, ?_⟩
  rw [one_div_one_div]
  exact (pow_le_pow_right₀ s.one (by decide : 26 ≤ 100)).trans
    ((amp_whole L).trans_le (Real.exp_le_exp.mpr (by linarith)))

theorem ProjectionScale.shift_cost {L : ℝ} (s : ProjectionScale L) :
    L ^ 2 + 4 * amp L ^ 50 ≤ amp L ^ 80 * windowShift L / 2 := by
  have hp := amp_pos L
  have he : amp L ^ 80 * windowShift L = amp L ^ 54 := by
    unfold windowShift
    field_simp
  rw [he]
  linarith [s.gap (by decide : 50 < 54), s.growth, s.large, le_self_pow₀ s.one (by decide : 50 ≠ 0)]

def PeakWindow (g : ℂ → ℂ) (b L n : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ windowShift L →
    realPeak g (b + x) ≤ realPeak g b + n * x + amp L ^ 80 * windowShift L / 2

theorem PeakWindow.product {P : Polynomial ℂ} {g : ℂ → ℂ} {b L n : ℝ}
    (hw : PeakWindow g b L n) (s : ProjectionScale L) (hp : PolyControl P L)
    (hg : Differentiable ℂ g) (hb : b ≤ L) {x : ℝ} (hx : |x| ≤ windowShift L) :
    maxMod (productExp P g) (Real.exp (b + x)) ≤
      Real.exp (realPeak g b - 4 * amp L ^ 50 + n * x + amp L ^ 80 * windowShift L) := by
  have ht : Real.exp (b + x) ≤ Real.exp L * 2 := by
    rw [Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr hb) ?_ (Real.exp_pos _).le (Real.exp_pos _).le
    exact (Real.exp_le_exp.mpr ((abs_le.mp hx).2.trans s.shift.2.1)).trans (by
      linarith [exp_small_increment (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl])
  refine (peak_product_bound hp hg ht).trans (Real.exp_le_exp.mpr ?_)
  linarith [hw x hx, s.shift_cost]

structure GoodWindow (P : Polynomial ℂ) (g : ℂ → ℂ) (a B b L ζ n τ : ℝ) (h : ℕ) : Prop where
  lower : 0 ≤ b
  radius : b ≤ L
  old : b ≤ a
  peak : Real.exp L ≤ maxMod g (Real.exp b)
  outer : maxMod g (Real.exp b * Real.exp (1 / L ^ 3)) ≤ Real.exp (2 * L)
  large : amp L ^ 88 ≤ realPeak g b
  center : amp L ^ 80 ≤ n
  upper : n + amp L ^ 80 ≤ Real.exp (2 * L)
  cutoff : n + amp L ^ 80 ≤ B
  period : 0 < h
  size : (h : ℝ) ≤ amp L
  accuracy : 2 ≤ τ
  budget : τ ≤ amp L
  count : ((window (active (taylorCoeff (productExp P g)) (Real.exp a) B) n
    (amp L ^ 80)).card : ℝ) * (1 + 2 / τ) ≤ 2 * amp L ^ 80 * ζ
  localPeak : PeakWindow g b L n
  cover : ArcCover g b L τ h

theorem GoodWindow.projections {P : Polynomial ℂ} {g : ℂ → ℂ} {a B b L ζ n τ : ℝ} {h : ℕ}
    (c : GoodWindow P g a B b L ζ n τ h) (s : ProjectionScale L) (hp : PolyControl P L)
    (hg : Differentiable ℂ g) :
    ∃ S ⊆ Finset.range h, (S.card : ℝ) ≤ ζ * h ∧ ∀ l ∈ Finset.range h \ S,
      ∀ z : ℂ, ‖z‖ ≤ Real.exp b →
        ‖frequencyPart (taylorCoeff (productExp P g)) h l z‖ ≤
          Real.exp (realPeak g b - Real.exp (L / 2)) := by
  obtain ⟨β, ha⟩ := arc_bounds_of_cover s hp hg c.radius c.accuracy c.cover
  have hd := s.shift.1
  have he : -B ≤ realPeak g b - amp L ^ 88 := by
    linarith [c.cutoff, c.center, c.large, one_le_pow₀ (n := 80) s.one]
  refine projected_frequencies (product_entire P hg) s c.old c.period c.size c.accuracy c.budget
    c.center c.upper c.cutoff he hd s.shift.2.2 ha ?_ ?_ c.count
  · have h := c.localPeak.product s hp hg c.radius
      (show |-windowShift L| ≤ windowShift L by rw [abs_neg, abs_of_pos hd])
    rw [sub_eq_add_neg b]
    exact h.trans_eq (congrArg Real.exp (by ring))
  · have h := c.localPeak.product s hp hg c.radius
      (show |windowShift L| ≤ windowShift L by rw [abs_of_pos hd])
    exact h.trans_eq (congrArg Real.exp (by ring))


/-- A finite covering of all high points of the real part on one circle. -/
def PeakNet (g : ℂ → ℂ) (b L : ℝ) : Prop :=
  ∃ A : Finset ℂ, (A.card : ℝ) ≤ L ^ 4 ∧ ∀ z : ℂ, ‖z‖ = 1 →
    realPeak g b - amp L ^ 90 ≤ (g (z * (Real.exp b : ℂ))).re →
      ∃ w ∈ A, ‖z - w‖ ≤ 1 / (4 * amp L)

theorem PeakNet.card {g : ℂ → ℂ} {b L : ℝ} (ha : PeakNet g b L) (s : ProjectionScale L)
    {h : ℕ} {ω v : ℂ} (hh : 0 < h) (hh' : (h : ℝ) ≤ amp L) (hω : IsPrimitiveRoot ω h)
    (hv : ‖v‖ = 1) :
    ((highSet (rotations ω h) (fun i => (phase g 0 (Real.exp b) i v).re)
      (realPeak g b - 2 * Real.exp (2 * L / 5))).card : ℝ) ≤ L ^ 4 := by
  let S := highSet (rotations ω h) (fun i => (phase g 0 (Real.exp b) i v).re)
    (realPeak g b - 2 * Real.exp (2 * L / 5))
  obtain ⟨A, hA, hnet⟩ := ha
  have hp := amp_pos L
  have hsmall : 2 * Real.exp (2 * L / 5) ≤ amp L ^ 90 := by
    have he : Real.exp (2 * L / 5) = amp L ^ 40 := by
      rw [amp_pow]; congr 1; norm_num; ring
    rw [he]
    linarith [s.gap (by decide : 40 < 90), one_le_pow₀ (n := 40) s.one]
  have hroot (i : ℂ) (hi : i ∈ S) := rotations_pow hω (mem_highSet.mp hi).1
  have hclose (i : ℂ) (hi : i ∈ S) : ∃ w ∈ A, ‖i * v - w‖ ≤ 1 / (4 * amp L) := by
    apply hnet
    · rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (hroot i hi) hh.ne', hv, one_mul]
    · have h := (mem_highSet.mp hi).2
      simp only [phase, Pi.zero_apply, sub_zero] at h
      rw [mul_comm (i * v), ← mul_assoc]
      exact (sub_le_sub_left hsmall _).trans h
  choose! w hw using hclose
  refine (Nat.cast_le.mpr (show S.card ≤ A.card from ?_)).trans hA
  apply Finset.card_le_card_of_injOn w (fun i hi => (hw i hi).1)
  intro i hi j hj he
  by_contra hne
  have hsep := root_separation hh (Complex.norm_eq_one_of_pow_eq_one (hroot j hj) hh.ne')
    ((hroot i hi).trans (hroot j hj).symm) hne
  have h₁ := (hw i hi).2
  have h₂ := (hw j hj).2
  rw [he] at h₁
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (i * v) (w j) (j * v)
  rw [← sub_mul, norm_mul, hv, mul_one, norm_sub_rev (w j)] at h₃
  have h₄ := hsep.trans (mul_le_mul_of_nonneg_right hh' (norm_nonneg _))
  have h₅ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add h₁ h₂)) hp.le
  have he' : amp L * (1 / (4 * amp L) + 1 / (4 * amp L)) = 1 / 2 := by field_simp; ring
  linarith

theorem GoodWindow.circle {P : Polynomial ℂ} {g : ℂ → ℂ} {a B b L ζ n τ : ℝ} {h : ℕ}
    (c : GoodWindow P g a B b L ζ n τ h) (s : ProjectionScale L) (hp : PolyControl P L)
    (hg : Differentiable ℂ g) (ha : PeakNet g b L) :
    ∃ (ω v : ℂ) (u : ℝ) (S : Finset ℕ), ProjectionCircle P g (Real.exp b) L ζ h ω v u S := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / h)
  have hω : IsPrimitiveRoot ω h := Complex.isPrimitiveRoot_exp _ c.period.ne'
  obtain ⟨z, hz, he⟩ := peak_attained hg b
  obtain ⟨v, hv, rfl⟩ := scaled_unit (Real.exp_pos b) hz
  obtain ⟨S, hS, hc, hproj⟩ := c.projections s hp hg
  refine ⟨ω, v, realPeak g b, S, Real.one_le_exp_iff.mpr c.lower, Real.exp_le_exp.mpr c.radius,
    c.peak, c.outer, c.period, c.size, hω, hv, ⟨1, ?_, ?_⟩,
    ha.card s c.period c.size hω hv, hS, hc, hproj⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr c.period, pow_zero _⟩
  · simpa only [phase, Pi.zero_apply, sub_zero, mul_one] using he.ge


def WindowSelection (P : Polynomial ℂ) (G : ℂ → ℂ) (k : ℕ) (T Y₀ : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ) (a B η : ℝ), Stage P G k T Y₀ g a B η → η < 1 / 4 →
    ∃ (b L ζ n τ : ℝ) (h : ℕ), (k : ℝ) * T / 2 ≤ L ∧ L ≤ growth g a ∧
      a - b ≤ loss k T L ∧ η ≤ ζ ∧ ζ ≤ η * (1 + loss k T L) ∧
      GoodWindow P g a B b L ζ n τ h ∧ PeakNet g b L

def WindowPrinciple : Prop :=
  ∀ P : Polynomial ℂ, P ≠ 0 → ∀ G : ℂ → ℂ, Differentiable ℂ G → G 0 = 0 →
    UnboundedSupport (taylorCoeff G) → ∀ᶠ k : ℕ in atTop, taylorCoeff G k ≠ 0 →
      ∀ Y₀ : ℝ, 0 < Y₀ → ∀ᶠ T : ℝ in atTop, WindowSelection P G k T Y₀

theorem descent_of_windows (h : WindowPrinciple) : DescentPrinciple := by
  apply descent_of_projections
  intro P hP G hG hg0 hsup
  filter_upwards [h P hP G hG hg0 hsup, eventually_gt_atTop (0 : ℕ)] with k hp hk
  intro hkG Y₀ hY₀
  obtain ⟨M, hM⟩ := eventually_atTop.mp (projection_scale_eventually.and (poly_control_eventually P))
  filter_upwards [hp hkG Y₀ hY₀, eventually_ge_atTop (2 * M / (k : ℝ))] with T hs hT
  intro g a B η s he
  obtain ⟨b, L, ζ, n, τ, h, hl, hL, hd, hη, hζ, c, hnet⟩ := hs g a B η s he
  have ht := (div_le_iff₀ (by positivity : 0 < (k : ℝ))).mp hT
  obtain ⟨hscale, hpoly⟩ := hM L (by linarith)
  obtain ⟨ω, v, u, S, hc⟩ := c.circle hscale hpoly s.entire hnet
  exact ⟨b, L, ζ, h, ω, v, u, S, hl, hL, c.old, hd, hη, hζ, hc⟩


/- ## Short paths between nearly coincident inverse branches -/

/-- An error in an argument, taken modulo a whole number of turns. -/
def AngleError (x ε : ℝ) : Prop := ∃ k : ℤ, |x - k * (2 * Real.pi)| ≤ ε

theorem angle_small {x ε : ℝ} (h : |x| ≤ ε) : AngleError x ε :=
  ⟨0, by simpa using h⟩

theorem AngleError.mono {x ε δ : ℝ} (h : AngleError x ε) (he : ε ≤ δ) : AngleError x δ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans he⟩

theorem AngleError.neg {x ε : ℝ} (h : AngleError x ε) : AngleError (-x) ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, neg_mul, ← neg_sub', abs_neg]
  exact hk

theorem AngleError.add {x y ε δ : ℝ} (hx : AngleError x ε) (hy : AngleError y δ) :
    AngleError (x + y) (ε + δ) := by
  obtain ⟨j, hj⟩ := hx
  obtain ⟨k, hk⟩ := hy
  refine ⟨j + k, ?_⟩
  rw [Int.cast_add, add_mul, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hj hk)

theorem AngleError.sub {x y ε δ : ℝ} (hx : AngleError x ε) (hy : AngleError y δ) :
    AngleError (x - y) (ε + δ) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem AngleError.phase {x ε : ℝ} (h : AngleError x ε) :
    ∃ θ : ℝ, |θ| ≤ ε ∧ Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨_, hk, ?_⟩
  push_cast
  rw [sub_mul, mul_assoc (k : ℂ), Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

def cyclePoint (u v n : ℕ) := (2 * n * u) % (2 * (u + v))

theorem cyclePoint_lt {u v : ℕ} (hu : 0 < u) (n : ℕ) : cyclePoint u v n < 2 * (u + v) :=
  Nat.mod_lt _ (by omega)

theorem cyclePoint_step {u v : ℕ} (hu : 0 < u) (n : ℕ) :
    cyclePoint u v (n + 1) = cyclePoint u v n + 2 * u ∨
    cyclePoint u v (n + 1) + 2 * v = cyclePoint u v n := by
  have h := cyclePoint_lt (v := v) hu n
  have he : cyclePoint u v (n + 1) = (cyclePoint u v n + 2 * u) % (2 * (u + v)) := by
    unfold cyclePoint
    rw [Nat.mod_add_mod, show 2 * (n + 1) * u = 2 * n * u + 2 * u by ring]
  rw [he]
  by_cases ht : cyclePoint u v n + 2 * u < 2 * (u + v)
  · exact Or.inl (Nat.mod_eq_of_lt ht)
  · right
    rw [Nat.mod_eq_sub_mod (le_of_not_gt ht), Nat.mod_eq_of_lt (by omega)]
    omega

theorem cyclePoint_eq {u v n r k : ℕ} (hr : r < 2 * (u + v))
    (he : 2 * n * u = r + 2 * (u + v) * k) : cyclePoint u v n = r := by
  rw [cyclePoint, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem cyclePoint_hit {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃ n ≤ u + v, cyclePoint u v n = u ∨ cyclePoint u v n = v ∨ cyclePoint u v n = u + v := by
  have hex : ∃ n : ℕ, 0 < n ∧ u + v ∣ n * u :=
    ⟨u + v, by omega, dvd_mul_right _ _⟩
  let N := Nat.find hex
  have hN : 0 < N ∧ u + v ∣ N * u := Nat.find_spec hex
  have hb : N ≤ u + v := Nat.find_min' hex ⟨by omega, dvd_mul_right _ _⟩
  obtain ⟨hpos, k, he⟩ := hN
  have parity (m : ℕ) : ∃ a : ℕ, m = 2 * a ∨ m = 2 * a + 1 := ⟨m / 2, by omega⟩
  obtain ⟨a, ha | ha⟩ := parity N <;> obtain ⟨b, hb' | hb'⟩ := parity k
  · have hlt : a < N := by omega
    exact False.elim (Nat.find_min hex hlt ⟨by omega, b, by rw [ha, hb'] at he; linarith⟩)
  · refine ⟨a, by omega, Or.inr (Or.inr (cyclePoint_eq (k := b) (by omega) ?_))⟩
    rw [ha, hb'] at he
    linarith
  · refine ⟨a + 1, by omega, Or.inl (cyclePoint_eq (k := b) (by omega) ?_)⟩
    rw [ha, hb'] at he
    linarith
  · refine ⟨a, by omega, Or.inr (Or.inl (cyclePoint_eq (k := b) (by omega) ?_))⟩
    rw [ha, hb'] at he
    linarith


def StepControl (K : Finset ℤ) (H : ℕ) (f : ℤ → ℝ) (δ : ℝ) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ∀ j : ℤ, |j| ≤ 5 * (H : ℤ) →
    AngleError (f (j + 2 * (p - q)) - f j) δ

/-- A pair for which all errors can be propagated in at most twice
the index bound many steps. -/
def Linked (K : Finset ℤ) (H : ℕ) (a b : ℤ) : Prop :=
  ∀ (f : ℤ → ℝ) (δ : ℝ), 0 ≤ δ → StepControl K H f δ →
    AngleError (f b - f a) (2 * H * δ)

theorem Linked.symm {K : Finset ℤ} {H : ℕ} {a b : ℤ}
    (h : Linked K H a b) : Linked K H b a := by
  intro f δ hd hs
  rw [← neg_sub]
  exact (h f δ hd hs).neg

theorem linked_self (K : Finset ℤ) (H : ℕ) (a : ℤ) : Linked K H a a := by
  intro f δ hd _
  apply angle_small
  rw [sub_self, abs_zero]
  positivity

theorem cycle_linked {K : Finset ℤ} {H u v : ℕ} {a b c i : ℤ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hu : 0 < u)
    (hab : b - a = u) (hbc : c - b = v) (hi : |i| ≤ (H : ℤ))
    (hsize : u + v ≤ 2 * H) {n : ℕ} (hn : n ≤ u + v) :
    Linked K H i (i + cyclePoint u v n) := by
  intro f δ hd hs
  let z := fun k => i + (cyclePoint u v k : ℤ)
  have hbound (k : ℕ) : |z k| ≤ 5 * (H : ℤ) := by
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
    have h := cyclePoint_lt (v := v) hu k
    unfold z
    rw [abs_le]
    omega
  have hstep (k : ℕ) : AngleError (f (z (k + 1)) - f (z k)) δ := by
    rcases cyclePoint_step (v := v) hu k with he | he
    · have hz : z (k + 1) = z k + 2 * (b - a) := by unfold z; omega
      rw [hz]
      exact hs b hb a ha _ (hbound k)
    · have hz : z (k + 1) = z k + 2 * (b - c) := by unfold z; omega
      rw [hz]
      exact hs b hb c hc _ (hbound k)
  have hsum (k : ℕ) : AngleError (f (z k) - f i) (k * δ) := by
    induction k with
    | zero =>
      apply angle_small
      simp [z, cyclePoint]
    | succ k ih =>
      have h := (hstep k).add ih
      rw [sub_add_sub_cancel] at h
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ δ]
      exact h
  have hle : (n : ℝ) ≤ 2 * H := by exact_mod_cast hn.trans hsize
  exact (hsum n).mono (mul_le_mul_of_nonneg_right hle hd)

theorem linked_triple_ordered {K : Finset ℤ} {H : ℕ} (hK : ∀ i ∈ K, |i| ≤ (H : ℤ))
    {a b c : ℤ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hab : a < b) (hbc : b < c) :
    Linked K H a b ∨ Linked K H b c ∨ Linked K H a c := by
  let u := (b - a).toNat
  let v := (c - b).toNat
  have hu : 0 < u := by unfold u; omega
  have hv : 0 < v := by unfold v; omega
  have he : b - a = (u : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have he' : c - b = (v : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hsize : u + v ≤ 2 * H := by
    have ha' := (abs_le.mp (hK a ha)).1
    have hc' := (abs_le.mp (hK c hc)).2
    omega
  obtain ⟨n, hn, h | h | h⟩ := cyclePoint_hit hu hv
  · left
    convert cycle_linked ha hb hc hu he he' (hK a ha) hsize hn using 1
    omega
  · right; left
    convert cycle_linked ha hb hc hu he he' (hK b hb) hsize hn using 1
    omega
  · right; right
    convert cycle_linked ha hb hc hu he he' (hK a ha) hsize hn using 1
    omega


theorem linked_triple {K : Finset ℤ} {H : ℕ} (hK : ∀ i ∈ K, |i| ≤ (H : ℤ))
    {a b c : ℤ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    Linked K H a b ∨ Linked K H b c ∨ Linked K H a c := by
  by_contra! hu
  obtain ⟨hab, hbc, hac⟩ := hu
  have hba : ¬Linked K H b a := fun h => hab h.symm
  have hcb : ¬Linked K H c b := fun h => hbc h.symm
  have hca : ¬Linked K H c a := fun h => hac h.symm
  have hn₁ : a ≠ b := by rintro rfl; exact hab (linked_self _ _ _)
  have hn₂ : b ≠ c := by rintro rfl; exact hbc (linked_self _ _ _)
  have hn₃ : a ≠ c := by rintro rfl; exact hac (linked_self _ _ _)
  rcases lt_or_gt_of_ne hn₁ with h₁ | h₁
  · rcases lt_or_gt_of_ne hn₂ with h₂ | h₂
    · exact (linked_triple_ordered hK ha hb hc h₁ h₂).elim hab (fun h => h.elim hbc hac)
    · rcases lt_or_gt_of_ne hn₃ with h₃ | h₃
      · exact (linked_triple_ordered hK ha hc hb h₃ h₂).elim hac (fun h => h.elim hcb hab)
      · exact (linked_triple_ordered hK hc ha hb h₃ h₁).elim hca (fun h => h.elim hab hcb)
  · rcases lt_or_gt_of_ne hn₃ with h₃ | h₃
    · exact (linked_triple_ordered hK hb ha hc h₁ h₃).elim hba (fun h => h.elim hac hbc)
    · rcases lt_or_gt_of_ne hn₂ with h₂ | h₂
      · exact (linked_triple_ordered hK hb hc ha h₂ h₃).elim hbc (fun h => h.elim hca hba)
      · exact (linked_triple_ordered hK hc hb ha h₂ h₁).elim hcb (fun h => h.elim hba hca)

theorem two_starts {K : Finset ℤ} {H : ℕ} (hK : ∀ i ∈ K, |i| ≤ (H : ℤ)) :
    ∃ R ⊆ K, R.card ≤ 2 ∧ ∀ i ∈ K, ∃ j ∈ R, Linked K H j i := by
  by_cases he : K.Nonempty
  · obtain ⟨a, ha⟩ := he
    by_cases hall : ∀ i ∈ K, Linked K H a i
    · exact ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp,
        fun i hi => ⟨a, Finset.mem_singleton_self _, hall i hi⟩⟩
    · push Not at hall
      obtain ⟨b, hb, hn⟩ := hall
      refine ⟨{a, b}, Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
        (Finset.card_insert_le _ _).trans (by simp), ?_⟩
      intro i hi
      rcases (linked_triple hK ha hb hi).resolve_left hn with h | h
      · exact ⟨b, by simp, h⟩
      · exact ⟨a, by simp, h⟩
  · exact ⟨∅, Finset.empty_subset _, by simp, fun i hi => False.elim (he ⟨i, hi⟩)⟩


/- ## Simultaneous approximation of finitely many arguments -/

def angleBox {Q : ℕ} (hQ : 0 < Q) (x : ℝ) : Fin Q :=
  ⟨⌊(Q : ℝ) * Int.fract x⌋₊, (Nat.floor_lt
    (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
      (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))⟩

theorem same_angle_box {Q : ℕ} {hQ : 0 < Q} {x y : ℝ}
    (he : angleBox hQ x = angleBox hQ y) :
    |Int.fract x - Int.fract y| ≤ 1 / (Q : ℝ) := by
  have hf : ⌊(Q : ℝ) * Int.fract x⌋₊ = ⌊(Q : ℝ) * Int.fract y⌋₊ := congrArg Fin.val he
  have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg x))
  have h₂ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg y))
  have h₃ := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract x)
  have h₄ := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract y)
  rw [hf] at h₁ h₃
  rw [le_div_iff₀ (by positivity)]
  rw [show |Int.fract x - Int.fract y| * (Q : ℝ) = |(Int.fract x - Int.fract y) * (Q : ℝ)| by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q)], abs_le]
  constructor <;> linarith

theorem angle_box_difference {Q : ℕ} {hQ : 0 < Q} {i j : ℕ} {x : ℝ}
    (hij : i ≤ j)
    (he : angleBox hQ (j * x / (2 * Real.pi)) = angleBox hQ (i * x / (2 * Real.pi))) :
    AngleError ((j - i : ℕ) * x) (8 / (Q : ℝ)) := by
  let a := j * x / (2 * Real.pi)
  let b := i * x / (2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨⌊a⌋ - ⌊b⌋, ?_⟩
  have ha : a * (2 * Real.pi) = j * x := div_mul_cancel₀ _ hπ.ne'
  have hb : b * (2 * Real.pi) = i * x := div_mul_cancel₀ _ hπ.ne'
  have hsub : ((j - i : ℕ) : ℝ) * x - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) * (2 * Real.pi) =
      (Int.fract a - Int.fract b) * (2 * Real.pi) := by
    rw [Nat.cast_sub hij, Int.cast_sub, ← Int.self_sub_fract, ← Int.self_sub_fract]
    linarith
  rw [hsub, abs_mul, abs_of_pos hπ]
  refine (mul_le_mul (same_angle_box he) (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
    hπ.le (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem simultaneous_angles (A : Finset ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ h : ℕ, 0 < h ∧ h ≤ Q ^ A.card ∧ ∀ x ∈ A, AngleError (h * x) (8 / (Q : ℝ)) := by
  classical
  let N := Q ^ A.card
  let f := fun (j : Fin (N + 1)) (x : A) => angleBox hQ (j.val * x.val / (2 * Real.pi))
  have hcard : Fintype.card (A → Fin Q) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h₁ (i j : Fin (N + 1)) (hij : i < j) (he : f j = f i) :
      ∃ h : ℕ, 0 < h ∧ h ≤ Q ^ A.card ∧ ∀ x ∈ A, AngleError (h * x) (8 / (Q : ℝ)) := by
    have hv : i.val < j.val := hij
    exact ⟨j.val - i.val, Nat.sub_pos_of_lt hv, (Nat.sub_le _ _).trans (Nat.lt_succ_iff.mp j.isLt),
      fun x hx => angle_box_difference hv.le (congrFun he ⟨x, hx⟩)⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact h₁ i j hij he.symm
  · exact h₁ j i hji he


theorem path_control {K : Finset ℤ} {H h : ℕ} {X Y T : ℤ → ℝ} {ε ξ : ℝ}
    (hk : ∀ i ∈ K, |i| ≤ (H : ℤ))
    (he : ∀ k ∈ K, ∀ l : ℤ, |l| ≤ 8 * (H : ℤ) → |X (l + k) + Y (l - k) - T l| ≤ ξ)
    (ht : ∀ l : ℤ, |l| ≤ 8 * (H : ℤ) → AngleError (h * T l) ε) :
    StepControl K H (fun j => h * X j) (2 * ε + 2 * h * ξ) := by
  intro p hp q hq j hj
  have hp' := abs_le.mp (hk p hp)
  have hq' := abs_le.mp (hk q hq)
  have hj' := abs_le.mp hj
  have h₁ : |j + p - 2 * q| ≤ 8 * (H : ℤ) := abs_le.mpr (by constructor <;> omega)
  have h₂ : |j - q| ≤ 8 * (H : ℤ) := abs_le.mpr (by constructor <;> omega)
  have ha := he p hp _ h₁
  have hb := he q hq _ h₂
  rw [show j + p - 2 * q + p = j + 2 * (p - q) by ring,
    show j + p - 2 * q - p = j - q - q by ring] at ha
  rw [sub_add_cancel] at hb
  let D := X (j + 2 * (p - q)) - X j - (T (j + p - 2 * q) - T (j - q))
  have hd : |D| ≤ 2 * ξ := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    unfold D
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : AngleError (h * D) (2 * h * ξ) := by
    apply angle_small
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
    exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  have ha' := ((ht _ h₁).sub (ht _ h₂)).add hs
  rw [show ε + ε = 2 * ε by ring] at ha'
  refine Eq.mp (congrArg (fun x => AngleError x (2 * ε + 2 * h * ξ)) ?_) ha'
  unfold D
  ring

def shiftSet (H : ℕ) := Finset.Icc (-(8 * (H : ℤ))) (8 * (H : ℤ))

theorem shiftSet_card (H : ℕ) : (shiftSet H).card = 16 * H + 1 := by
  rw [shiftSet, Int.card_Icc]
  omega

theorem mem_shiftSet {H : ℕ} {j : ℤ} : j ∈ shiftSet H ↔ |j| ≤ 8 * (H : ℤ) := by
  rw [shiftSet, Finset.mem_Icc, abs_le]

theorem angle_set {ι : Type*} (C : Finset ι) {H : ℕ} (K : ι → Finset ℤ)
    (X : ι → ℤ → ℝ) (T : ℤ → ℝ) (hk : ∀ c ∈ C, ∀ i ∈ K c, |i| ≤ (H : ℤ)) :
    ∃ A : Finset ℝ, A.card ≤ 2 * C.card + (16 * H + 1) ∧
      (∀ l : ℤ, |l| ≤ 8 * (H : ℤ) → T l ∈ A) ∧
      ∀ c ∈ C, ∀ i ∈ K c, ∃ j : ℤ, X c j ∈ A ∧ Linked (K c) H j i := by
  classical
  choose! R hr using fun c hc => two_starts (hk c hc)
  let B := C.biUnion (fun c => (R c).image (X c))
  refine ⟨B ∪ (shiftSet H).image T, ?_, fun l hl =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, mem_shiftSet.mpr hl, rfl⟩), ?_⟩
  · have hB : B.card ≤ 2 * C.card := by
      refine Finset.card_biUnion_le.trans ?_
      have hsum := Finset.sum_le_card_nsmul C (fun c => ((R c).image (X c)).card) 2
        (fun c hc => Finset.card_image_le.trans (hr c hc).2.1)
      simpa only [smul_eq_mul, mul_comm] using hsum
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hB
      (Finset.card_image_le.trans_eq (shiftSet_card H)))
  · intro c hc i hi
    obtain ⟨j, hj, he⟩ := (hr c hc).2.2 i hi
    exact ⟨j, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨c, hc, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩), he⟩


def propagationError (H Q h : ℕ) (ξ : ℝ) :=
  2 * (H : ℝ) * (2 * (8 / Q) + 2 * h * ξ) + 8 / Q

theorem compress_angles {ι : Type*} {C : Finset ι} {H Q : ℕ} {ξ : ℝ} (hQ : 0 < Q)
    (hξ : 0 ≤ ξ) {K : ι → Finset ℤ} {X Y : ι → ℤ → ℝ} {T : ℤ → ℝ}
    (hk : ∀ c ∈ C, ∀ i ∈ K c, |i| ≤ (H : ℤ))
    (he : ∀ c ∈ C, ∀ k ∈ K c, ∀ l : ℤ, |l| ≤ 8 * (H : ℤ) →
      |X c (l + k) + Y c (l - k) - T l| ≤ ξ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ Q ^ (2 * C.card + (16 * H + 1)) ∧
      ∀ c ∈ C, ∀ k ∈ K c, AngleError (h * X c k) (propagationError H Q h ξ) := by
  obtain ⟨A, hcard, ht, hstart⟩ := angle_set C K X T hk
  obtain ⟨h, hh, hle, ha⟩ := simultaneous_angles A hQ
  refine ⟨h, hh, hle.trans (Nat.pow_le_pow_right hQ hcard), ?_⟩
  intro c hc k hk'
  obtain ⟨j, hj, hlink⟩ := hstart c hc k hk'
  have hs := path_control (hk c hc) (he c hc) (fun l hl => ha _ (ht l hl))
  have hsum := (hlink _ _ (by positivity) hs).add (ha _ hj)
  rw [sub_add_cancel] at hsum
  exact hsum

theorem close_angle_error {x y ε δ : ℝ} {h : ℕ} (he : AngleError (h * x) ε)
    (hd : |y - x| ≤ δ) : AngleError (h * y) (ε + h * δ) := by
  have ht : AngleError (h * (y - x)) (h * δ) := by
    apply angle_small
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  convert he.add ht using 1
  ring

theorem lift_to_power {z : ℂ} {x y ε δ : ℝ} {h : ℕ}
    (hz : Complex.exp ((y : ℂ) * Complex.I) = z) (he : AngleError (h * x) ε)
    (hd : |y - x| ≤ δ) : ∃ θ : ℝ, |θ| ≤ ε + h * δ ∧ Complex.exp ((θ : ℂ) * Complex.I) = z ^ h := by
  obtain ⟨θ, hθ, he'⟩ := (close_angle_error he hd).phase
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul, hz] at he'
  exact ⟨θ, hθ, he'⟩


theorem angular_distance {x y δ : ℝ} (hd : |y - x| ≤ δ) (hd' : δ ≤ 1) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)‖ ≤ 2 * δ := by
  have he : ‖((y - x : ℝ) : ℂ) * Complex.I‖ = |y - x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.norm_exp_sub_one_le (he.le.trans (hd.trans hd'))
  rw [he] at h
  have hf : Complex.exp ((y : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I) =
      (Complex.exp (((y - x : ℝ) : ℂ) * Complex.I) - 1) * Complex.exp ((x : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact h.trans (by linarith)

def HighPoint (g : ℂ → ℂ) (b L : ℝ) (z : ℂ) :=
  ‖z‖ = 1 ∧ realPeak g b - amp L ^ 90 ≤ (g (z * (Real.exp b : ℂ))).re

/-- Angle data on one selected circle. The two arrays in the relation
are imaginary parts of a branch and of its reflection. -/
structure AngularLifts {ι : Type*} (g : ℂ → ℂ) (b L : ℝ) (C : Finset ι)
    (K : ι → Finset ℤ) (H : ℕ) (X Y : ι → ℤ → ℝ) (T : ℤ → ℝ) (δ ξ : ℝ) : Prop where
  indices : ∀ c ∈ C, ∀ i ∈ K c, |i| ≤ (H : ℤ)
  relation : ∀ c ∈ C, ∀ k ∈ K c, ∀ l : ℤ, |l| ≤ 8 * (H : ℤ) →
    |X c (l + k) + Y c (l - k) - T l| ≤ ξ
  angles : ∀ z : ℂ, HighPoint g b L z → ∃ c ∈ C, ∃ k ∈ K c, ∃ y : ℝ,
    Complex.exp ((y : ℂ) * Complex.I) = z ∧ |y - X c k| ≤ δ

theorem AngularLifts.net {ι : Type*} {g : ℂ → ℂ} {b L δ ξ : ℝ} {C : Finset ι}
    {K : ι → Finset ℤ} {H : ℕ} {X Y : ι → ℤ → ℝ} {T : ℤ → ℝ}
    (a : AngularLifts g b L C K H X Y T δ ξ) (hd : δ ≤ 1)
    (hd' : 2 * δ ≤ 1 / (4 * amp L)) (hc : (C.card : ℝ) * (2 * H + 1) ≤ L ^ 4) :
    PeakNet g b L := by
  classical
  let A := C.biUnion (fun c => (K c).image (fun k => Complex.exp ((X c k : ℂ) * Complex.I)))
  have hK (c) (hc' : c ∈ C) : (K c).card ≤ 2 * H + 1 := by
    have hsub : K c ⊆ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
      fun i hi => Finset.mem_Icc.mpr (abs_le.mp (a.indices c hc' i hi))
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  have ha : A.card ≤ C.card * (2 * H + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul C
      (fun c => ((K c).image (fun k => Complex.exp ((X c k : ℂ) * Complex.I))).card)
      (2 * H + 1) (fun c hc' => Finset.card_image_le.trans (hK _ hc'))
  refine ⟨A, le_trans (by exact_mod_cast ha) hc, ?_⟩
  intro z hz hpeak
  obtain ⟨c, hc', k, hk, y, rfl, hy⟩ := a.angles z ⟨hz, hpeak⟩
  exact ⟨_, Finset.mem_biUnion.mpr ⟨c, hc', Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩,
    (angular_distance hy hd).trans hd'⟩

theorem AngularLifts.cover {ι : Type*} {g : ℂ → ℂ} {b L δ ξ τ : ℝ} {C : Finset ι}
    {K : ι → Finset ℤ} {H Q : ℕ} {X Y : ι → ℤ → ℝ} {T : ℤ → ℝ}
    (a : AngularLifts g b L C K H X Y T δ ξ) (hQ : 0 < Q) (hξ : 0 ≤ ξ)
    (hb : ∀ h : ℕ, h ≤ Q ^ (2 * C.card + (16 * H + 1)) →
      (h : ℝ) ≤ amp L ∧ propagationError H Q h ξ + h * δ ≤ 1 / (256 * τ)) :
    ∃ h : ℕ, 0 < h ∧ (h : ℝ) ≤ amp L ∧ ArcCover g b L τ h := by
  obtain ⟨h, hh, hle, hangle⟩ := compress_angles hQ hξ a.indices a.relation
  refine ⟨h, hh, (hb h hle).1, ?_⟩
  intro z hz hpeak
  obtain ⟨c, hc, k, hk, y, hy, hd⟩ := a.angles z ⟨hz, hpeak⟩
  obtain ⟨θ, hθ, he⟩ := lift_to_power hy (hangle c hc k hk) hd
  exact ⟨θ, hθ.trans (hb h hle).2, he⟩


/- ## Reflecting the local inverse functions -/

open scoped ComplexConjugate

def iTurn (k : ℤ) : ℂ := k * (2 * Real.pi * Complex.I)

theorem iTurn_add (j k : ℤ) : iTurn (j + k) = iTurn j + iTurn k := by
  rw [iTurn, iTurn, iTurn, Int.cast_add, add_mul]

theorem iTurn_neg (k : ℤ) : iTurn (-k) = -iTurn k := by
  rw [iTurn, iTurn, Int.cast_neg, neg_mul]

theorem iTurn_conj (k : ℤ) : conj (iTurn k) = -iTurn k := by
  have he : conj (2 : ℂ) = 2 := by simpa using Complex.conj_ofReal 2
  simp [iTurn, he]

theorem iTurn_bound (k : ℤ) : ‖iTurn k‖ ≤ 8 * |(k : ℝ)| := by
  rw [iTurn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg Real.pi_pos.le,
    show ‖(2 : ℂ)‖ = 2 by simp]
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (k : ℝ))]

theorem iTurn_size {k : ℤ} {H : ℕ} (hk : |k| ≤ (H : ℤ)) : ‖iTurn k‖ ≤ 8 * (H : ℝ) := by
  have h : |(k : ℝ)| ≤ H := by exact_mod_cast hk
  exact (iTurn_bound k).trans (by linarith)

def branchShift (Z : ℂ → ℂ) (k : ℤ) (w : ℂ) := Z (w + iTurn k)

def reflected (Z : ℂ → ℂ) (k : ℤ) (w : ℂ) :=
  branchShift Z k w + conj (branchShift Z k (conj w))

theorem reflected_real (Z : ℂ → ℂ) (k : ℤ) (v : ℝ) :
    reflected Z k v = ((2 * (branchShift Z k v).re : ℝ) : ℂ) := by
  rw [reflected, Complex.conj_ofReal, Complex.add_conj]

def liftedAngles (Z : ℂ → ℂ) (v : ℝ) (k : ℤ) := (branchShift Z k v).im

theorem reflected_im (Z : ℂ → ℂ) (k l : ℤ) (v : ℝ) :
    (reflected Z k ((v : ℂ) + iTurn l)).im =
      liftedAngles Z v (l + k) + -liftedAngles Z v (-(l - k)) := by
  rw [reflected, Complex.add_im, Complex.conj_im, map_add, Complex.conj_ofReal, iTurn_conj]
  unfold liftedAngles branchShift
  rw [iTurn_add, neg_sub, sub_eq_add_neg, iTurn_add, iTurn_neg, add_assoc, add_assoc]
  rw [add_comm (iTurn k) (-iTurn l)]

structure BranchDisk (Z : ℂ → ℂ) (R : ℝ) (H : ℕ) : Prop where
  hol : ∀ w : ℂ, ‖w‖ ≤ R + 8 * H → DifferentiableAt ℂ Z w
  bound : ∀ w : ℂ, ‖w‖ ≤ R + 8 * H → ‖Z w‖ ≤ 8

theorem BranchDisk.shift {Z : ℂ → ℂ} {R : ℝ} {H : ℕ} {k : ℤ}
    (h : BranchDisk Z R H) (hk : |k| ≤ (H : ℤ)) {w : ℂ} (hw : ‖w‖ ≤ R) :
    DifferentiableAt ℂ (branchShift Z k) w ∧ ‖branchShift Z k w‖ ≤ 8 := by
  have hle := (norm_add_le w (iTurn k)).trans (add_le_add hw (iTurn_size hk))
  exact ⟨(h.hol _ hle).comp w (differentiableAt_id.add_const _), h.bound _ hle⟩

theorem BranchDisk.reflect {Z : ℂ → ℂ} {R : ℝ} {H : ℕ} {k : ℤ}
    (h : BranchDisk Z R H) (hk : |k| ≤ (H : ℤ)) {w : ℂ} (hw : ‖w‖ ≤ R) :
    DifferentiableAt ℂ (reflected Z k) w ∧ ‖reflected Z k w‖ ≤ 16 := by
  obtain ⟨h₁, h₂⟩ := h.shift hk hw
  obtain ⟨h₃, h₄⟩ := h.shift hk (show ‖conj w‖ ≤ R by rwa [Complex.norm_conj])
  refine ⟨h₁.add (differentiableAt_conj_conj_iff.mpr h₃), ?_⟩
  rw [reflected]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

def branchIndices (H : ℕ) := Finset.Icc (-(H : ℤ)) (H : ℤ)

theorem branchIndices_card (H : ℕ) : (branchIndices H).card = 2 * H + 1 := by
  rw [branchIndices, Int.card_Icc]
  omega

theorem mem_branchIndices {H : ℕ} {k : ℤ} : k ∈ branchIndices H ↔ |k| ≤ (H : ℤ) :=
  Finset.mem_Icc.trans abs_le.symm


def StableAt {ι : Type*} (I : Finset ι) (F : ι → ℂ → ℂ) (v D ε ξ : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ‖F i v - F j v‖ ≤ ε →
    ∀ w : ℂ, ‖w‖ ≤ D → ‖F i w - F j w‖ ≤ ξ

def mirrors {ι : Type*} (Z : ι → ℂ → ℂ) (i : ι × ℤ) := reflected (Z i.1) i.2

def Located {ι : Type*} (g : ℂ → ℂ) (b L : ℝ) (C : Finset ι) (Z : ι → ℂ → ℂ)
    (H : ℕ) (v s δ : ℝ) : Prop :=
  ∀ z : ℂ, HighPoint g b L z → ∃ c ∈ C, ∃ k ∈ branchIndices H, ∃ y : ℝ,
    Complex.exp ((y : ℂ) * Complex.I) = z ∧
    |(branchShift (Z c) k v).re - s| ≤ δ ∧ |y - liftedAngles (Z c) v k| ≤ δ

theorem high_point_exists {g : ℂ → ℂ} (hg : Differentiable ℂ g) (b L : ℝ) :
    ∃ z, HighPoint g b L z := by
  obtain ⟨z, hz, he⟩ := peak_attained hg b
  obtain ⟨v, hv, rfl⟩ := scaled_unit (Real.exp_pos b) hz
  refine ⟨v, hv, ?_⟩
  rw [mul_comm v, he]
  exact sub_le_self _ (pow_nonneg (amp_pos L).le _)

theorem mirrors_close {Z W : ℂ → ℂ} {k j : ℤ} {v s δ : ℝ}
    (h₁ : |(branchShift Z k v).re - s| ≤ δ) (h₂ : |(branchShift W j v).re - s| ≤ δ) :
    ‖reflected Z k v - reflected W j v‖ ≤ 4 * δ := by
  rw [reflected_real, reflected_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅, h₆⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Located.angularLifts {ι : Type*} {g : ℂ → ℂ} {b L v s δ D ξ : ℝ} {C : Finset ι}
    {Z : ι → ℂ → ℂ} {H : ℕ} (a : Located g b L C Z H v s δ)
    (hg : Differentiable ℂ g) (hroom : |v| + 64 * H ≤ D)
    (hstable : StableAt (C ×ˢ branchIndices H) (mirrors Z) v D (4 * δ) ξ) :
    ∃ (K : ι → Finset ℤ) (X Y : ι → ℤ → ℝ) (T : ℤ → ℝ), AngularLifts g b L C K H X Y T δ ξ := by
  obtain ⟨z, hz⟩ := high_point_exists hg b L
  obtain ⟨c₀, hc₀, k₀, hk₀, _, _, hbase, _⟩ := a z hz
  let K := fun c => (branchIndices H).filter fun k => |(branchShift (Z c) k v).re - s| ≤ δ
  let X := fun c => liftedAngles (Z c) v
  let T := fun l => (reflected (Z c₀) k₀ ((v : ℂ) + iTurn l)).im
  refine ⟨K, X, (fun c j => -X c (-j)), T,
    fun _ _ _ hk => mem_branchIndices.mp (Finset.mem_filter.mp hk).1, ?_, ?_⟩
  · intro c hc k hk l hl
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.mp hk
    have hw : ‖(v : ℂ) + iTurn l‖ ≤ D := by
      have h : |(l : ℝ)| ≤ 8 * H := by exact_mod_cast hl
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [iTurn_bound l]
    have he := hstable (c, k) (Finset.mem_product.mpr ⟨hc, hk₁⟩)
      (c₀, k₀) (Finset.mem_product.mpr ⟨hc₀, hk₀⟩) (mirrors_close hk₂ hbase) _ hw
    have him := (Complex.abs_im_le_norm _).trans he
    rw [Complex.sub_im] at him
    change |(reflected (Z c) k ((v : ℂ) + iTurn l)).im - T l| ≤ ξ at him
    rw [reflected_im] at him
    exact him
  · intro w hw
    obtain ⟨c, hc, k, hk, y, he, hr, hθ⟩ := a w hw
    exact ⟨c, hc, k, Finset.mem_filter.mpr ⟨hk, hr⟩, y, he, hθ⟩


/- ## Controlling the number of exceptional sample points -/

theorem separated_subsample {ι : Type*} {I : Finset ι} {x : ι → ℂ} {σ B : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B)
    (hb : ∀ i ∈ I, ((I.filter fun j => ‖x j - x i‖ < σ).card : ℝ) ≤ B)
    {S : Finset ι} (hs : S ⊆ I) {p : ℕ} (hp : p * B < (S.card : ℝ)) :
    ∃ T ⊆ S, T.card = p ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → σ ≤ ‖x i - x j‖ := by
  classical
  induction p generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ p ih =>
    have hpos : 0 < S.card := by
      have h : (0 : ℝ) < S.card := lt_of_le_of_lt (by positivity) hp
      exact_mod_cast h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    let A := I.filter fun j => ‖x j - x i‖ < σ
    have ha : (A.card : ℝ) ≤ B := hb _ (hs hi)
    have hc : (S.card : ℝ) ≤ ((S \ A).card : ℝ) + A.card := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := S) (t := A))
    rw [Nat.cast_succ, add_mul, one_mul] at hp
    obtain ⟨T, hT, he, hsep⟩ := ih (Finset.sdiff_subset.trans hs : S \ A ⊆ I) (by linarith)
    have hfar (j) (hj : j ∈ T) : σ ≤ ‖x j - x i‖ := by
      obtain ⟨hj', hja⟩ := Finset.mem_sdiff.mp (hT hj)
      exact le_of_not_gt fun h => hja (Finset.mem_filter.mpr ⟨hs hj', h⟩)
    have hnot : i ∉ T := by
      intro hit
      have ht := hfar i hit
      rw [sub_self, norm_zero] at ht
      linarith
    refine ⟨insert i T, Finset.insert_subset_iff.mpr ⟨hi, hT.trans Finset.sdiff_subset⟩,
      by rw [Finset.card_insert_of_notMem hnot, he], ?_⟩
    intro j hj k hk hne
    rcases Finset.mem_insert.mp hj with hji | hj'
    · subst j
      rw [norm_sub_rev]
      exact hfar k ((Finset.mem_insert.mp hk).resolve_left hne.symm)
    · rcases Finset.mem_insert.mp hk with hki | hk'
      · subst k
        exact hfar _ hj'
      · exact hsep _ hj' _ hk' hne

theorem small_values_count {ι : Type*} [DecidableEq ι] {I : Finset ι} {x : ι → ℂ} {σ B R D M ε ξ : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B)
    (hb : ∀ i ∈ I, ((I.filter fun j => ‖x j - x i‖ < σ).card : ℝ) ≤ B)
    (hx : ∀ i ∈ I, ‖x i‖ ≤ D) (hR : 0 < R) (hD : 0 ≤ D) (hdr : D ≤ R / 2)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) {p : ℕ}
    (hp : ε * (1 + 4 * D / σ) ^ p + M * (8 * D / R) ^ p ≤ ξ)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hm : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ M) :
    ∃ S ⊆ I, (S.card : ℝ) ≤ p * B ∧ ∀ i ∈ I \ S, ‖F (x i)‖ ≤ ε →
      ∀ w : ℂ, ‖w‖ ≤ D → ‖F w‖ ≤ ξ := by
  classical
  let T := I.filter fun i => ‖F (x i)‖ ≤ ε
  have ht : T ⊆ I := Finset.filter_subset _ _
  by_cases h : (T.card : ℝ) ≤ p * B
  · refine ⟨T, ht, h, ?_⟩
    intro i hi hsmall
    obtain ⟨hi, hnot⟩ := Finset.mem_sdiff.mp hi
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨hi, hsmall⟩))
  obtain ⟨U, hu, he, hsep⟩ := separated_subsample hσ hB hb ht (lt_of_not_ge h)
  refine ⟨∅, Finset.empty_subset _, by simp; positivity, ?_⟩
  intro _ _ _ w hw
  have hbound := disk_interpolation U x hR hD hdr hσ hM hε
    (fun i hi => hx i (ht (hu hi))) hsep hf hm
    (fun i hi => (Finset.mem_filter.mp (hu hi)).2) hw
  rw [he] at hbound
  exact hbound.trans hp


theorem union_exceptions {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (A : Finset κ)
    (P : ι → κ → Prop) (B : ℝ)
    (h : ∀ a ∈ A, ∃ S ⊆ I, (S.card : ℝ) ≤ B ∧ ∀ i ∈ I \ S, P i a) :
    ∃ S ⊆ I, (S.card : ℝ) ≤ A.card * B ∧ ∀ i ∈ I \ S, ∀ a ∈ A, P i a := by
  classical
  choose! T ht using h
  refine ⟨A.biUnion T, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    exact (ht a ha).1 hia
  · refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul A
      (fun a => ((T a).card : ℝ)) B (fun a ha => (ht _ ha).2.1)
  · intro i hi a ha
    obtain ⟨hi, hnot⟩ := Finset.mem_sdiff.mp hi
    exact (ht _ ha).2.2 i (Finset.mem_sdiff.mpr ⟨hi,
      fun hit => hnot (Finset.mem_biUnion.mpr ⟨a, ha, hit⟩)⟩)

theorem stable_samples {ι κ : Type*} [DecidableEq ι] {I : Finset ι} {v : ι → ℝ}
    {J : Finset κ} {F : κ → ℂ → ℂ} {σ B R D ε ξ : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B)
    (hb : ∀ i ∈ I, ((I.filter fun j => |v j - v i| < σ).card : ℝ) ≤ B)
    (hv : ∀ i ∈ I, |v i| ≤ D) (hR : 0 < R) (hD : 0 ≤ D) (hdr : D ≤ R / 2)
    (hε : 0 ≤ ε) {p : ℕ}
    (hp : ε * (1 + 4 * D / σ) ^ p + 32 * (8 * D / R) ^ p ≤ ξ)
    (hf : ∀ a ∈ J, ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ (F a) z ∧ ‖F a z‖ ≤ 16) :
    ∃ S ⊆ I, (S.card : ℝ) ≤ (J.card : ℝ) ^ 2 * (p * B) ∧
      ∀ i ∈ I \ S, StableAt J F (v i) D ε ξ := by
  let P := fun i (a : κ × κ) => ‖F a.1 (v i) - F a.2 (v i)‖ ≤ ε →
    ∀ w : ℂ, ‖w‖ ≤ D → ‖F a.1 w - F a.2 w‖ ≤ ξ
  have h (a : κ × κ) (ha : a ∈ J ×ˢ J) :
      ∃ S ⊆ I, (S.card : ℝ) ≤ p * B ∧ ∀ i ∈ I \ S, P i a := by
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    have hx : ∀ i ∈ I, ((I.filter fun j => ‖(v j : ℂ) - (v i : ℂ)‖ < σ).card : ℝ) ≤ B := by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hb
    apply small_values_count (x := fun i => (v i : ℂ))
      (F := fun w => F a.1 w - F a.2 w) hσ hB hx _ hR hD hdr (by norm_num) hε hp
    · intro z hz
      have hw := mem_closedBall_zero_iff.mp hz
      exact ((hf _ ha₁ z hw).1.sub (hf _ ha₂ z hw).1).differentiableWithinAt
    · intro z hz
      exact (norm_sub_le _ _).trans (by linarith [(hf _ ha₁ z hz).2, (hf _ ha₂ z hz).2])
    · intro i hi
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hv _ hi
  obtain ⟨S, hS, hc, hs⟩ := union_exceptions I (J ×ˢ J) P _ h
  rw [Finset.card_product, Nat.cast_mul, ← sq] at hc
  exact ⟨S, hS, hc, fun i hi a ha b hb => hs i hi (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)⟩


/- ## Sizes in the angular approximation -/

def angleOrder (L : ℝ) := ⌈L / (Real.log L) ^ 2⌉₊
def angleBoxes (L : ℝ) := ⌈L ^ 10⌉₊
def liftError (L : ℝ) := 1 / (16 * amp L)
def mirrorError (L : ℝ) := Real.exp (-((angleOrder L : ℝ) / 2))
def sampleGap (L : ℝ) := 1 / L ^ 32

structure AngleScale (L : ℝ) : Prop where
  level : 100 ≤ L
  logarithm : 1000000 ≤ Real.log L
  power : 100 * (Real.log L) ^ 5 ≤ L

theorem angle_scale_eventually : ∀ᶠ L : ℝ in atTop, AngleScale L := by
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1000000),
    Real.tendsto_log_atTop.eventually (poly_exp_eventually 5 100)] with L hL hl hp
  rw [Real.exp_log (show 0 < L by linarith)] at hp
  exact ⟨hL, hl, hp⟩

theorem AngleScale.order {L : ℝ} (s : AngleScale L) :
    40 * Real.log L ≤ (angleOrder L : ℝ) ∧
    (angleOrder L : ℝ) * Real.log L ≤ L / 100000 ∧ (angleOrder L : ℝ) ≤ L / 100000 := by
  have hl := s.logarithm
  have hL := s.level
  have hp : 0 < L := by linarith
  have hlog : 0 < Real.log L := by linarith
  have h₁ : 40 * Real.log L ≤ L / Real.log L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [s.power, pow_le_pow_right₀ (by linarith : 1 ≤ Real.log L) (by decide : 3 ≤ 5),
      one_le_pow₀ (n := 3) (by linarith : 1 ≤ Real.log L)]
  have h₂ : (angleOrder L : ℝ) ≤ 2 * (L / Real.log L ^ 2) := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ L / Real.log L ^ 2)).le.trans ?_
    linarith
  have h₃ : (angleOrder L : ℝ) * Real.log L ≤ L / 100000 := by
    refine (mul_le_mul_of_nonneg_right h₂ hlog.le).trans ?_
    field_simp
    linarith
  exact ⟨h₁.trans (Nat.le_ceil _), h₃,
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ Real.log L)).trans h₃⟩

theorem AngleScale.lift {L : ℝ} (s : AngleScale L) :
    0 < liftError L ∧ liftError L ≤ 1 ∧ 2 * liftError L ≤ 1 / (4 * amp L) := by
  have hL := s.level
  have hp := amp_pos L
  have h₁ : 1 ≤ amp L := Real.one_le_exp_iff.mpr (by linarith)
  unfold liftError
  refine ⟨by positivity, div_le_self zero_le_one (by linarith), ?_⟩
  field_simp
  norm_num

theorem AngleScale.boxes {L : ℝ} (s : AngleScale L) :
    0 < angleBoxes L ∧ L ^ 10 ≤ (angleBoxes L : ℝ) ∧ (angleBoxes L : ℝ) ≤ L ^ 11 := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have h₁ := one_le_pow₀ (n := 10) (by linarith : 1 ≤ L)
  have h₂ := Nat.le_ceil (L ^ 10)
  refine ⟨Nat.ceil_pos.mpr (by positivity), h₂, ?_⟩
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ 10)).le.trans ?_
  linarith [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L ^ 10)]

theorem AngleScale.dirichlet {L : ℝ} (s : AngleScale L) {N h : ℕ}
    (hn : (N : ℝ) * (Real.log L) ^ 4 ≤ L) (hh : h ≤ angleBoxes L ^ N) :
    (h : ℝ) ≤ Real.exp ((angleOrder L : ℝ) / 4) := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have hl := s.logarithm
  have hlog : 0 < Real.log L := by linarith
  have hcost : (N : ℝ) * (11 * Real.log L) ≤ (angleOrder L : ℝ) / 4 := by
    have h : L / (Real.log L) ^ 2 ≤ (angleOrder L : ℝ) := Nat.le_ceil _
    refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4))
    field_simp
    linarith [mul_le_mul_of_nonneg_left (by linarith : 44 ≤ Real.log L)
      (by positivity : 0 ≤ (N : ℝ) * Real.log L ^ 3)]
  calc
    (h : ℝ) ≤ (angleBoxes L : ℝ) ^ N := by exact_mod_cast hh
    _ ≤ (L ^ 11) ^ N := pow_le_pow_left₀ (by positivity) s.boxes.2.2 _
    _ = Real.exp ((N : ℝ) * (11 * Real.log L)) := by
      rw [Real.exp_nat_mul, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hp]
    _ ≤ _ := Real.exp_le_exp.mpr hcost


theorem AngleScale.decay {L : ℝ} (s : AngleScale L) :
    Real.exp (-((angleOrder L : ℝ) / 4)) ≤ 1 / L ^ 10 := by
  have hL := s.level
  have hp : 0 < L := by linarith
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    L ^ 10 = Real.exp ((10 : ℕ) * Real.log L) := by rw [Real.exp_nat_mul, Real.exp_log hp]
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num; linarith [s.order.1])

theorem AngleScale.errors {L : ℝ} (s : AngleScale L) {h : ℕ}
    (hh : (h : ℝ) ≤ Real.exp ((angleOrder L : ℝ) / 4)) :
    (h : ℝ) ≤ amp L ∧ h * mirrorError L ≤ 1 / L ^ 10 ∧ h * liftError L ≤ 1 / L ^ 10 := by
  have hL := s.level
  have ho := s.order.2.2
  have hp := amp_pos L
  have hm : liftError L ≤ mirrorError L := by
    unfold liftError mirrorError amp
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _)
      ((Real.exp_le_exp.mpr (by linarith : (angleOrder L : ℝ) / 2 ≤ L / 100)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
  have he : h * mirrorError L ≤ 1 / L ^ 10 := by
    unfold mirrorError
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show (angleOrder L : ℝ) / 4 + -(↑(angleOrder L) / 2) =
      -((angleOrder L : ℝ) / 4) by ring]
    exact s.decay
  exact ⟨hh.trans (Real.exp_le_exp.mpr (by linarith)), he,
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans he⟩

theorem AngleScale.total_error {L τ : ℝ} (s : AngleScale L) {H h : ℕ}
    (hh : (h : ℝ) ≤ Real.exp ((angleOrder L : ℝ) / 4)) (hH : (H : ℝ) ≤ L ^ 4)
    (ht : 0 < τ) (ht' : τ ≤ L ^ 2) :
    propagationError H (angleBoxes L) h (mirrorError L) + h * liftError L ≤ 1 / (256 * τ) := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have h₁ : 8 / (angleBoxes L : ℝ) ≤ 8 / L ^ 10 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) s.boxes.2.1
  obtain ⟨_, h₂, h₃⟩ := s.errors hh
  unfold propagationError
  rw [mul_assoc (2 : ℝ) (h : ℝ)]
  calc
    _ ≤ 2 * L ^ 4 * (2 * (8 / L ^ 10) + 2 * (1 / L ^ 10)) + 8 / L ^ 10 + 1 / L ^ 10 := by
      have hξ : 0 < mirrorError L := Real.exp_pos _
      gcongr
    _ ≤ 45 / L ^ 6 := by
      have h₄ := one_le_pow₀ (n := 4) (by linarith : 1 ≤ L)
      field_simp
      linarith
    _ ≤ _ := by
      have h₅ : (100 : ℝ) ^ 4 ≤ L ^ 4 := by gcongr
      field_simp
      linarith [mul_le_mul_of_nonneg_right h₅ (sq_nonneg L)]


theorem AngleScale.interpolation {L D R : ℝ} (s : AngleScale L)
    (hd : 0 < D) (hd' : D ≤ L ^ 4) (hr : 64 * D ≤ R) :
    4 * liftError L * (1 + 4 * D / sampleGap L) ^ angleOrder L +
      32 * (8 * D / R) ^ angleOrder L ≤ mirrorError L := by
  have hL := s.level
  have hl := s.logarithm
  have hp : 0 < L := by linarith
  have hlog : 0 < Real.log L := by linarith
  have h₁ : 4 * liftError L ≤ Real.exp (-(L / 100)) := by
    unfold liftError amp
    rw [Real.exp_neg]
    field_simp
    norm_num
  have h₂ : 1 + 4 * D / sampleGap L ≤ Real.exp (37 * Real.log L) := by
    have he : Real.exp (37 * Real.log L) = L ^ 37 := by
      rw [show (37 : ℝ) = ((37 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hp]
    rw [he, sampleGap, one_div, div_inv_eq_mul]
    have hm := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ L ^ 32)
    have h₃ := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L ^ 36)
    linarith [one_le_pow₀ (n := 36) (by linarith : 1 ≤ L)]
  have h₃ : (8 * D / R) ^ angleOrder L ≤ Real.exp (-(angleOrder L : ℝ)) := by
    have hr' : 0 < R := by linarith
    refine le_trans ?_ (interpolation_ratio hd (angleOrder L))
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hr) _
  have hrp : 0 < R := by linarith
  have hgap : 0 < sampleGap L := by unfold sampleGap; positivity
  have h₄ : (32 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp 32]
  refine (add_le_add (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    (by positivity)) (mul_le_mul h₄ h₃ (by positivity) (by positivity))).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  obtain ⟨ho, ho', ho''⟩ := s.order
  unfold mirrorError
  exact exp_add_absorb (by linarith) (by linarith)


structure BranchFamily {ι : Type*} (C : Finset ι) (Z : ι → ℂ → ℂ)
    (H : ℕ) (L R D : ℝ) : Prop where
  branch : ∀ c ∈ C, BranchDisk (Z c) R H
  count : (C.card : ℝ) * (2 * H + 1) ≤ L ^ 4
  indices : (H : ℝ) ≤ L ^ 4
  dimension : ((2 * C.card + (16 * H + 1) : ℕ) : ℝ) * (Real.log L) ^ 4 ≤ L
  positive : 0 < D
  outer : 64 * D ≤ R
  inner : D ≤ L ^ 4

theorem BranchFamily.stable {ι κ : Type*} [DecidableEq ι] {I : Finset ι} {v : ι → ℝ}
    {C : Finset κ} {Z : κ → ℂ → ℂ} {H : ℕ} {L R D B : ℝ}
    (f : BranchFamily C Z H L R D) (s : AngleScale L) (hB : 0 ≤ B)
    (hb : ∀ i ∈ I, ((I.filter fun j => |v j - v i| < sampleGap L).card : ℝ) ≤ B)
    (hv : ∀ i ∈ I, |v i| ≤ D) :
    ∃ S ⊆ I, (S.card : ℝ) ≤ L ^ 9 * B ∧ ∀ i ∈ I \ S,
      StableAt (C ×ˢ branchIndices H) (mirrors Z) (v i) D (4 * liftError L) (mirrorError L) := by
  have hL := s.level
  have hp : 0 < L := by linarith
  have hD := f.positive
  have hr := f.outer
  have hm (a : κ × ℤ) (ha : a ∈ C ×ˢ branchIndices H) (z : ℂ) (hz : ‖z‖ ≤ R) :
      DifferentiableAt ℂ (mirrors Z a) z ∧ ‖mirrors Z a z‖ ≤ 16 := by
    obtain ⟨hc, hk⟩ := Finset.mem_product.mp ha
    exact (f.branch _ hc).reflect (mem_branchIndices.mp hk) hz
  obtain ⟨S, hs, hc, he⟩ := stable_samples (by unfold sampleGap; positivity : 0 < sampleGap L)
    hB hb hv (by linarith : 0 < R) hD.le (by linarith)
    (mul_nonneg (by norm_num) s.lift.1.le) (s.interpolation hD f.inner hr) hm
  have hj : ((C ×ˢ branchIndices H).card : ℝ) ≤ L ^ 4 := by
    rw [Finset.card_product, branchIndices_card]
    push_cast
    exact f.count
  have ho : (angleOrder L : ℝ) ≤ L := by linarith [s.order.2.2]
  refine ⟨S, hs, hc.trans ?_, he⟩
  calc
    _ ≤ (L ^ 4) ^ 2 * (L * B) := by gcongr
    _ = _ := by ring

theorem BranchFamily.angles {ι : Type*} {C : Finset ι} {Z : ι → ℂ → ℂ} {H : ℕ}
    {g : ℂ → ℂ} {b L R D τ v t : ℝ} (f : BranchFamily C Z H L R D)
    (s : AngleScale L) (hg : Differentiable ℂ g) (ht : 0 < τ) (ht' : τ ≤ L ^ 2)
    (hr : |v| + 64 * H ≤ D) (ha : Located g b L C Z H v t (liftError L))
    (hs : StableAt (C ×ˢ branchIndices H) (mirrors Z) v D (4 * liftError L) (mirrorError L)) :
    PeakNet g b L ∧ ∃ h : ℕ, 0 < h ∧ (h : ℝ) ≤ amp L ∧ ArcCover g b L τ h := by
  obtain ⟨K, X, Y, T, a⟩ := ha.angularLifts hg hr hs
  refine ⟨a.net s.lift.2.1 s.lift.2.2 f.count, a.cover s.boxes.1 (Real.exp_pos _).le ?_⟩
  intro h hh
  have hh' := s.dirichlet f.dimension hh
  exact ⟨(s.errors hh').1, s.total_error hh' f.indices ht ht'⟩


/- ## Holomorphic inversion of a bounded perturbation of the identity -/

structure DiskCorrection (ρ : ℂ → ℂ) (R : ℝ) : Prop where
  radius : 4 ≤ R
  hol : ∀ z : ℂ, ‖z‖ ≤ R + 2 → DifferentiableAt ℂ ρ z
  bound : ∀ z : ℂ, ‖z‖ ≤ R + 2 → ‖ρ z‖ ≤ 1

theorem DiskCorrection.derivative {ρ : ℂ → ℂ} {R : ℝ} (c : DiskCorrection ρ R)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖deriv ρ z‖ ≤ 1 / 2 := by
  have hb (w : ℂ) (hw : w ∈ Metric.closedBall z 2) : ‖w‖ ≤ R + 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w z]
  have hd : DifferentiableOn ℂ ρ (Metric.closedBall z 2) :=
    fun w hw => (c.hol w (hb w hw)).differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 2)
    (hd.diffContOnCl_ball (Set.Subset.refl _)) fun w hw =>
      c.bound w (hb w (Metric.sphere_subset_closedBall hw))

theorem DiskCorrection.lipschitz {ρ : ℂ → ℂ} {R : ℝ} (c : DiskCorrection ρ R)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖ρ w - ρ z‖ ≤ 1 / 2 * ‖w - z‖ :=
  (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => c.hol x (by linarith [mem_closedBall_zero_iff.mp hx]))
    (fun _ hx => c.derivative (mem_closedBall_zero_iff.mp hx))
    (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_zero_iff.mpr hw)

theorem DiskCorrection.lower {ρ : ℂ → ℂ} {R : ℝ} (c : DiskCorrection ρ R)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖w - z‖ ≤ 2 * ‖w + ρ w - (z + ρ z)‖ := by
  have h := norm_sub_le (w + ρ w - (z + ρ z)) (ρ w - ρ z)
  rw [show w + ρ w - (z + ρ z) - (ρ w - ρ z) = w - z by abel] at h
  linarith [c.lipschitz hz hw]

theorem DiskCorrection.solve {ρ : ℂ → ℂ} {R : ℝ} (c : DiskCorrection ρ R)
    {w : ℂ} (hw : ‖w‖ ≤ R - 1) : ∃ z : ℂ, ‖z‖ ≤ R ∧ z + ρ z = w := by
  let f := fun z => w - ρ z
  let K := Metric.closedBall (0 : ℂ) R
  have hr : 0 ≤ R := by linarith [c.radius]
  have hc : ContinuousOn ρ K := fun z hz =>
    (c.hol z (by linarith [mem_closedBall_zero_iff.mp hz])).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - z‖) K :=
    (continuousOn_const.sub hc |>.sub continuousOn_id).norm
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hr) hcont
  have hzr := mem_closedBall_zero_iff.mp hz
  have hfz : ‖f z‖ ≤ R := (norm_sub_le _ _).trans (by linarith [c.bound z (by linarith)])
  have hm : ‖f z - z‖ ≤ ‖f (f z) - f z‖ := hmin (mem_closedBall_zero_iff.mpr hfz)
  have he : f (f z) - f z = -(ρ (f z) - ρ z) := by unfold f; abel
  rw [he, norm_neg] at hm
  have hzero : ‖f z - z‖ = 0 := by linarith [c.lipschitz hzr hfz, norm_nonneg (f z - z)]
  have heq : w - ρ z = z := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨z, hzr, (sub_eq_iff_eq_add.mp heq).symm⟩

theorem DiskCorrection.inverse {ρ : ℂ → ℂ} {R : ℝ} (c : DiskCorrection ρ R) :
    ∃ U : ℂ → ℂ, ∀ w : ℂ, ‖w‖ ≤ R - 2 →
      ‖U w‖ ≤ R ∧ U w + ρ (U w) = w ∧ DifferentiableAt ℂ U w ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖z - U w‖ ≤ 2 * ‖z + ρ z - w‖ := by
  choose! U hu using fun w (hw : ‖w‖ ≤ R - 1) => c.solve hw
  refine ⟨U, ?_⟩
  intro w hw
  obtain ⟨hw', he⟩ := hu w (by linarith)
  have hnear (z : ℂ) (hz : ‖z‖ ≤ R) : ‖z - U w‖ ≤ 2 * ‖z + ρ z - w‖ := by
    have h := c.lower hw' hz
    rwa [he] at h
  refine ⟨hw', he, ?_, hnear⟩
  have hball (z : ℂ) (hz : dist z w < 1) : ‖z‖ ≤ R - 1 := by
    rw [dist_eq_norm] at hz
    linarith [norm_le_norm_sub_add z w]
  have hcont : ContinuousAt U w := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 2), by positivity, ?_⟩
    intro z hz
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hz
    obtain ⟨hr, heq⟩ := hu z (hball _ h₁)
    have h := hnear _ hr
    rw [heq] at h
    rw [dist_eq_norm] at h₂ ⊢
    linarith
  have hder := (hasDerivAt_id' (U w)).add (c.hol (U w) (by linarith)).hasDerivAt
  have hne : 1 + deriv ρ (U w) ≠ 0 := by
    intro h
    have h' : deriv ρ (U w) = -1 := by linear_combination h
    have ht := c.derivative hw'
    rw [h', norm_neg, norm_one] at ht
    norm_num at ht
  apply (HasDerivAt.of_local_left_inverse hcont hder hne ?_).differentiableAt
  exact Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun _ h => (hu _ (hball _ h)).2⟩


theorem log_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    z ∈ Complex.slitPlane ∧ z ≠ 0 ∧ ‖Complex.log z‖ ≤ 3 / 2 * ‖z - 1‖ := by
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
  rw [Complex.sub_re, Complex.one_re] at h₁
  have h₂ : 0 < z.re := by linarith
  have hn : z ≠ 0 := by intro he; rw [he, Complex.zero_re] at h₂; exact lt_irrefl _ h₂
  have h₃ := Complex.norm_log_one_add_half_le_self hz
  rw [show 1 + (z - 1) = z by abel] at h₃
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl h₂), hn, h₃⟩

theorem correction_of_log {ψ : ℂ → ℂ} {R : ℝ} (hr : 4 ≤ R)
    (hh : ∀ w : ℂ, ‖w‖ ≤ R + 2 → DifferentiableAt ℂ ψ w ∧ ‖ψ w - 1‖ ≤ 1 / 2) :
    DiskCorrection (fun w => Complex.log (ψ w)) R := by
  refine ⟨hr, ?_, ?_⟩
  · intro w hw
    obtain ⟨h, h'⟩ := hh w hw
    exact h.clog (log_near_one h').1
  · intro w hw
    have h := (hh w hw).2
    exact (log_near_one h).2.2.trans (by linarith)

theorem iTurn_lower (k : ℤ) : 4 * |(k : ℝ)| ≤ ‖iTurn k‖ := by
  rw [iTurn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by simp]
  linarith [abs_nonneg (k : ℝ), mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (k : ℝ))]

theorem exp_near_argument {z : ℂ} {δ : ℝ} (hd : δ ≤ 1) (h : ‖Complex.exp z - 1‖ ≤ δ / 4) :
    ∃ k : ℤ, ‖z - iTurn k‖ ≤ δ / 2 := by
  have ht := log_near_one (z := Complex.exp z) (by linarith)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (Complex.exp_log (Complex.exp_ne_zero z)).symm
  have he : z - iTurn k = Complex.log (Complex.exp z) := sub_eq_iff_eq_add.mpr hk
  exact ⟨k, by rw [he]; linarith [ht.2.2, norm_nonneg (Complex.exp z - 1)]⟩

theorem lift_near_identity {w z : ℂ} {v δ : ℝ} {H : ℕ} (hH : 0 < H)
    (hw : ‖w‖ ≤ H) (hv : |v| ≤ H) (hz : ‖z - 1‖ ≤ 1 / 2) (hd : δ ≤ 1)
    (he : ‖Complex.exp w * z * Complex.exp (-(v : ℂ)) - 1‖ ≤ δ / 4) :
    ∃ k ∈ branchIndices H, ‖w + Complex.log z - ((v : ℂ) + iTurn k)‖ ≤ δ / 2 := by
  have hlog := log_near_one hz
  have hh : ‖Complex.exp (w + Complex.log z - v) - 1‖ ≤ δ / 4 := by
    rw [sub_eq_add_neg (w + Complex.log z), Complex.exp_add, Complex.exp_add, Complex.exp_log hlog.2.1]
    exact he
  obtain ⟨k, hk⟩ := exp_near_argument hd hh
  have h₁ : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have h₂ : ‖(v : ℂ)‖ ≤ H := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h₃ : ‖w + Complex.log z - v‖ ≤ 2 * H + 1 :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le w (Complex.log z), hlog.2.2])
  have h₄ := norm_le_norm_sub_add (iTurn k) (w + Complex.log z - v)
  rw [norm_sub_rev] at h₄
  have h₅ : |(k : ℝ)| ≤ H := by linarith [iTurn_lower k]
  exact ⟨k, mem_branchIndices.mpr (by exact_mod_cast h₅), by rwa [← sub_sub]⟩


structure InverseChart (ψ U : ℂ → ℂ) (R : ℝ) (H : ℕ) : Prop where
  hol : ∀ w : ℂ, ‖w‖ ≤ R + 8 * H → DifferentiableAt ℂ U w
  bound : ∀ w : ℂ, ‖w‖ ≤ R + 8 * H → ‖U w‖ ≤ R + 8 * H + 2
  close : ∀ (w : ℂ) (v δ : ℝ), ‖w‖ ≤ H → |v| ≤ H → δ ≤ 1 →
    ‖Complex.exp w * ψ w * Complex.exp (-(v : ℂ)) - 1‖ ≤ δ / 4 →
      ∃ k ∈ branchIndices H, ‖w - U ((v : ℂ) + iTurn k)‖ ≤ δ

theorem inverse_chart {ψ : ℂ → ℂ} {R : ℝ} {H : ℕ} (hH : 0 < H) (hr : (H : ℝ) ≤ R)
    (hh : ∀ w : ℂ, ‖w‖ ≤ R + 8 * H + 4 → DifferentiableAt ℂ ψ w ∧ ‖ψ w - 1‖ ≤ 1 / 2) :
    ∃ U : ℂ → ℂ, InverseChart ψ U R H := by
  have h₁ : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hc := correction_of_log (by linarith : 4 ≤ R + 8 * H + 2)
    (ψ := ψ) (fun w hw => hh _ (by linarith))
  obtain ⟨U, hu⟩ := hc.inverse
  refine ⟨U, fun w hw => (hu w (by linarith)).2.2.1, fun w hw => (hu w (by linarith)).1, ?_⟩
  intro w v δ hw hv hd he
  obtain ⟨k, hk, hclose⟩ := lift_near_identity hH hw hv (hh w (by linarith)).2 hd he
  have hnorm : ‖(v : ℂ) + iTurn k‖ ≤ R + 8 * H := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (hv.trans hr) (iTurn_size (mem_branchIndices.mp hk))
  have h := (hu _ (show ‖(v : ℂ) + iTurn k‖ ≤ R + 8 * H + 2 - 2 by linarith)).2.2.2 w
    (by linarith)
  exact ⟨k, hk, h.trans (by linarith)⟩

def chartBranch (U : ℂ → ℂ) (θ q : ℝ) (w : ℂ) :=
  (θ : ℂ) * Complex.I + U w / (q : ℂ)

theorem InverseChart.branchDisk {ψ U : ℂ → ℂ} {R θ q : ℝ} {H : ℕ}
    (a : InverseChart ψ U R H) (ht : |θ| ≤ Real.pi) (hq : 1 ≤ q)
    (hroom : R + 8 * H + 2 ≤ q) : BranchDisk (chartBranch U θ q) R H := by
  have hp : 0 < q := by linarith
  constructor
  · intro w hw
    exact ((a.hol w hw).div_const _).const_add _
  · intro w hw
    rw [chartBranch]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_div,
      Complex.norm_of_nonneg hp.le]
    linarith [(div_le_one hp).mpr ((a.bound w hw).trans hroom), Real.pi_lt_four]


/- ## Coordinates in one angular cell -/

def circlePoint (b θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * (Real.exp b : ℂ)

theorem circlePoint_norm (b θ : ℝ) : ‖circlePoint b θ‖ = Real.exp b := by
  rw [circlePoint, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le]

theorem circlePoint_eq (b θ : ℝ) :
    circlePoint b θ = Complex.exp ((b : ℂ) + θ * Complex.I) := by
  rw [circlePoint, Complex.ofReal_exp, Complex.exp_add, mul_comm]

theorem circlePoint_arg {z : ℂ} (hz : ‖z‖ = 1) (b : ℝ) :
    circlePoint b z.arg = z * (Real.exp b : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  rw [circlePoint, h]

def cellCoord (t b q θ α : ℝ) : ℂ :=
  ((q * (b - t) : ℝ) : ℂ) + ((q * (θ - α) : ℝ) : ℂ) * Complex.I

theorem cellCoord_center (t b q θ : ℝ) :
    cellCoord t b q θ θ = ((q * (b - t) : ℝ) : ℂ) := by simp [cellCoord]

theorem cellCoord_bound {t b q θ α A : ℝ} (hb : |q * (b - t)| ≤ A / 2)
    (ha : |q * (θ - α)| ≤ A / 2) : ‖cellCoord t b q θ α‖ ≤ A := by
  rw [cellCoord]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem cellCoord_restore {q : ℝ} (hq : 0 < q) (t b θ α : ℝ) :
    cellCoord t b q θ α / (q : ℂ) = ((b - t : ℝ) : ℂ) + ((θ - α : ℝ) : ℂ) * Complex.I := by
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold cellCoord
  push_cast
  field_simp

theorem cellCoord_shift {q : ℝ} (hq : 0 < q) (t b θ α : ℝ) :
    logShift (circlePoint t α) (1 / q) (cellCoord t b q θ α) = circlePoint b θ := by
  rw [logShift, circlePoint_eq, circlePoint_eq, ← Complex.exp_add,
    Complex.ofReal_div, Complex.ofReal_one, one_div, inv_mul_eq_div, cellCoord_restore hq]
  push_cast
  congr 1
  ring

def derivativeProfile (g : ℂ → ℂ) (t q N α : ℝ) :=
  compensated (fun z => euler g z / (N : ℂ)) (circlePoint t α) (1 / q)

theorem derivativeProfile_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) (t q N α : ℝ) :
    Differentiable ℂ (derivativeProfile g t q N α) :=
  compensated_entire ((differentiable_id.mul hg.deriv).div_const _) _ _

theorem profile_value {g : ℂ → ℂ} {q n N v : ℝ} (hq : 0 < q)
    (hn : n = N * Real.exp v) (t b θ α : ℝ) :
    Complex.exp (cellCoord t b q θ α) *
      derivativeProfile g t q N α (cellCoord t b q θ α) * Complex.exp (-(v : ℂ)) =
      euler g (circlePoint b θ) / (n : ℂ) := by
  rw [derivativeProfile, compensated, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul, cellCoord_shift hq, Complex.exp_neg, hn, Complex.ofReal_mul,
    Complex.ofReal_exp, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring


theorem profile_center {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q) (t b N θ : ℝ) :
    derivativeProfile g t q N θ (q * (b - t) : ℝ) =
      euler g (circlePoint b θ) / ((N * Real.exp (q * (b - t)) : ℝ) : ℂ) := by
  have h := profile_value (g := g) hq (N := N)
    (show N * Real.exp (q * (b - t)) = _ from rfl) t b θ θ
  rw [cellCoord_center, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one] at h
  exact h

theorem branchShift_compare {t b q θ α δ v : ℝ} {k : ℤ} {U : ℂ → ℂ}
    (hq : 1 ≤ q) (he : ‖cellCoord t b q θ α - U ((v : ℂ) + iTurn k)‖ ≤ δ) :
    |(branchShift (chartBranch U α q) k v).re - (b - t)| ≤ δ ∧
      |θ - liftedAngles (chartBranch U α q) v k| ≤ δ := by
  have hp : 0 < q := by linarith
  let a := branchShift (chartBranch U α q) k v
  have h : ‖(((b - t : ℝ) : ℂ) + θ * Complex.I) - a‖ ≤ δ := by
    have heq : (((b - t : ℝ) : ℂ) + θ * Complex.I) - a =
        (cellCoord t b q θ α - U ((v : ℂ) + iTurn k)) / (q : ℂ) := by
      rw [sub_div, cellCoord_restore hp]
      unfold a branchShift chartBranch
      push_cast
      ring
    rw [heq, norm_div, Complex.norm_of_nonneg hp.le]
    exact (div_le_self (norm_nonneg _) hq).trans he
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hr
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero] at hi
  exact ⟨by rw [abs_sub_comm]; exact hr, hi⟩

theorem InverseChart.locates {g : ℂ → ℂ} {t b q N n v θ α R δ : ℝ} {H : ℕ} {U : ℂ → ℂ}
    (a : InverseChart (derivativeProfile g t q N α) U R H) (hq : 1 ≤ q)
    (hn : n = N * Real.exp v) (hb : |q * (b - t)| ≤ H / 2)
    (ha : |q * (θ - α)| ≤ H / 2) (hv : |v| ≤ H) (hd : δ ≤ 1)
    (he : ‖euler g (circlePoint b θ) / (n : ℂ) - 1‖ ≤ δ / 4) :
    ∃ k ∈ branchIndices H, |(branchShift (chartBranch U α q) k v).re - (b - t)| ≤ δ ∧
      |θ - liftedAngles (chartBranch U α q) v k| ≤ δ := by
  rw [← profile_value (by linarith : 0 < q) hn t b θ α] at he
  obtain ⟨k, hk, hclose⟩ := a.close _ _ _ (cellCoord_bound hb ha) hv hd he
  exact ⟨k, hk, branchShift_compare hq hclose⟩


def cellNumber (q H θ : ℝ) := ⌊2 * q * (θ + Real.pi) / H⌋₊

theorem cellNumber_bounds {q H θ : ℝ} (hq : 0 < q) (hh : 0 < H) (ht : |θ| ≤ Real.pi) :
    (cellNumber q H θ : ℝ) * H ≤ 2 * q * (θ + Real.pi) ∧
      2 * q * (θ + Real.pi) < ((cellNumber q H θ : ℝ) + 1) * H ∧
      cellNumber q H θ < ⌈16 * q / H⌉₊ := by
  have h₁ : 0 ≤ θ + Real.pi := by linarith [(abs_le.mp ht).1]
  have h₂ : (cellNumber q H θ : ℝ) ≤ 2 * q * (θ + Real.pi) / H := Nat.floor_le (by positivity)
  have h₃ : 2 * q * (θ + Real.pi) / H < (cellNumber q H θ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(le_div_iff₀ hh).mp h₂, (div_lt_iff₀ hh).mp h₃, Nat.lt_ceil.mpr ?_⟩
  apply h₂.trans_lt
  apply div_lt_div_of_pos_right _ hh
  nlinarith [(abs_le.mp ht).2, Real.pi_lt_four]

theorem angular_cells {q H : ℝ} (hq : 0 < q) (hh : 0 < H) (P : ℝ → Prop) :
    ∃ C : Finset ℝ, (C.card : ℝ) ≤ 16 * q / H + 1 ∧
      (∀ α ∈ C, |α| ≤ Real.pi ∧ P α) ∧
      ∀ θ : ℝ, |θ| ≤ Real.pi → P θ → ∃ α ∈ C, |q * (θ - α)| ≤ H / 2 := by
  classical
  let A := (Finset.range ⌈16 * q / H⌉₊).filter fun j =>
    ∃ θ : ℝ, |θ| ≤ Real.pi ∧ P θ ∧ cellNumber q H θ = j
  have he (j : ℕ) (hj : j ∈ A) : ∃ θ : ℝ, |θ| ≤ Real.pi ∧ P θ ∧ cellNumber q H θ = j :=
    (Finset.mem_filter.mp hj).2
  choose! x hx using he
  have hcard : (A.image x).card ≤ ⌈16 * q / H⌉₊ :=
    Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (Finset.card_range _))
  refine ⟨A.image x, (Nat.cast_le.mpr hcard).trans (Nat.ceil_lt_add_one (by positivity)).le, ?_, ?_⟩
  · intro α hα
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hα
    exact ⟨(hx i hi).1, (hx i hi).2.1⟩
  · intro θ ht hθ
    obtain ⟨ht₁, ht₂, ht₃⟩ := cellNumber_bounds hq hh ht
    have hj : cellNumber q H θ ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ht₃, θ, ht, hθ, rfl⟩
    obtain ⟨hα, _, heq⟩ := hx _ hj
    obtain ⟨ha₁, ha₂, _⟩ := cellNumber_bounds hq hh hα
    rw [heq] at ha₁ ha₂
    exact ⟨_, Finset.mem_image.mpr ⟨_, hj, rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩


def AvailableProfile (g : ℂ → ℂ) (t q N : ℝ) (H : ℕ) (α : ℝ) : Prop :=
  ∃ x : ℝ, |x| ≤ H / 2 ∧ ‖derivativeProfile g t q N α x - 1‖ ≤ 1 / 4

structure ProfileWindow (g : ℂ → ℂ) (t q N L : ℝ) (H : ℕ) (b n v : ℝ) : Prop where
  radius : |q * (b - t)| ≤ H / 2
  location : |v| ≤ H
  frequency : n = N * Real.exp v
  center : ∀ z : ℂ, HighPoint g b L z →
    ‖euler g (circlePoint b z.arg) / ((N * Real.exp (q * (b - t)) : ℝ) : ℂ) - 1‖ ≤ 1 / 4
  close : ∀ z : ℂ, HighPoint g b L z →
    ‖euler g (circlePoint b z.arg) / (n : ℂ) - 1‖ ≤ liftError L / 4

theorem near_one_on_disk {ψ : ℂ → ℂ} {S : ℝ} {x : ℂ} (hf : Differentiable ℂ ψ)
    (hs : 0 < S) (hb : maxMod ψ (1000 * S) ≤ 10) (hx : ‖x‖ ≤ S)
    (he : ‖ψ x - 1‖ ≤ 1 / 4) (w : ℂ) (hw : ‖w‖ ≤ S) : ‖ψ w - 1‖ ≤ 1 / 2 := by
  have h := disk_lipschitz hf (show 0 < 999 * S by positivity)
    (show maxMod ψ (S + 999 * S) ≤ 10 by rwa [show S + 999 * S = 1000 * S by ring]) hx hw
  have ht : 10 / (999 * S) * ‖w - x‖ ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [norm_sub_le w x]
  exact (norm_sub_le_norm_sub_add_norm_sub (ψ w) (ψ x) 1).trans (by linarith)

theorem AvailableProfile.chart {g : ℂ → ℂ} {t q N α R : ℝ} {H : ℕ}
    (a : AvailableProfile g t q N H α) (hg : Differentiable ℂ g) (hH : 0 < H)
    (hr : (H : ℝ) ≤ R) (hb : maxMod (derivativeProfile g t q N α)
      (1000 * (R + 8 * H + 4)) ≤ 10) :
    ∃ U, InverseChart (derivativeProfile g t q N α) U R H := by
  obtain ⟨x, hx, he⟩ := a
  have hf := derivativeProfile_entire hg t q N α
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  have hx' : ‖(x : ℂ)‖ ≤ R + 8 * H + 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  exact inverse_chart hH hr fun w hw =>
    ⟨hf w, near_one_on_disk hf (by linarith) hb hx' he w hw⟩

structure CellScale (q L R D : ℝ) (H : ℕ) : Prop where
  height : 0 < H
  slope : 1 ≤ q
  radius : (H : ℝ) ≤ R
  room : R + 8 * H + 2 ≤ q
  count : (16 * q / H + 1) * (2 * H + 1) ≤ L ^ 4
  dimension : (2 * (16 * q / H + 1) + (16 * H + 1)) * (Real.log L) ^ 4 ≤ L
  inner : 65 * (H : ℝ) ≤ D
  outer : 64 * D ≤ R
  size : D ≤ L ^ 4

theorem cell_family {g : ℂ → ℂ} {t q N L R D : ℝ} {H : ℕ}
    (hg : Differentiable ℂ g) (s : AngleScale L) (a : CellScale q L R D H)
    (hb : ∀ α : ℝ, maxMod (derivativeProfile g t q N α) (1000 * (R + 8 * H + 4)) ≤ 10) :
    ∃ (C : Finset ℝ) (Z : ℝ → ℂ → ℂ), BranchFamily C Z H L R D ∧
      ∀ b n v : ℝ, ProfileWindow g t q N L H b n v →
        Located g b L C Z H v (b - t) (liftError L) := by
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one a.slope
  have hH : 0 < (H : ℝ) := by exact_mod_cast a.height
  obtain ⟨C, hc, hα, hθ⟩ := angular_cells hq hH (AvailableProfile g t q N H)
  choose! U hu using fun α h => (hα α h).2.chart hg a.height a.radius (hb α)
  let Z := fun α => chartBranch (U α) α q
  refine ⟨C, Z, ⟨fun α h => (hu α h).branchDisk (hα α h).1 a.slope a.room, ?_, ?_, ?_,
    by linarith [a.inner], a.outer, a.size⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans a.count
  · linarith [a.inner, a.size]
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 * (C.card : ℝ) + (16 * H + 1) ≤
      2 * (16 * q / H + 1) + (16 * H + 1)) (by positivity)).trans a.dimension
  · intro b n v p z hz
    have ha : AvailableProfile g t q N H z.arg :=
      ⟨q * (b - t), p.radius, by rw [profile_center hq]; exact p.center z hz⟩
    obtain ⟨α, h, ht⟩ := hθ z.arg (Complex.abs_arg_le_pi z) ha
    obtain ⟨k, hk, he⟩ := (hu α h).locates a.slope p.frequency p.radius ht p.location
      s.lift.2.1 (p.close z hz)
    have heq := Complex.norm_mul_exp_arg_mul_I z
    rw [hz.1, Complex.ofReal_one, one_mul] at heq
    exact ⟨α, h, k, hk, z.arg, heq, he⟩


/- ## Parameters for the angular cover -/

def cellHeight (p : ℝ) := ⌈p ^ 20⌉₊
def cellRadius (p : ℝ) : ℝ := 6400 * cellHeight p
def cellDepth (p : ℝ) : ℝ := 100 * cellHeight p

theorem cellHeight_bounds {p : ℝ} (hp : 100 ≤ p) :
    p ^ 20 ≤ (cellHeight p : ℝ) ∧ (cellHeight p : ℝ) ≤ 2 * p ^ 20 := by
  have h : 1 ≤ p := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ p ^ 20)).le.trans
    (by linarith [one_le_pow₀ h (n := 20)])

theorem power_surplus {p : ℝ} (hp : 100 ≤ p) :
    100000000 * p ^ 20 ≤ p ^ 35 := by
  have h : 100000000 ≤ p ^ 15 := by
    exact (by norm_num : (100000000 : ℝ) ≤ 100 ^ 15).trans
      (pow_le_pow_left₀ (by norm_num) hp _)
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ p ^ 20)).trans_eq
    (by rw [← pow_add])

theorem cells_fit {p : ℝ} (hp : 100 ≤ p) :
    1000 * (cellRadius p + 8 * cellHeight p + 4) + 2 ≤ p ^ 35 ∧
      cellRadius p + 8 * cellHeight p + 2 ≤ p ^ 100 := by
  have h₁ := one_le_pow₀ (by linarith : 1 ≤ p) (n := 20)
  have h₂ := (cellHeight_bounds hp).2
  have h₃ := power_surplus hp
  have h₄ := pow_le_pow_right₀ (by linarith : 1 ≤ p) (by decide : 35 ≤ 100)
  unfold cellRadius
  constructor <;> linarith

theorem cell_dimension {p L : ℝ} (hp : 100 ≤ p) (hl : p ^ 96 ≤ L)
    (he : 100 ^ 6 * Real.log L ^ 24 ≤ L) :
    (2 * (16 * p ^ 100 / (cellHeight p : ℝ) + 1) + (16 * cellHeight p + 1)) *
      Real.log L ^ 4 ≤ L := by
  have h₁ : 1 ≤ p := by linarith
  have h₂ : 0 < L := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hh, hh'⟩ := cellHeight_bounds hp
  have h₃ : 0 < (cellHeight p : ℝ) := lt_of_lt_of_le (by positivity) hh
  have h₄ : 16 * p ^ 100 / (cellHeight p : ℝ) ≤ 16 * p ^ 80 := by
    rw [div_le_iff₀ h₃]
    exact (by ring : 16 * p ^ 100 = 16 * p ^ 80 * p ^ 20).trans_le
      (mul_le_mul_of_nonneg_left hh (by positivity))
  have h₅ : 2 * (16 * p ^ 100 / (cellHeight p : ℝ) + 1) + (16 * cellHeight p + 1) ≤
      100 * p ^ 80 := by
    linarith [one_le_pow₀ h₁ (n := 80), pow_le_pow_right₀ h₁ (by decide : 20 ≤ 80)]
  refine (mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ Real.log L ^ 4)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) h₂.le
  calc
    _ = (100 ^ 6 * Real.log L ^ 24) * (p ^ 96) ^ 5 := by ring
    _ ≤ L * L ^ 5 := mul_le_mul he (pow_le_pow_left₀ (by positivity) hl _) (by positivity) h₂.le
    _ = _ := by ring

theorem cell_scale {p L : ℝ} (hp : 100 ≤ p) (hl : p ^ 96 ≤ L)
    (he : 100 ^ 6 * Real.log L ^ 24 ≤ L) :
    CellScale (p ^ 100) L (cellRadius p) (cellDepth p) (cellHeight p) := by
  have h₁ : 1 ≤ p := by linarith
  have h₂ : 100 ≤ L := hp.trans ((le_self_pow₀ h₁ (by decide : 96 ≠ 0)).trans hl)
  obtain ⟨hh, hh'⟩ := cellHeight_bounds hp
  have h₃ : 0 < (cellHeight p : ℝ) := lt_of_lt_of_le (by positivity) hh
  have h₄ : 16 * p ^ 100 / (cellHeight p : ℝ) ≤ 16 * L := by
    rw [div_le_iff₀ h₃]
    calc
      _ = 16 * p ^ 80 * p ^ 20 := by ring
      _ ≤ _ := by gcongr; exact (pow_le_pow_right₀ h₁ (by decide : 80 ≤ 96)).trans hl
  have h₅ : (cellHeight p : ℝ) ≤ 2 * L :=
    hh'.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h₁ (by decide : 20 ≤ 96)).trans hl)
      (by norm_num))
  have h₆ : 200 * L ^ 2 ≤ L ^ 4 := by
    calc
      _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  refine ⟨by exact_mod_cast h₃, one_le_pow₀ h₁, by unfold cellRadius; linarith,
    (cells_fit hp).2, ?_, cell_dimension hp hl he, by unfold cellDepth; linarith,
    by unfold cellRadius cellDepth; linarith, ?_⟩
  · calc
      _ ≤ (17 * L) * (5 * L) := by gcongr <;> linarith
      _ ≤ _ := by linarith [sq_nonneg L]
  · unfold cellDepth
    nlinarith


/- ## Analytic estimates on a regular band -/

def bandTime (t q x : ℝ) := t + 1 / q * x

structure RegularBand (g : ℂ → ℂ) (t q L S : ℝ) : Prop where
  entire : Differentiable ℂ g
  slope : 0 < q
  width : 0 < S
  value : maxMod g (Real.exp t) = Real.exp L
  bound : ∀ x : ℝ, |x| ≤ S → maxMod g (Real.exp (bandTime t q x)) ≤ Real.exp (L + x + 1)

theorem RegularBand.compensated_bound {g : ℂ → ℂ} {z : ℂ} {t q L S : ℝ}
    (a : RegularBand g t q L S) (hz : ‖z‖ = Real.exp t) :
    maxMod (compensated g z (1 / q)) S ≤ 3 * Real.exp L := by
  apply maxMod_le a.width.le
  intro w hw
  have h := (norm_le_maxMod a.entire.continuous (logShift_norm hz (1 / q) w).le).trans
    (a.bound w.re ((Complex.abs_re_le_norm _).trans hw))
  rw [compensated, norm_mul, Complex.norm_exp, Complex.neg_re]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show -w.re + (L + w.re + 1) = 1 + L by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)

theorem logShift_deriv (z : ℂ) (d : ℝ) (w : ℂ) :
    HasDerivAt (logShift z d) ((d : ℂ) * logShift z d w) w := by
  have h := (((hasDerivAt_id' w).const_mul (d : ℂ)).cexp).const_mul z
  unfold logShift
  convert h using 1
  ring

theorem compensated_deriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) (d : ℝ) (w : ℂ) :
    deriv (compensated g z d) w + compensated g z d w =
      (d : ℂ) * Complex.exp (-w) * euler g (logShift z d w) := by
  have h := ((hasDerivAt_id' w).neg.cexp).mul
    ((hg (logShift z d w)).hasDerivAt.comp w (logShift_deriv z d w))
  simp only [Pi.neg_apply] at h
  rw [show compensated g z d = (fun w => Complex.exp (-w)) * (g ∘ logShift z d) from rfl,
    h.deriv]
  simp only [Pi.mul_apply, Function.comp_apply, euler]
  ring

theorem derivativeProfile_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g) (t q L α : ℝ) (w : ℂ) :
    derivativeProfile g t q (q * Real.exp L) α w =
      (deriv (compensated g (circlePoint t α) (1 / q)) w +
        compensated g (circlePoint t α) (1 / q) w) / (Real.exp L : ℂ) := by
  rw [compensated_deriv hg, derivativeProfile, compensated, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

theorem disk_derivative_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {S D M : ℝ}
    (hb : maxMod f S ≤ M) (hd : 0 < D) {w : ℂ} (hw : ‖w‖ + D ≤ S) :
    ‖deriv f w‖ ≤ M / D := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd hf.diffContOnCl
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  exact (norm_le_maxMod hf.continuous
    (show ‖z‖ ≤ S by linarith [norm_le_norm_sub_add z w])).trans hb

theorem RegularBand.profile_bound {g : ℂ → ℂ} {t q L S R : ℝ}
    (a : RegularBand g t q L S) (hr : 0 ≤ R) (hS : R + 1 ≤ S) (α : ℝ) :
    maxMod (derivativeProfile g t q (q * Real.exp L) α) R ≤ 10 := by
  apply maxMod_le hr
  intro w hw
  have hf := compensated_entire a.entire (circlePoint t α) (1 / q)
  have hb := a.compensated_bound (circlePoint_norm t α)
  have hd := disk_derivative_bound hf hb zero_lt_one (w := w) (by linarith)
  have he := (norm_le_maxMod hf.continuous (show ‖w‖ ≤ S by linarith)).trans hb
  rw [derivativeProfile_eq a.entire, norm_div, Complex.norm_of_nonneg (Real.exp_pos _).le,
    div_le_iff₀ (Real.exp_pos L)]
  exact (norm_add_le _ _).trans (by linarith [Real.exp_pos L])


theorem tangent_bound {f : ℂ → ℂ} {K E : ℝ} (hf : Differentiable ℂ f)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hd : maxMod (deriv f) (3 * K + 1) ≤ E)
    {x y : ℂ} (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) :
    ‖f y - f x - deriv f x * (y - x)‖ ≤ E * ‖y - x‖ ^ 2 := by
  let F := fun z => f z - deriv f x * (z - x)
  have hF (z : ℂ) : HasDerivAt F (deriv f z - deriv f x) z := by
    have hh := (hf z).hasDerivAt.sub (((hasDerivAt_id' z).sub_const x).const_mul (deriv f x))
    rw [mul_one] at hh
    exact hh
  have hb (z : ℂ) (hz : z ∈ Metric.closedBall x ‖y - x‖) : ‖deriv F z‖ ≤ E * ‖y - x‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz' : ‖z‖ ≤ 3 * K := by linarith [norm_le_norm_sub_add z x, norm_sub_le y x]
    rw [(hF z).deriv]
    have h := disk_lipschitz hf.deriv zero_lt_one hd (show ‖x‖ ≤ 3 * K by linarith) hz'
    rw [div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz he)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hF z).differentiableAt) hb (Metric.mem_closedBall_self (norm_nonneg _))
    (show y ∈ Metric.closedBall x ‖y - x‖ by rw [Metric.mem_closedBall, dist_eq_norm])
  rw [show F y - F x = f y - f x - deriv f x * (y - x) by unfold F; ring, mul_assoc,
    ← pow_two] at h
  exact h

theorem real_tangent_bound {f : ℂ → ℂ} {K E : ℝ} (hf : Differentiable ℂ f)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hd : maxMod (deriv f) (3 * K + 1) ≤ E)
    {x y : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) :
    |(f y).re - (f x).re - (deriv f x).re * (y - x)| ≤ E * (y - x) ^ 2 := by
  have h := tangent_bound hf hk he hd (x := x) (y := y)
    (by rwa [Complex.norm_real, Real.norm_eq_abs]) (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hr := (Complex.abs_re_le_norm _).trans h
  rw [← Complex.ofReal_sub, Complex.sub_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at hr
  exact hr

theorem RegularBand.compensated_derivative {g : ℂ → ℂ} {t q L S K : ℝ}
    (a : RegularBand g t q L S) {z : ℂ} (hz : ‖z‖ = Real.exp t)
    (hk : 0 ≤ K) (hS : 3 * K + 1 ≤ S / 2) :
    maxMod (deriv (compensated g z (1 / q))) (3 * K + 1) ≤ 6 * Real.exp L / S := by
  have hs := a.width
  have hf := compensated_entire a.entire z (1 / q)
  apply maxMod_le (by positivity)
  intro w hw
  exact (disk_derivative_bound hf (a.compensated_bound hz) (by positivity : 0 < S / 2)
    (w := w) (by linarith)).trans_eq (by ring)


def bandPeak (g : ℂ → ℂ) (t q x : ℝ) := realPeak g (bandTime t q x) / Real.exp x

theorem bandPeak_eq (g : ℂ → ℂ) (t q x : ℝ) :
    Real.exp x * bandPeak g t q x = realPeak g (bandTime t q x) :=
  mul_div_cancel₀ _ (Real.exp_pos _).ne'

theorem compensated_rotate (g : ℂ → ℂ) (z : ℂ) (d : ℝ) (x : ℝ) (w : ℂ) :
    Complex.exp w * compensated g z d ((x : ℂ) + w) =
      (Real.exp (-x) : ℂ) * g (logShift z d ((x : ℂ) + w)) := by
  rw [compensated, ← mul_assoc, ← Complex.exp_add, show w + -((x : ℂ) + w) = -(x : ℂ) by ring,
    Complex.ofReal_exp, Complex.ofReal_neg]

theorem compensated_peak {g : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hg : Differentiable ℂ g) (hz : ‖z‖ = Real.exp t) (q x : ℝ) {w : ℂ} (hw : w.re = 0) :
    (Complex.exp w * compensated g z (1 / q) ((x : ℂ) + w)).re ≤ bandPeak g t q x := by
  have h : ‖logShift z (1 / q) ((x : ℂ) + w)‖ = Real.exp (bandTime t q x) := by
    rw [logShift_norm hz, Complex.add_re, Complex.ofReal_re, hw, add_zero]
    rfl
  rw [compensated_rotate, Complex.re_ofReal_mul, Real.exp_neg, inv_mul_eq_div, bandPeak]
  exact div_le_div_of_nonneg_right (re_le_peak hg h.le) (Real.exp_pos _).le

theorem compensated_peak_real {g : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hg : Differentiable ℂ g) (hz : ‖z‖ = Real.exp t) (q x : ℝ) :
    (compensated g z (1 / q) x).re ≤ bandPeak g t q x := by
  simpa only [Complex.exp_zero, one_mul, add_zero] using
    compensated_peak hg hz q x (w := 0) rfl

theorem bandPeak_attained {g : ℂ → ℂ} (hg : Differentiable ℂ g) (t q x : ℝ) :
    ∃ z : ℂ, ‖z‖ = Real.exp t ∧ (compensated g z (1 / q) x).re = bandPeak g t q x := by
  obtain ⟨w, hw, he⟩ := peak_attained hg (bandTime t q x)
  let z := w * Complex.exp (-((1 / q : ℝ) : ℂ) * x)
  have hz : ‖z‖ = Real.exp t := by
    rw [show z = _ from rfl, norm_mul, hw, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_add]
    unfold bandTime
    congr 1
    ring
  have hz' : logShift z (1 / q) x = w := by
    unfold logShift z
    rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  refine ⟨z, hz, ?_⟩
  rw [compensated, hz', ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    he, Real.exp_neg, inv_mul_eq_div, bandPeak]


theorem RegularBand.variation {g : ℂ → ℂ} {t q L S : ℝ}
    (a : RegularBand g t q L S) {z : ℂ} (hz : ‖z‖ = Real.exp t)
    {w : ℂ} (hw : ‖w‖ ≤ S / 2) :
    ‖compensated g z (1 / q) w - g z‖ ≤ 6 * Real.exp L / S * ‖w‖ := by
  have hs := a.width
  have hh : maxMod (compensated g z (1 / q)) (S / 2 + S / 2) ≤ 3 * Real.exp L := by
    rw [add_halves]
    exact a.compensated_bound hz
  have h := disk_lipschitz (compensated_entire a.entire _ _) (by positivity : 0 < S / 2)
    hh (show ‖(0 : ℂ)‖ ≤ S / 2 by rw [norm_zero]; positivity) hw
  rwa [compensated_zero, sub_zero, show 3 * Real.exp L / (S / 2) = 6 * Real.exp L / S by ring] at h

theorem RegularBand.peak_bound {g : ℂ → ℂ} {t q L S K x : ℝ}
    (a : RegularBand g t q L S) (hS : K + 10 ≤ S / 2) (hx : |x| ≤ K) :
    |bandPeak g t q x - Real.exp L| ≤ 6 * Real.exp L / S * (K + 10) := by
  have hs := a.width
  have hx' : ‖(x : ℂ)‖ ≤ K := by rwa [Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · obtain ⟨z, hz, he⟩ := maxMod_sphere_attained a.entire (Real.exp_pos t)
    rw [a.value] at he
    obtain ⟨w, _, hw, _, hr, _, hrot, _⟩ := opposite_angles (g z)
    have hn := (norm_add_le (x : ℂ) w).trans (add_le_add hx' hw)
    have h := a.variation hz (hn.trans hS)
    have hh : ‖Complex.exp w * compensated g z (1 / q) ((x : ℂ) + w) -
        Complex.exp w * g z‖ ≤ 6 * Real.exp L / S * (K + 10) := by
      rw [← mul_sub, norm_mul, Complex.norm_exp, hr, Real.exp_zero, one_mul]
      exact h.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have h' := (abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1
    rw [Complex.sub_re, hrot, Complex.ofReal_re, he] at h'
    linarith [compensated_peak a.entire hz q x hr]
  · obtain ⟨z, hz, he⟩ := bandPeak_attained a.entire t q x
    have h := a.variation hz (hx'.trans (by linarith))
    have h' := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).2
    rw [Complex.sub_re, he] at h'
    have hm := (Complex.re_le_norm (g z)).trans
      ((norm_le_maxMod a.entire.continuous hz.le).trans_eq a.value)
    linarith [mul_le_mul_of_nonneg_left (show ‖(x : ℂ)‖ ≤ K + 10 by linarith)
      (by positivity : 0 ≤ 6 * Real.exp L / S)]


/-- The active first derivatives of the normalized maximum support it up to
a quadratic error. A choice at a tie can be made independently at each point. -/
structure PeakEnvelope (F d : ℝ → ℝ) (A E K : ℝ) : Prop where
  width : 0 ≤ K
  error : 0 ≤ E
  value : ∀ x : ℝ, |x| ≤ K → |F x - A| ≤ E * (K + 10)
  slope : ∀ x : ℝ, |x| ≤ K → |d x| ≤ E
  tangent : ∀ x y : ℝ, |x| ≤ K → |y| ≤ K →
    F x + d x * (y - x) - E * (y - x) ^ 2 ≤ F y

theorem RegularBand.envelope {g : ℂ → ℂ} {t q L S K : ℝ} (a : RegularBand g t q L S)
    (hk : 0 ≤ K) (hS : 3 * K + 10 ≤ S / 2) :
    ∃ d : ℝ → ℝ, PeakEnvelope (bandPeak g t q) d (Real.exp L) (6 * Real.exp L / S) K := by
  choose z hz he using bandPeak_attained a.entire t q
  let f := fun x => compensated g (z x) (1 / q)
  have hd (x : ℝ) : maxMod (deriv (f x)) (3 * K + 1) ≤ 6 * Real.exp L / S :=
    a.compensated_derivative (hz x) hk (by linarith)
  have hf (x : ℝ) : Differentiable ℂ (f x) := compensated_entire a.entire _ _
  have hs := a.width
  refine ⟨fun x => (deriv (f x) x).re, hk, by positivity,
    fun _ hx => a.peak_bound (by linarith) hx, ?_, ?_⟩
  · intro x hx
    exact (Complex.abs_re_le_norm _).trans ((norm_le_maxMod (hf x).deriv.continuous
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)).trans (hd x))
  · intro x y hx hy
    have hb := (abs_le.mp (real_tangent_bound (hf x) hk (by positivity) (hd x) hx hy)).1
    have hm : (f x y).re ≤ bandPeak g t q y := compensated_peak_real a.entire (hz x) q y
    have he' : (f x x).re = bandPeak g t q x := he x
    linarith

def peakFrequency (F d : ℝ → ℝ) (q x : ℝ) := q * Real.exp x * (F x + d x)

theorem PeakEnvelope.frequency_bound {F d : ℝ → ℝ} {A E K x : ℝ}
    (a : PeakEnvelope F d A E K) (hx : |x| ≤ K) :
    |F x + d x - A| ≤ E * (K + 11) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (a.value x hx)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (a.slope x hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem PeakEnvelope.lower_slope {F d : ℝ → ℝ} {A E K x y : ℝ}
    (a : PeakEnvelope F d A E K) (hx : |x| ≤ K) (hy : |y| ≤ K) (hxy : x ≤ y) :
    -(2 * E) * (y - x) ≤ d y - d x := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [a.tangent x y hx hy, a.tangent y x hy hx]

theorem PeakEnvelope.lower_change {F d : ℝ → ℝ} {A E K x y : ℝ}
    (a : PeakEnvelope F d A E K) (hx : |x| ≤ K) (hy : |y| ≤ K) (hxy : x ≤ y) :
    -(E * (2 * K + 3)) * (y - x) ≤ (F y + d y) - (F x + d x) := by
  have h := sub_nonneg.mpr hxy
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp (a.slope x hx)).1 h
  have h₂ : y - x ≤ 2 * K := by linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg a.error h)
  linarith only [h₁, h₃, a.tangent x y hx hy, a.lower_slope hx hy hxy]


theorem exp_linear_lower (x y : ℝ) : Real.exp x * (y - x) ≤ Real.exp y - Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith

theorem PeakEnvelope.spacing {F d : ℝ → ℝ} {A E K x y q : ℝ}
    (a : PeakEnvelope F d A E K) (hq : 0 < q) (hx : |x| ≤ K) (hy : |y| ≤ K) (hxy : x ≤ y) :
    (A - E * (3 * K + 14)) * q * (Real.exp y - Real.exp x) ≤
      peakFrequency F d q y - peakFrequency F d q x := by
  have h₁ := (abs_le.mp (a.frequency_bound hy)).1
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))
  have h₃ := mul_le_mul_of_nonneg_left (a.lower_change hx hy hxy) (Real.exp_pos x).le
  have h₄ := mul_le_mul_of_nonneg_left (exp_linear_lower x y)
    (mul_nonneg a.error (by linarith [a.width] : 0 ≤ 2 * K + 3))
  unfold peakFrequency
  rw [show q * Real.exp y * (F y + d y) - q * Real.exp x * (F x + d x) =
        q * (Real.exp y * (F y + d y) - Real.exp x * (F x + d x)) by ring,
    mul_comm (A - _), mul_assoc, mul_le_mul_iff_right₀ hq]
  linarith only [h₂, h₃, h₄]

theorem exp_small_bounds {h : ℝ} (hh : |h| ≤ 1) :
    1 + h + h ^ 2 / 4 ≤ Real.exp h ∧ Real.exp h ≤ 3 ∧
      |Real.exp h - 1| ≤ 3 * |h| := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hh
  have h₃ : Real.exp h ≤ 3 := (Real.exp_le_exp.mpr h₂).trans (by linarith [Real.exp_one_lt_d9])
  have h₄ : 0 ≤ 1 + h / 2 := by linarith
  have h₅ := pow_le_pow_left₀ h₄ (by linarith [Real.add_one_le_exp (h / 2)] :
    1 + h / 2 ≤ Real.exp (h / 2)) 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at h₅
  refine ⟨by linarith, h₃, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [Real.add_one_le_exp h, neg_le_abs h, abs_nonneg h]
  · have h₆ := exp_linear_lower h 0
    rw [Real.exp_zero] at h₆
    linarith [mul_le_mul_of_nonneg_left (le_abs_self h) (Real.exp_pos h).le,
      mul_le_mul_of_nonneg_right h₃ (abs_nonneg h)]

theorem exponential_tangent {u v d E h : ℝ} (he : 0 ≤ E) (hu : 24 * E ≤ u)
    (hd : |d| ≤ E) (hh : |h| ≤ 1) (hv : u + d * h - E * h ^ 2 ≤ v) :
    u + (u + d) * h ≤ Real.exp h * v := by
  obtain ⟨h₁, h₂, h₃⟩ := exp_small_bounds hh
  have h₄ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ u)
  have h₅ := mul_le_mul_of_nonneg_left hv (Real.exp_pos h).le
  have h₆ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ E * h ^ 2)
  have h₇ : |(Real.exp h - 1) * d * h| ≤ 3 * E * h ^ 2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (3 * |h|) * E * |h| := by gcongr
      _ = _ := by rw [mul_right_comm _ E, mul_assoc 3, ← sq, sq_abs]; ring
  linarith only [h₄, h₅, h₆, (abs_le.mp h₇).1,
    mul_le_mul_of_nonneg_right hu (sq_nonneg h)]

theorem PeakEnvelope.support {F d : ℝ → ℝ} {A E K x y q : ℝ}
    (a : PeakEnvelope F d A E K) (hq : 0 < q) (hA : E * (K + 34) ≤ A)
    (hx : |x| ≤ K) (hy : |y| ≤ K) (hxy : |y - x| ≤ 1) :
    Real.exp x * F x + peakFrequency F d q x * ((1 / q) * (y - x)) ≤ Real.exp y * F y := by
  have h := exponential_tangent a.error
    (by linarith [(abs_le.mp (a.value x hx)).1] : 24 * E ≤ F x)
    (a.slope x hx) hxy (a.tangent x y hx hy)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  rw [← mul_assoc, ← Real.exp_add, add_sub_cancel] at h'
  unfold peakFrequency
  exact (by field_simp : Real.exp x * F x + q * Real.exp x * (F x + d x) *
    (1 / q * (y - x)) = Real.exp x * (F x + (F x + d x) * (y - x))).trans_le h'


/-- The frequencies are indexed by scaled logarithmic displacements. -/
structure FrequencyLaw (g : ℂ → ℂ) (t q L K ε : ℝ) (n : ℝ → ℝ) : Prop where
  slope : 0 < q
  accuracy : 0 ≤ ε
  small : ε ≤ 1 / 100
  size : ∀ x : ℝ, |x| ≤ K →
    |n x - q * Real.exp L * Real.exp x| ≤ ε * (q * Real.exp L * Real.exp x)
  peak : ∀ x : ℝ, |x| ≤ K → Real.exp L / 2 * Real.exp x ≤ realPeak g (bandTime t q x)
  spacing : ∀ x y : ℝ, |x| ≤ K → |y| ≤ K → x ≤ y →
    (1 - ε) * (q * Real.exp L * Real.exp y - q * Real.exp L * Real.exp x) ≤ n y - n x
  support : ∀ x y : ℝ, |x| ≤ K → |y| ≤ K → |y - x| ≤ 1 →
    realPeak g (bandTime t q x) + n x * (1 / q * (y - x)) ≤ realPeak g (bandTime t q y)

theorem RegularBand.frequencies {g : ℂ → ℂ} {t q L S K ε : ℝ} (a : RegularBand g t q L S)
    (hk : 0 ≤ K) (hS : 3 * K + 10 ≤ S / 2) (he : 0 ≤ ε) (hs : ε ≤ 1 / 100)
    (hcost : 6 * (3 * K + 34) ≤ ε * S) :
    ∃ n, FrequencyLaw g t q L K ε n := by
  obtain ⟨d, b⟩ := a.envelope hk hS
  have hq := a.slope
  have h₀ := a.width
  have h₁ : 6 * Real.exp L / S * (3 * K + 34) ≤ ε * Real.exp L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h₀]
    linarith only [mul_le_mul_of_nonneg_right hcost (Real.exp_pos L).le]
  have h₂ := mul_le_mul_of_nonneg_right hs (Real.exp_pos L).le
  have h₃ := mul_nonneg b.error hk
  have h₄ := b.error
  refine ⟨peakFrequency (bandPeak g t q) d q, hq, he, hs, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := (b.frequency_bound hx).trans (by linarith : _ ≤ ε * Real.exp L)
    rw [peakFrequency, show q * Real.exp x * (bandPeak g t q x + d x) -
      q * Real.exp L * Real.exp x = (q * Real.exp x) * (bandPeak g t q x + d x - Real.exp L)
        by ring, abs_mul, abs_of_pos (by positivity : 0 < q * Real.exp x)]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q * Real.exp x)).trans_eq (by ring)
  · intro x hx
    have ht : Real.exp L / 2 ≤ bandPeak g t q x := by
      linarith [(abs_le.mp (b.value x hx)).1, Real.exp_pos L]
    rw [← bandPeak_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  · intro x y hx hy hxy
    refine le_trans ?_ (b.spacing hq hx hy hxy)
    have h : (1 - ε) * Real.exp L ≤ Real.exp L - 6 * Real.exp L / S * (3 * K + 14) :=
      by linarith
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hq.le)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))
    linarith only [hm]
  · intro x y hx hy hxy
    rw [← bandPeak_eq, ← bandPeak_eq g t q y]
    exact b.support hq (by linarith [Real.exp_pos L]) hx hy hxy


theorem FrequencyLaw.mono {g : ℂ → ℂ} {t q L K ε : ℝ} {n : ℝ → ℝ}
    (a : FrequencyLaw g t q L K ε n) {x y : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K)
    (hxy : x ≤ y) : n x ≤ n y := by
  have hq := a.slope
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy)
    (by positivity : 0 ≤ q * Real.exp L)
  exact sub_nonneg.mp ((mul_nonneg (by linarith [a.small] : 0 ≤ 1 - ε)
    (sub_nonneg.mpr hh)).trans (a.spacing x y hx hy hxy))

def UpperTangent (g : ℂ → ℂ) (b n ρ J : ℝ) : Prop :=
  ∀ w : ℝ, |w| ≤ ρ → realPeak g (b + w) ≤ realPeak g b + n * w + J * ρ

theorem FrequencyLaw.upper {g : ℂ → ℂ} {t q L K ε : ℝ} {n : ℝ → ℝ}
    (a : FrequencyLaw g t q L K ε n) {u x v ρ J : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K)
    (hr : 0 ≤ ρ) (hr' : q * ρ ≤ 1) (h₁ : u ≤ x - q * ρ) (h₂ : x + q * ρ ≤ v)
    (h₃ : n v - n u ≤ J) : UpperTangent g (bandTime t q x) (n x) ρ J := by
  intro w hw
  have hq := a.slope
  have hp := mul_nonneg hq.le hr
  let y := x + q * w
  have he : |y - x| ≤ q * ρ := by
    rw [show y - x = q * w by unfold y; ring, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left hw hq.le
  have huy : u ≤ y := by linarith [(abs_le.mp he).1]
  have hyv : y ≤ v := by linarith [(abs_le.mp he).2]
  have hy : |y| ≤ K := abs_le.mpr
    ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hv).2]⟩
  have hx : |x| ≤ K := abs_le.mpr
    ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hv).2]⟩
  have hn : |n y - n x| ≤ J := by
    have hy₁ := a.mono hu hy huy
    have hy₂ := a.mono hy hv hyv
    have hx₁ := a.mono hu hx (by linarith)
    have hx₂ := a.mono hx hv (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := a.support y x hy hx (by rw [abs_sub_comm]; exact he.trans hr')
  have ht : bandTime t q y = bandTime t q x + w := by
    unfold bandTime y
    field_simp
    ring
  rw [ht, show 1 / q * (x - y) = -w by unfold y; field_simp; ring] at hb
  have hj : (n y - n x) * w ≤ J * ρ :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hn hw (abs_nonneg _) ((abs_nonneg _).trans hn))
  linarith only [hb, hj]

theorem upper_peakWindow {g : ℂ → ℂ} {b n L : ℝ}
    (a : UpperTangent g b n (windowShift L) (amp L ^ 80 / 2)) : PeakWindow g b L n := by
  intro w hw
  linarith only [a w hw]

/-- Exponentiating a tangent error converts a one-sided real-part estimate
into a modulus estimate, so a single Cauchy estimate controls both components. -/
def tangentExp (g : ℂ → ℂ) (z : ℂ) (n M : ℝ) (w : ℂ) :=
  Complex.exp ((g (z * Complex.exp w) - g z - (n : ℂ) * w) / (M : ℂ))

theorem tangentExp_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) (n M : ℝ) :
    Differentiable ℂ (tangentExp g z n M) := by
  unfold tangentExp
  fun_prop

theorem tangentExp_deriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) (n M : ℝ) :
    deriv (tangentExp g z n M) 0 = (euler g z - n) / (M : ℂ) := by
  have hd := (Complex.hasDerivAt_exp 0).const_mul z
  have h := (((((hg (z * Complex.exp 0)).hasDerivAt.comp 0 hd).sub_const (g z)).sub
    ((hasDerivAt_id' (0 : ℂ)).const_mul (n : ℂ))).div_const (M : ℂ)).cexp
  have he : HasDerivAt (tangentExp g z n M) ((euler g z - n) / (M : ℂ)) 0 := by
    unfold tangentExp
    convert h using 1 <;> simp [euler, mul_comm]
  exact he.deriv


theorem UpperTangent.euler {g : ℂ → ℂ} {b n ρ J M : ℝ} {z : ℂ}
    (a : UpperTangent g b n ρ J) (hg : Differentiable ℂ g) (hr : 0 < ρ) (hm : 0 < M)
    (hz : ‖z‖ = Real.exp b) (he : realPeak g b - (g z).re + J * ρ ≤ M) :
    ‖euler g z - n‖ ≤ 3 * M / ρ := by
  have hb : maxMod (tangentExp g z n M) ρ ≤ 3 := by
    apply maxMod_le hr.le
    intro w hw
    have h : ‖z * Complex.exp w‖ = Real.exp (b + w.re) := by
      rw [norm_mul, hz, Complex.norm_exp, Real.exp_add]
    have h₁ := re_le_peak hg h.le
    have h₂ := a w.re ((Complex.abs_re_le_norm _).trans hw)
    rw [tangentExp, Complex.norm_exp, Complex.div_ofReal_re, Complex.sub_re, Complex.sub_re,
      Complex.re_ofReal_mul]
    refine (Real.exp_le_exp.mpr ?_).trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
    rw [div_le_iff₀ hm]
    linarith
  have h := disk_derivative_bound (tangentExp_entire hg z n M) hb hr (w := 0) (by simp)
  rw [tangentExp_deriv hg, norm_div, Complex.norm_of_nonneg hm.le, div_le_iff₀ hm] at h
  exact h.trans_eq (by ring)

def derivativeShift (L : ℝ) := 1 / amp L ^ 5

theorem high_euler_bound {g : ℂ → ℂ} {b n L : ℝ}
    (hg : Differentiable ℂ g) (s : ProjectionScale L)
    (a : UpperTangent g b n (derivativeShift L) (amp L ^ 97))
    {z : ℂ} (hz : HighPoint g b L z) :
    ‖euler g (circlePoint b z.arg) - n‖ ≤ 6 * amp L ^ 97 := by
  have hp := amp_pos L
  have he : amp L ^ 97 * derivativeShift L = amp L ^ 92 := by
    unfold derivativeShift
    field_simp
  have hb : realPeak g b - (g (circlePoint b z.arg)).re +
      amp L ^ 97 * derivativeShift L ≤ 2 * amp L ^ 92 := by
    rw [he, circlePoint_arg hz.1]
    linarith [hz.2, pow_le_pow_right₀ s.one (by decide : 90 ≤ 92)]
  refine (a.euler hg (by unfold derivativeShift; positivity) (by positivity)
    (circlePoint_norm _ _) hb).trans_eq ?_
  unfold derivativeShift
  field_simp
  ring

theorem relative_error {z : ℂ} {m r : ℝ} (hm : 0 < m) (he : ‖z - m‖ ≤ r * m) :
    ‖z / (m : ℂ) - 1‖ ≤ r := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← div_self hn, ← sub_div, norm_div, Complex.norm_of_nonneg hm.le, div_le_iff₀ hm]
  exact he

theorem high_euler_relative {g : ℂ → ℂ} {b n L : ℝ}
    (hg : Differentiable ℂ g) (s : ProjectionScale L) (hn : Real.exp L / 2 ≤ n)
    (a : UpperTangent g b n (derivativeShift L) (amp L ^ 97))
    {z : ℂ} (hz : HighPoint g b L z) :
    ‖euler g (circlePoint b z.arg) / (n : ℂ) - 1‖ ≤ liftError L / 4 := by
  have hn' := lt_of_lt_of_le (by positivity) hn
  have hp := amp_pos L
  apply relative_error hn'
  refine (high_euler_bound hg s a hz).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by unfold liftError; positivity))
  rw [← amp_whole]
  unfold liftError
  field_simp
  nlinarith [s.large]


theorem high_euler_model {g : ℂ → ℂ} {b n m L : ℝ}
    (hg : Differentiable ℂ g) (s : ProjectionScale L) (hm : Real.exp L ≤ m)
    (hn : |n - m| ≤ m / 100)
    (a : UpperTangent g b n (derivativeShift L) (amp L ^ 97))
    {z : ℂ} (hz : HighPoint g b L z) :
    ‖euler g (circlePoint b z.arg) / (m : ℂ) - 1‖ ≤ 1 / 4 := by
  apply relative_error ((Real.exp_pos _).trans_le hm)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (n : ℂ) _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← amp_whole] at hm
  linarith [high_euler_bound hg s a hz, s.gap (by decide : 97 < 100),
    pow_nonneg (amp_pos L).le 97]

theorem bandTime_restore {q : ℝ} (hq : 0 < q) (t x : ℝ) :
    q * (bandTime t q x - t) = x := by
  unfold bandTime
  field_simp
  ring

theorem log_at_model {N x n : ℝ} (hN : 0 < N)
    (hn : |n - N * Real.exp x| ≤ N * Real.exp x / 100) :
    0 < n ∧ n = N * Real.exp (Real.log (n / N)) ∧ |Real.log (n / N) - x| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hn
  have hp : 0 < N * Real.exp x := by positivity
  have hn' : 0 < n := by linarith
  have hl : 0 < n / N := by positivity
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine ⟨hn', by rw [Real.exp_log hl, mul_div_cancel₀ _ hN.ne'], abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [le_sub_iff_add_le, Real.le_log_iff_exp_le hl, Real.exp_add, Real.exp_neg,
      inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) hN]
    linarith [mul_le_mul_of_nonneg_left he hn'.le]
  · rw [sub_le_iff_le_add, Real.log_le_iff_le_exp hl, Real.exp_add, div_le_iff₀ hN]
    linarith only [h₂, hp, mul_le_mul_of_nonneg_right he hp.le]

theorem FrequencyLaw.model {g : ℂ → ℂ} {t q L K ε : ℝ} {n : ℝ → ℝ}
    (a : FrequencyLaw g t q L K ε n) {x : ℝ} (hx : |x| ≤ K) :
    |n x - q * Real.exp L * Real.exp x| ≤ q * Real.exp L * Real.exp x / 100 := by
  have hq := a.slope
  exact (a.size x hx).trans (by
    linarith only [mul_le_mul_of_nonneg_right a.small
      (by positivity : 0 ≤ q * Real.exp L * Real.exp x)])

theorem FrequencyLaw.profile {g : ℂ → ℂ} {t q L K ε : ℝ} {n : ℝ → ℝ} {H : ℕ}
    (a : FrequencyLaw g t q L K ε n) (hg : Differentiable ℂ g) (s : ProjectionScale L)
    (hq : 1 ≤ q) (hH : 2 ≤ (H : ℝ)) {x : ℝ} (hx : |x| ≤ K) (hx₀ : 0 ≤ x)
    (hxH : |x| ≤ H / 2)
    (hb : UpperTangent g (bandTime t q x) (n x) (derivativeShift L) (amp L ^ 97)) :
    ProfileWindow g t q (q * Real.exp L) L H (bandTime t q x) (n x)
      (Real.log (n x / (q * Real.exp L))) := by
  have hq' := a.slope
  have he := a.model hx
  have hm : Real.exp L ≤ q * Real.exp L * Real.exp x :=
    (le_mul_of_one_le_left (Real.exp_pos _).le hq).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hx₀))
  obtain ⟨_, hn, hv⟩ := log_at_model (by positivity) he
  have hv' := abs_le.mp hv
  have hn' : Real.exp L / 2 ≤ n x := by linarith [(abs_le.mp he).1, Real.exp_pos L]
  refine ⟨by rwa [bandTime_restore hq'], ?_, hn, ?_, fun _ hz => high_euler_relative hg s hn' hb hz⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hxH).1], by linarith [(abs_le.mp hxH).2]⟩
  · intro z hz
    rw [bandTime_restore hq']
    exact high_euler_model hg s hm he hb hz


/- ## Finite sampling and the cost of the discarded indices -/

def Spaced (I : Finset ℕ) (n : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≤ j → D * ((j : ℝ) - i) ≤ n j - n i

theorem Spaced.restrict {I J : Finset ℕ} {n : ℕ → ℝ} {D : ℝ}
    (h : Spaced I n D) (hs : J ⊆ I) : Spaced J n D :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem Spaced.card {I : Finset ℕ} {n : ℕ → ℝ} {D W : ℝ}
    (h : Spaced I n D) (hd : 0 ≤ D) (hw : 0 ≤ W)
    (hb : ∀ i ∈ I, ∀ j ∈ I, n j - n i ≤ W) :
    (I.card : ℝ) * D ≤ W + D := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simpa only [Finset.card_empty, Nat.cast_zero, zero_mul] using add_nonneg hw hd
  let l := I.min' hi
  let r := I.max' hi
  have hl : l ∈ I := I.min'_mem hi
  have hr : r ∈ I := I.max'_mem hi
  have h₁ : I ⊆ Finset.Icc l r := fun i h =>
    Finset.mem_Icc.mpr ⟨I.min'_le _ h, I.le_max' _ h⟩
  have h₂ := Finset.card_le_card h₁
  rw [Nat.card_Icc] at h₂
  have h₃ : l ≤ r := I.min'_le _ hr
  have h₄ : (I.card : ℝ) + l ≤ (r : ℝ) + 1 := by
    exact_mod_cast (by omega : I.card + l ≤ r + 1)
  have h₅ := (h l hl r hr h₃).trans (hb l hl r hr)
  linarith only [h₅, mul_le_mul_of_nonneg_right h₄ hd]

theorem Spaced.cluster {I : Finset ℕ} {n : ℕ → ℝ} {D W : ℝ}
    (h : Spaced I n D) (hd : 0 ≤ D) (hw : 0 ≤ W) (a : ℝ) :
    ((I.filter fun i => |a - n i| ≤ W).card : ℝ) * D ≤ 2 * W + D := by
  apply (h.restrict (Finset.filter_subset _ _)).card hd (by positivity)
  intro i hi j hj
  exact sub_le_iff_le_add.mpr (by
    linarith [(abs_le.mp (Finset.mem_filter.mp hi).2).2,
      (abs_le.mp (Finset.mem_filter.mp hj).2).1])

theorem Spaced.total {I S : Finset ℕ} {n : ℕ → ℝ} {D W : ℝ}
    (h : Spaced I n D) (hd : 0 ≤ D) (hw : 0 ≤ W) :
    (∑ i ∈ I, ((window S (n i) W).card : ℝ)) * D ≤ (S.card : ℝ) * (2 * W + D) := by
  have hh : (∑ i ∈ I, ((window S (n i) W).card : ℝ)) =
      ∑ j ∈ S, ((I.filter fun i => |(j : ℝ) - n i| ≤ W).card : ℝ) := by
    simp only [window, ← Finset.sum_boole]
    rw [Finset.sum_comm]
  rw [hh, Finset.sum_mul]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S
    (fun j => ((I.filter fun i => |(j : ℝ) - n i| ≤ W).card : ℝ) * D) (2 * W + D)
      (fun j _ => h.cluster hd hw j)

theorem truncated_window {c : ℕ → ℂ} {r B y n W : ℝ} (h : n + W < y) :
    window (active c r B) n W = window (significant c r B y) n W := by
  ext j
  simp only [window, Finset.mem_filter, mem_active, mem_significant]
  exact ⟨fun h' => ⟨⟨by linarith [(abs_le.mp h'.2).2], h'.1⟩, h'.2⟩, fun h' => ⟨h'.1.2, h'.2⟩⟩

theorem sum_shift_increments {M k : ℕ} {y : ℝ} {f : ℕ → ℝ}
    (h₀ : ∀ i < k, 0 ≤ f i) (hy : ∀ i < k, f (M + i) ≤ y) :
    ∑ i ∈ Finset.range M, (f (k + i) - f i) ≤ k * y := by
  have h := Finset.sum_range_add f M k
  rw [Nat.add_comm M k, Finset.sum_range_add] at h
  have h₁ := Finset.sum_nonneg (s := Finset.range k) fun i hi => h₀ i (Finset.mem_range.mp hi)
  have h₂ := Finset.sum_le_card_nsmul (Finset.range k) (fun i => f (M + i)) y
    (fun i hi => hy i (Finset.mem_range.mp hi))
  rw [Finset.card_range, nsmul_eq_mul] at h₂
  rw [Finset.sum_sub_distrib]
  linarith

theorem discard_large {I : Finset ℕ} {u : ℕ → ℝ} {B : ℝ} (hu : ∀ i ∈ I, 0 ≤ u i) :
    ((I.filter fun i => B < u i).card : ℝ) * B ≤ ∑ i ∈ I, u i := by
  let S := I.filter fun i => B < u i
  have h : ∑ _i ∈ S, B ≤ ∑ i ∈ S, u i :=
    Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i hi _ => hu i hi))


theorem averaging_loss {τ : ℝ} (ht : 100 ≤ τ) :
    (1 + 1 / τ) * (1 + 2 / τ) ≤ (1 - 5 / τ) * (1 - 1 / τ) * (1 + 20 / τ) := by
  have hp : 0 < τ := by linarith
  field_simp
  nlinarith

theorem window_average {I : Finset ℕ} {n : ℕ → ℝ} {d y η W τ r B : ℝ} {c : ℕ → ℂ}
    (ht : 100 ≤ τ) (hd : 0 < d) (hy : 0 < y) (hη : 0 ≤ η) (hw : 0 ≤ W)
    (hdw : d * τ ≤ W) (hi : (1 - 5 / τ) * y ≤ (I.card : ℝ) * d)
    (hs : Spaced I n ((1 - 1 / τ) * d)) (hn : ∀ i ∈ I, n i + W < y)
    (hc : ((significant c r B y).card : ℝ) ≤ η * y) :
    ∃ i ∈ I, ((window (active c r B) (n i) W).card : ℝ) * (1 + 2 / τ) ≤
      2 * W * (η * (1 + 20 / τ)) := by
  have hp : 0 < τ := by linarith
  have ha : 0 < 1 - 1 / τ := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hb : 0 < 1 - 5 / τ := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hne : I.Nonempty := by
    by_contra! h
    rw [h, Finset.card_empty, Nat.cast_zero, zero_mul] at hi
    exact (mul_pos hb hy).not_ge hi
  let D := (1 - 1 / τ) * d
  have hD : 0 < D := mul_pos ha hd
  have hwd : 2 * W + D ≤ 2 * W * (1 + 1 / τ) := by
    unfold D
    field_simp
    nlinarith
  have hm := hs.total (S := significant c r B y) hD.le hw
  have he : (∑ i ∈ I, ((window (active c r B) (n i) W).card : ℝ)) * D ≤
      η * y * (2 * W * (1 + 1 / τ)) := by
    have h : ∀ i ∈ I, window (active c r B) (n i) W = window (significant c r B y) (n i) W :=
      fun i hi => truncated_window (hn i hi)
    exact le_trans (le_of_eq (congrArg (· * D) (Finset.sum_congr rfl
      (fun i hi => congrArg (fun s : Finset ℕ => (s.card : ℝ)) (h i hi)))))
      (hm.trans (mul_le_mul hc hwd (by positivity) (by positivity)))
  apply Finset.exists_le_of_sum_le hne
  rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ hD
  rw [mul_right_comm _ (1 + 2 / τ)]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 + 2 / τ)).trans ?_
  calc
    _ = (2 * W * η * y) * ((1 + 1 / τ) * (1 + 2 / τ)) := by ring
    _ ≤ (2 * W * η * y) * ((1 - 5 / τ) * (1 - 1 / τ) * (1 + 20 / τ)) :=
      mul_le_mul_of_nonneg_left (averaging_loss ht) (by positivity)
    _ = ((1 - 5 / τ) * y) * (2 * W * (η * (1 + 20 / τ)) * (1 - 1 / τ)) := by ring
    _ ≤ ((I.card : ℝ) * d) * (2 * W * (η * (1 + 20 / τ)) * (1 - 1 / τ)) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by unfold D; ring

theorem log_spacing_upper {N y δ a b : ℝ} (hn : 0 < N)
    (hb : N * Real.exp b ≤ y) (hd : 0 ≤ δ) (h : b - a ≤ δ) :
    N * Real.exp b - N * Real.exp a ≤ y * δ := by
  have h₁ := mul_le_mul_of_nonneg_left (exp_linear_lower b a) hn.le
  have h₂ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ N * Real.exp b)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hb hd]

theorem Spaced.log_clusters {I : Finset ℕ} {n v : ℕ → ℝ} {y N d τ δ : ℝ}
    (h : Spaced I n ((1 - 1 / τ) * d)) (ht : 100 ≤ τ) (hd : 0 < d) (hy : 0 < y)
    (hN : 0 < N) (hv : ∀ i ∈ I, n i = N * Real.exp (v i)) (hb : ∀ i ∈ I, n i ≤ y)
    (hδ : 0 < δ) (hsmall : d ≤ y * δ) (i : ℕ) :
    ((I.filter fun j => |v j - v i| < δ).card : ℝ) ≤ 6 * (y * δ) / d := by
  have hp : 0 < τ := by linarith
  have ha : 1 / 2 ≤ 1 - 1 / τ := by field_simp; linarith
  have hc : 0 < 1 - 1 / τ := by linarith
  let J := I.filter fun j => |v j - v i| < δ
  have h₁ : (J.card : ℝ) * ((1 - 1 / τ) * d) ≤ y * (2 * δ) + (1 - 1 / τ) * d := by
    apply (h.restrict (Finset.filter_subset _ _)).card (by positivity) (by positivity)
    intro u hu w hw
    obtain ⟨hu', hu''⟩ := Finset.mem_filter.mp hu
    obtain ⟨hw', hw''⟩ := Finset.mem_filter.mp hw
    rw [hv u hu', hv w hw']
    apply log_spacing_upper hN ((hv _ hw').symm.trans_le (hb _ hw')) (by positivity)
    linarith [(abs_lt.mp hu'').1, (abs_lt.mp hw'').2]
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hd.le)
    (Nat.cast_nonneg (α := ℝ) J.card)
  have h₃ := mul_le_mul_of_nonneg_right (show 1 - 1 / τ ≤ 1 by
    linarith [show 0 ≤ 1 / τ by positivity]) hd.le
  change (J.card : ℝ) ≤ _
  rw [le_div_iff₀ hd]
  linarith only [h₁, h₂, h₃, hsmall]


def variationBad (M k r : ℕ) (n : ℕ → ℝ) (J : ℝ) :=
  (Finset.range M).filter fun i => J < n (k + i + r) - n (k + i - r)

theorem variation_card {M k r : ℕ} {n : ℕ → ℝ} {y J : ℝ} (hr : r ≤ k)
    (hb : ∀ i ≤ M + 2 * k, 0 ≤ n i ∧ n i ≤ y)
    (hm : ∀ i j : ℕ, i ≤ j → j ≤ M + 2 * k → n i ≤ n j) :
    ((variationBad M k r n J).card : ℝ) * J ≤ 2 * r * y := by
  let f := fun i => n (k - r + i)
  have hs : ∑ i ∈ Finset.range M, (f (2 * r + i) - f i) ≤ ((2 * r : ℕ) : ℝ) * y :=
    sum_shift_increments (fun i hi => (hb _ (by omega : k - r + i ≤ M + 2 * k)).1)
      (fun i hi => (hb _ (by omega : k - r + (M + i) ≤ M + 2 * k)).2)
  have he (i : ℕ) : n (k + i + r) - n (k + i - r) = f (2 * r + i) - f i := by
    unfold f
    rw [show k - r + (2 * r + i) = k + i + r by omega, show k - r + i = k + i - r by omega]
  have h₁ := discard_large (I := Finset.range M) (B := J)
    (u := fun i => n (k + i + r) - n (k + i - r))
    (fun i hi => sub_nonneg.mpr (hm _ _ (by omega) (by have := Finset.mem_range.mp hi; omega)))
  refine h₁.trans ?_
  rw [Finset.sum_congr rfl (fun i _ => he i)]
  push_cast at hs
  exact hs

theorem variation_weight {M k r : ℕ} {n : ℕ → ℝ} {y J d τ : ℝ}
    (hr : r ≤ k) (hb : ∀ i ≤ M + 2 * k, 0 ≤ n i ∧ n i ≤ y)
    (hm : ∀ i j : ℕ, i ≤ j → j ≤ M + 2 * k → n i ≤ n j)
    (hy : 0 ≤ y) (ht : 0 < τ) (hj : 0 < J) (hd : 0 ≤ d) (he : 2 * r * (d * τ) ≤ J) :
    ((variationBad M k r n J).card : ℝ) * d ≤ y / τ := by
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ hj
  have h₁ := mul_le_mul_of_nonneg_right (variation_card (J := J) hr hb hm)
    (mul_nonneg hd ht.le)
  linarith only [h₁, mul_le_mul_of_nonneg_left he hy]

theorem discard_card_weight {I S : Finset ℕ} {d : ℝ} (hd : 0 ≤ d) :
    (I.card : ℝ) * d - (S.card : ℝ) * d ≤ ((I \ S).card : ℝ) * d := by
  have h : I.card ≤ (I \ S).card + S.card := by
    rw [Finset.card_sdiff_add_card]
    exact Finset.card_le_card Finset.subset_union_left
  have h' : (I.card : ℝ) ≤ ((I \ S).card : ℝ) + S.card := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right h' hd]

def mesh (L : ℝ) := amp L ^ 76
def buffer (L : ℝ) := ⌈amp L ^ 20⌉₊
def gridSize (L y τ : ℝ) := ⌊(1 - 1 / τ) * y / mesh L⌋₊
def gridX (N d : ℝ) (i : ℕ) := Real.log ((N + (i : ℝ) * d) / N)

theorem mesh_pos (L : ℝ) : 0 < mesh L := pow_pos (amp_pos _) _

theorem buffer_bounds {L : ℝ} (s : ProjectionScale L) :
    1 ≤ buffer L ∧ amp L ^ 20 ≤ (buffer L : ℝ) ∧ (buffer L : ℝ) ≤ 2 * amp L ^ 20 := by
  have hp := amp_pos L
  have h := one_le_pow₀ s.one (n := 20)
  have he : amp L ^ 20 ≤ (buffer L : ℝ) := Nat.le_ceil _
  exact ⟨by exact_mod_cast h.trans he, he, (Nat.ceil_lt_add_one (by positivity :
    0 ≤ amp L ^ 20)).le.trans (by linarith)⟩

theorem gridSize_bounds {L y τ : ℝ} (hy : 0 < y) (ht : 100 ≤ τ) (hm : mesh L * τ ≤ y) :
    (1 - 2 / τ) * y ≤ (gridSize L y τ : ℝ) * mesh L ∧
      (gridSize L y τ : ℝ) * mesh L ≤ (1 - 1 / τ) * y := by
  have hd := mesh_pos L
  have hp : 0 < τ := by linarith
  have hh : 0 < 1 - 1 / τ := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have h₁ : (gridSize L y τ : ℝ) ≤ (1 - 1 / τ) * y / mesh L := Nat.floor_le (by positivity)
  have h₂ : (1 - 1 / τ) * y / mesh L < (gridSize L y τ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, (le_div_iff₀ hd).mp h₁⟩
  have h₃ := (div_lt_iff₀ hd).mp h₂
  have h₄ := (le_div_iff₀ hp).mpr hm
  rw [show (1 - 2 / τ) * y = (1 - 1 / τ) * y - y / τ by ring]
  linarith

theorem gridX_eq {N d : ℝ} (hN : 0 < N) (hd : 0 < d) (i : ℕ) :
    N * Real.exp (gridX N d i) = N + (i : ℝ) * d := by
  unfold gridX
  rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hN.ne']

theorem gridX_mono {N d : ℝ} (hN : 0 < N) (hd : 0 < d) :
    Monotone (gridX N d) := by
  intro i j hij
  unfold gridX
  apply Real.log_le_log (by positivity)
  gcongr


theorem gridX_gap {N d y : ℝ} (hN : 0 < N) (hd : 0 < d) {i j : ℕ}
    (hij : i ≤ j) (hj : N + (j : ℝ) * d ≤ y) :
    ((j : ℝ) - i) * d ≤ y * (gridX N d j - gridX N d i) := by
  have h := log_spacing_upper hN ((gridX_eq hN hd j).trans_le hj)
    (sub_nonneg.mpr (gridX_mono hN hd hij))
    (show gridX N d j - gridX N d i ≤ gridX N d j - gridX N d i from le_rfl)
  rw [gridX_eq hN hd, gridX_eq hN hd] at h
  linarith

structure SamplingScale (L : ℝ) : Prop where
  angle : AngleScale L
  projection : ProjectionScale L
  power : 1000000 * L ^ 50 ≤ amp L
  dimension : 100 ^ 6 * Real.log L ^ 24 ≤ L

theorem sampling_scale_eventually : ∀ᶠ L : ℝ in atTop, SamplingScale L := by
  filter_upwards [angle_scale_eventually, projection_scale_eventually,
    poly_exp_div_eventually 50 1000000 (by norm_num : (0 : ℝ) < 100),
    Real.tendsto_log_atTop.eventually (poly_exp_eventually 24 (100 ^ 6))] with L ha hp h h'
  rw [Real.exp_log (show 0 < L by linarith [ha.level])] at h'
  exact ⟨ha, hp, h, h'⟩

theorem SamplingScale.poly {L : ℝ} (s : SamplingScale L) {i : ℕ} (hi : i ≤ 50) :
    1000000 * L ^ i ≤ amp L :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [s.angle.level] : 1 ≤ L) hi)
    (by norm_num)).trans s.power

theorem SamplingScale.small {L τ : ℝ} (s : SamplingScale L) (ht : τ ≤ L ^ 2) :
    100 * τ ≤ amp L := by
  linarith [s.poly (by decide : 2 ≤ 50), sq_nonneg L]

theorem SamplingScale.gap {L τ : ℝ} (s : SamplingScale L) (ht : τ ≤ L ^ 2)
    {i j : ℕ} (hij : i < j) : 100 * τ * amp L ^ i ≤ amp L ^ j := by
  refine (mul_le_mul_of_nonneg_right (s.small ht) (pow_nonneg (amp_pos L).le _)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ s.projection.one hij

theorem SamplingScale.variation_cost {L τ : ℝ} (s : SamplingScale L) (ht : 100 ≤ τ)
    (ht' : τ ≤ L ^ 2) :
    2 * (1 : ℝ) * (mesh L * τ) ≤ amp L ^ 80 / 2 ∧
      2 * (buffer L : ℝ) * (mesh L * τ) ≤ amp L ^ 97 := by
  have hp := amp_pos L
  have ht₀ : 0 < τ := by linarith
  unfold mesh
  constructor
  · linarith [s.gap ht' (by decide : 76 < 80), show 0 ≤ τ * amp L ^ 76 by positivity]
  · have h := mul_le_mul_of_nonneg_right (buffer_bounds s.projection).2.2
      (by positivity : 0 ≤ amp L ^ 76 * τ)
    linarith [s.gap ht' (by decide : 96 < 97), show 0 ≤ τ * amp L ^ 96 by positivity]

theorem SamplingScale.steps {L q y : ℝ} (s : SamplingScale L)
    (hb : q * y ≤ amp L ^ 101) :
    q * windowShift L * y ≤ (1 : ℝ) * mesh L ∧
      q * derivativeShift L * y ≤ (buffer L : ℝ) * mesh L := by
  have hp := amp_pos L
  unfold windowShift derivativeShift mesh
  constructor
  · rw [one_mul, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← pow_add]
    exact hb.trans (pow_le_pow_right₀ s.projection.one (by decide))
  · rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, ← pow_add]
    refine hb.trans ?_
    exact (by rw [← pow_add] : amp L ^ 101 = amp L ^ 20 * amp L ^ (76 + 5)).trans_le
      (mul_le_mul_of_nonneg_right (buffer_bounds s.projection).2.1 (by positivity))

theorem SamplingScale.angular_cost {L τ y : ℝ} (s : SamplingScale L)
    (ht : 100 ≤ τ) (ht' : τ ≤ L ^ 2) (hy : Real.exp L ≤ y) :
    mesh L ≤ y * sampleGap L ∧
      L ^ 9 * (6 * (y * sampleGap L) / mesh L) * mesh L ≤ y / τ := by
  have hp := amp_pos L
  have hl := s.angle.level
  have hL : 1 ≤ L := by linarith
  have ht₀ : 0 < τ := by linarith
  have hy' := (Real.exp_pos _).trans_le hy
  have hd := mesh_pos L
  unfold sampleGap
  constructor
  · rw [mul_one_div, le_div_iff₀ (by positivity)]
    rw [← amp_whole] at hy
    have hm : L ^ 32 ≤ amp L := by
      linarith [s.poly (by decide : 32 ≤ 50), (by positivity : 0 ≤ L ^ 32)]
    refine (mul_le_mul_of_nonneg_left hm hd.le).trans (le_trans ?_ hy)
    unfold mesh
    rw [← pow_succ]
    exact pow_le_pow_right₀ s.projection.one (by decide)
  · have h₁ : 6 * τ ≤ L ^ 23 := by
      exact (by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg L)] : 6 * τ ≤ L ^ 3).trans
        (pow_le_pow_right₀ hL (by decide))
    field_simp
    exact h₁


structure GridScale (L q τ y : ℝ) (H : ℕ) : Prop where
  scale : SamplingScale L
  slope : 1 ≤ q
  accuracy : 100 ≤ τ
  size : τ ≤ L ^ 2
  height : 8 * τ ^ 2 ≤ H
  lower : 2 * τ ^ 2 * (q * Real.exp L) ≤ y
  upper : y ≤ 4 * τ ^ 2 * (q * Real.exp L)
  range : q * y ≤ amp L ^ 101

theorem GridScale.bounds {L q τ y : ℝ} {H : ℕ} (s : GridScale L q τ y H) :
    Real.exp L ≤ q * Real.exp L ∧ q * Real.exp L ≤ y ∧ y ≤ amp L ^ 101 ∧
    mesh L * τ ≤ amp L ^ 80 ∧ amp L ^ 80 ≤ Real.exp L ∧
    2 * (buffer L : ℝ) * mesh L ≤ Real.exp L := by
  have hq := s.slope
  have ht := s.accuracy
  have hp := amp_pos L
  have hN := le_mul_of_one_le_left (Real.exp_pos L).le hq
  have hy : q * Real.exp L ≤ y :=
    (le_mul_of_one_le_left (by positivity) (by nlinarith : 1 ≤ 2 * τ ^ 2)).trans s.lower
  have hy' := (Real.exp_pos L).le.trans (hN.trans hy)
  refine ⟨hN, hy, (le_mul_of_one_le_left hy' hq).trans s.range, ?_, ?_, ?_⟩
  · linarith [(s.scale.variation_cost ht s.size).1, pow_nonneg hp.le 80]
  · rw [← amp_whole]
    exact pow_le_pow_right₀ s.scale.projection.one (by decide)
  · rw [← amp_whole]
    unfold mesh
    have hb := mul_le_mul_of_nonneg_right (buffer_bounds s.scale.projection).2.2
      (pow_nonneg hp.le 76)
    linarith [s.scale.projection.gap (by decide : 96 < 100), pow_nonneg hp.le 96]

theorem grid_margin {m N y τ : ℝ} (ht : 100 ≤ τ) (hy : 0 < y)
    (hn : 2 * τ ^ 2 * N ≤ y) (hm : m ≤ (1 - 1 / τ) * y + 2 * N) :
    m ≤ y ∧ m + 1 / τ ^ 2 * m + N < y := by
  have hp : 0 < τ := by linarith
  have h₁ : m * τ ^ 2 ≤ (τ ^ 2 - τ) * y + 2 * τ ^ 2 * N := by
    have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg τ)
    rw [show ((1 - 1 / τ) * y + 2 * N) * τ ^ 2 =
      (τ ^ 2 - τ) * y + 2 * τ ^ 2 * N by field_simp] at hh
    exact hh
  have h₂ := mul_le_mul_of_nonneg_right ht hy.le
  have h₃ : m ≤ y := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < τ ^ 2)
    linarith only [hy, h₁, h₂, hn]
  refine ⟨h₃, ?_⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg τ)
  rw [add_mul, add_mul, mul_assoc (1 / τ ^ 2), show 1 / τ ^ 2 * (m * τ ^ 2) = m by field_simp]
  linarith only [h₁, h₂, h₃, hn, hy]

theorem GridScale.margin {L q τ y : ℝ} {H i : ℕ} (s : GridScale L q τ y H)
    (hi : i ≤ gridSize L y τ + 2 * buffer L) :
    q * Real.exp L + i * mesh L ≤ y ∧
      q * Real.exp L + i * mesh L + 1 / τ ^ 2 * (q * Real.exp L + i * mesh L) +
        q * Real.exp L < y := by
  obtain ⟨hN, hNy, _, hd, hw, hb⟩ := s.bounds
  have hy := (Real.exp_pos L).trans_le (hN.trans hNy)
  have hm := (gridSize_bounds hy s.accuracy (hd.trans (hw.trans (hN.trans hNy)))).2
  have hi' : (i : ℝ) ≤ (gridSize L y τ : ℝ) + 2 * buffer L := by exact_mod_cast hi
  apply grid_margin s.accuracy hy s.lower
  linarith only [hN, hb, hm, mul_le_mul_of_nonneg_right hi' (mesh_pos L).le]

theorem GridScale.coordinates {L q τ y : ℝ} {H i : ℕ} (s : GridScale L q τ y H)
    (hi : i ≤ gridSize L y τ + 2 * buffer L) :
    0 ≤ gridX (q * Real.exp L) (mesh L) i ∧
    |gridX (q * Real.exp L) (mesh L) i| ≤ H / 2 := by
  have hN := (Real.exp_pos L).trans_le s.bounds.1
  have h₁ : 0 ≤ gridX (q * Real.exp L) (mesh L) i := by
    apply Real.log_nonneg
    exact (one_le_div hN).mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mesh_pos L).le))
  refine ⟨h₁, ?_⟩
  rw [abs_of_nonneg h₁, gridX]
  have h₂ := (div_le_iff₀ hN).mpr ((s.margin hi).1.trans s.upper)
  exact (Real.log_le_sub_one_of_pos (by have := mesh_pos L; positivity)).trans (by linarith [s.height])

def gridFrequency (n : ℝ → ℝ) (L q : ℝ) (i : ℕ) :=
  n (gridX (q * Real.exp L) (mesh L) i)

theorem GridScale.frequency {g : ℂ → ℂ} {t L q τ y : ℝ} {H i : ℕ} {n : ℝ → ℝ}
    (s : GridScale L q τ y H) (a : FrequencyLaw g t q L H (1 / τ ^ 2) n)
    (hi : i ≤ gridSize L y τ + 2 * buffer L) :
    Real.exp L / 2 ≤ gridFrequency n L q i ∧ gridFrequency n L q i + amp L ^ 80 < y := by
  obtain ⟨hN, _, _, _, hw, _⟩ := s.bounds
  have hx := (s.coordinates hi).2
  have hx' : |gridX (q * Real.exp L) (mesh L) i| ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have h₁ := (abs_le.mp (a.size _ hx')).2
  have h₂ := (abs_le.mp (a.model hx')).1
  rw [gridX_eq ((Real.exp_pos _).trans_le hN) (mesh_pos L)] at h₁ h₂
  unfold gridFrequency
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (mesh_pos L).le, Real.exp_pos L],
    by linarith [(s.margin hi).2]⟩


theorem GridScale.spacing {g : ℂ → ℂ} {t L q τ y : ℝ} {H i j : ℕ} {n : ℝ → ℝ}
    (s : GridScale L q τ y H) (a : FrequencyLaw g t q L H (1 / τ ^ 2) n)
    (hij : i ≤ j) (hj : j ≤ gridSize L y τ + 2 * buffer L) :
    (1 - 1 / τ) * mesh L * ((j : ℝ) - i) ≤ gridFrequency n L q j - gridFrequency n L q i := by
  have hN := (Real.exp_pos L).trans_le s.bounds.1
  have hd := mesh_pos L
  have ht := s.accuracy
  have ht₀ : 0 < τ := by linarith
  have h₁ : 1 / τ ^ 2 ≤ 1 / τ := by
    exact div_le_div_of_nonneg_left zero_le_one ht₀ (by nlinarith)
  have hh : (H : ℝ) / 2 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have h := a.spacing _ _ ((s.coordinates (hij.trans hj)).2.trans hh)
    ((s.coordinates hj).2.trans hh) (gridX_mono hN hd hij)
  rw [gridX_eq hN hd, gridX_eq hN hd] at h
  refine le_trans ?_ h
  rw [show q * Real.exp L + (j : ℝ) * mesh L - (q * Real.exp L + (i : ℝ) * mesh L) =
    mesh L * ((j : ℝ) - i) by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hd.le (sub_nonneg.mpr (by exact_mod_cast hij)))

theorem GridScale.mono {g : ℂ → ℂ} {t L q τ y : ℝ} {H : ℕ} {n : ℝ → ℝ}
    (s : GridScale L q τ y H) (a : FrequencyLaw g t q L H (1 / τ ^ 2) n)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ gridSize L y τ + 2 * buffer L) :
    gridFrequency n L q i ≤ gridFrequency n L q j := by
  have ht := s.accuracy
  have h₁ : 0 < 1 - 1 / τ := sub_pos.mpr ((div_lt_one (by linarith : 0 < τ)).mpr (by linarith))
  exact sub_nonneg.mp ((mul_nonneg (mul_pos h₁ (mesh_pos L)).le
    (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans (s.spacing a hij hj))

theorem GridScale.variation {g : ℂ → ℂ} {t L q τ y J : ℝ} {H r : ℕ} {n : ℝ → ℝ}
    (s : GridScale L q τ y H) (a : FrequencyLaw g t q L H (1 / τ ^ 2) n)
    (hr : r ≤ buffer L) (hj : 0 < J) (he : 2 * r * (mesh L * τ) ≤ J) :
    ((variationBad (gridSize L y τ) (buffer L) r (gridFrequency n L q) J).card : ℝ) *
      mesh L ≤ y / τ := by
  have hy := (Real.exp_pos L).le.trans (s.bounds.1.trans s.bounds.2.1)
  refine variation_weight hr ?_ (s.mono a) hy (by linarith [s.accuracy]) hj (mesh_pos L).le he
  intro i hi
  obtain ⟨h₁, h₂⟩ := s.frequency a hi
  exact ⟨(by positivity : 0 ≤ Real.exp L / 2).trans h₁,
    by linarith [pow_nonneg (amp_pos L).le 80]⟩

theorem GridScale.upper_tangent {g : ℂ → ℂ} {t L q τ y ρ J : ℝ} {H r i : ℕ} {n : ℝ → ℝ}
    (s : GridScale L q τ y H) (a : FrequencyLaw g t q L H (1 / τ ^ 2) n)
    (hr : r ≤ buffer L) (hi : i ∈ Finset.range (gridSize L y τ)) (hρ : 0 ≤ ρ)
    (hρ' : ρ * q ≤ 1) (hroom : q * ρ * y ≤ r * mesh L)
    (h : i ∉ variationBad (gridSize L y τ) (buffer L) r (gridFrequency n L q) J) :
    UpperTangent g (bandTime t q (gridX (q * Real.exp L) (mesh L) (buffer L + i)))
      (gridFrequency n L q (buffer L + i)) ρ J := by
  have hi' := Finset.mem_range.mp hi
  let j := buffer L + i
  have hj : j + r ≤ gridSize L y τ + 2 * buffer L := by unfold j; omega
  have hr' : r ≤ j := by unfold j; omega
  have hj' : j ≤ gridSize L y τ + 2 * buffer L := by omega
  have hN := (Real.exp_pos L).trans_le s.bounds.1
  have hy := hN.trans_le s.bounds.2.1
  have hd := mesh_pos L
  have hh : (H : ℝ) / 2 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have he : gridFrequency n L q (j + r) - gridFrequency n L q (j - r) ≤ J :=
    le_of_not_gt fun h' => h (Finset.mem_filter.mpr ⟨hi, h'⟩)
  refine a.upper ((s.coordinates (i := j - r) (by omega)).2.trans hh)
    ((s.coordinates hj).2.trans hh) hρ (by rwa [mul_comm]) ?_ ?_ he
  · have hu := gridX_gap hN hd (Nat.sub_le j r) (s.margin hj').1
    rw [Nat.cast_sub hr'] at hu
    apply le_of_mul_le_mul_left _ hy
    change y * _ ≤ y * (gridX _ _ j - q * ρ)
    linarith only [hu, hroom]
  · have hv := gridX_gap hN hd (Nat.le_add_right j r) (s.margin hj).1
    rw [Nat.cast_add] at hv
    apply le_of_mul_le_mul_left _ hy
    change y * (gridX _ _ j + q * ρ) ≤ y * _
    linarith only [hv, hroom]


theorem GridScale.shifts {L q τ y : ℝ} {H : ℕ} (s : GridScale L q τ y H) :
    windowShift L * q ≤ 1 ∧ derivativeShift L * q ≤ 1 := by
  have hp := amp_pos L
  have hq := s.slope
  have hy := s.bounds.1.trans s.bounds.2.1
  rw [← amp_whole] at hy
  have hc : q ≤ amp L := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 100)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_left hy (by linarith)).trans s.range
  unfold windowShift derivativeShift
  constructor
  · rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hc.trans (le_self_pow₀ s.scale.projection.one (by decide))
  · rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hc.trans (le_self_pow₀ s.scale.projection.one (by decide))

structure CandidateSet (g : ℂ → ℂ) (t L q τ y : ℝ) (H : ℕ)
    (I : Finset ℕ) (x n : ℕ → ℝ) : Prop where
  mass : (1 - 4 / τ) * y ≤ (I.card : ℝ) * mesh L
  spacing : Spaced I n ((1 - 1 / τ) * mesh L)
  coords : ∀ i ∈ I, 0 ≤ x i ∧ |x i| ≤ H / 2
  range : ∀ i ∈ I, Real.exp L / 2 ≤ n i ∧ n i + amp L ^ 80 < y
  large : ∀ i ∈ I, Real.exp L / 2 ≤ realPeak g (bandTime t q (x i))
  tangent : ∀ i ∈ I, PeakWindow g (bandTime t q (x i)) L (n i)
  profile : ∀ i ∈ I, ProfileWindow g t q (q * Real.exp L) L H (bandTime t q (x i))
    (n i) (Real.log (n i / (q * Real.exp L)))

theorem GridScale.many {g : ℂ → ℂ} {t L q τ y : ℝ} {H : ℕ} {n : ℝ → ℝ}
    (s : GridScale L q τ y H) (hg : Differentiable ℂ g)
    (a : FrequencyLaw g t q L H (1 / τ ^ 2) n) :
    ∃ (I : Finset ℕ) (x m : ℕ → ℝ), CandidateSet g t L q τ y H I x m := by
  let k := buffer L
  let M := gridSize L y τ
  let f := gridFrequency n L q
  let S := variationBad M k 1 f (amp L ^ 80 / 2)
  let T := variationBad M k k f (amp L ^ 97)
  let I := (Finset.range M \ S) \ T
  let x := fun i => gridX (q * Real.exp L) (mesh L) (k + i)
  let m := fun i => f (k + i)
  have h₀ := s.scale.projection
  have hp := amp_pos L
  have ht := s.accuracy
  have hd := mesh_pos L
  have hk : 1 ≤ k := (buffer_bounds h₀).1
  have hH : 2 ≤ (H : ℝ) := by nlinarith [s.height]
  have hmem (i : ℕ) (hi : i ∈ I) : i ∈ Finset.range M ∧ i ∉ S ∧ i ∉ T := by
    simp only [I, Finset.mem_sdiff] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  have hbound (i : ℕ) (hi : i ∈ I) : k + i ≤ M + 2 * k := by
    have h := Finset.mem_range.mp (hmem i hi).1
    omega
  have hc (i : ℕ) (hi : i ∈ I) : 0 ≤ x i ∧ |x i| ≤ H / 2 := s.coordinates (hbound i hi)
  have hx (i : ℕ) (hi : i ∈ I) : |x i| ≤ H := by linarith [(hc i hi).2]
  obtain ⟨hc₁, hc₂⟩ := s.scale.variation_cost ht s.size
  obtain ⟨hs₁, hs₂⟩ := s.scale.steps s.range
  refine ⟨I, x, m, ?_, ?_, hc, fun i hi => s.frequency a (hbound i hi), ?_, ?_, ?_⟩
  · have hS : (S.card : ℝ) * mesh L ≤ y / τ :=
      s.variation a hk (by positivity) (by simpa only [Nat.cast_one] using hc₁)
    have hT : (T.card : ℝ) * mesh L ≤ y / τ :=
      s.variation a le_rfl (by positivity) hc₂
    obtain ⟨hN, hNy, _, h₁, h₂, _⟩ := s.bounds
    have h₃ := (gridSize_bounds ((Real.exp_pos L).trans_le (hN.trans hNy))
      ht (h₁.trans (h₂.trans (hN.trans hNy)))).1
    have h₄ := discard_card_weight (I := Finset.range M) (S := S) hd.le
    rw [Finset.card_range] at h₄
    have h₅ := discard_card_weight (I := Finset.range M \ S) (S := T) hd.le
    change (1 - 4 / τ) * y ≤ (((Finset.range M \ S) \ T).card : ℝ) * mesh L
    change (1 - 2 / τ) * y ≤ (M : ℝ) * mesh L at h₃
    rw [show (1 - 4 / τ) * y = (1 - 2 / τ) * y - y / τ - y / τ by ring]
    linarith only [hS, hT, h₃, h₄, h₅]
  · intro i hi j hj hij
    have h := s.spacing a (Nat.add_le_add_left hij k) (hbound j hj)
    rw [Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub] at h
    exact h
  · intro i hi
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ Real.exp L / 2)
      (Real.one_le_exp_iff.mpr (hc i hi).1)).trans (a.peak _ (hx i hi))
  · intro i hi
    exact upper_peakWindow (s.upper_tangent a hk (hmem i hi).1 (by unfold windowShift; positivity)
      s.shifts.1 (by simpa only [Nat.cast_one] using hs₁) (hmem i hi).2.1)
  · intro i hi
    exact a.profile hg h₀ s.slope hH (hx i hi) (hc i hi).1 (hc i hi).2
      (s.upper_tangent a le_rfl (hmem i hi).1 (by unfold derivativeShift; positivity)
        s.shifts.2 hs₂ (hmem i hi).2.2)


theorem CandidateSet.angular {g : ℂ → ℂ} {t L q τ y R D : ℝ} {H : ℕ}
    {I : Finset ℕ} {x n : ℕ → ℝ} (a : CandidateSet g t L q τ y H I x n)
    (s : GridScale L q τ y H) (b : RegularBand g t q L R) {R' : ℝ}
    (c : CellScale q L R' D H) (hR : 1000 * (R' + 8 * H + 4) + 1 ≤ R) :
    ∃ J ⊆ I, (1 - 5 / τ) * y ≤ (J.card : ℝ) * mesh L ∧
      ∀ i ∈ J, PeakNet g (bandTime t q (x i)) L ∧
        ∃ h : ℕ, 0 < h ∧ (h : ℝ) ≤ amp L ∧ ArcCover g (bandTime t q (x i)) L τ h := by
  classical
  have h₀ := s.scale
  have ht := s.accuracy
  have hp : 0 < τ := by linarith
  have hl := h₀.angle.level
  have hr : 0 ≤ R' := le_trans (Nat.cast_nonneg H) c.radius
  have hN := (Real.exp_pos L).trans_le s.bounds.1
  have hy := hN.trans_le s.bounds.2.1
  have hd := mesh_pos L
  have hδ : 0 < sampleGap L := by unfold sampleGap; positivity
  let v := fun i => Real.log (n i / (q * Real.exp L))
  obtain ⟨C, Z, f, hloc⟩ := cell_family (N := q * Real.exp L) (t := t) b.entire h₀.angle c
    (b.profile_bound (by positivity) hR)
  have hf (i : ℕ) (hi : i ∈ I) : n i = q * Real.exp L * Real.exp (v i) :=
    (a.profile i hi).frequency
  have hv (i : ℕ) (hi : i ∈ I) : |v i| + 64 * H ≤ D := by
    have h : |v i| ≤ H := (a.profile i hi).location
    linarith [c.inner]
  have hn (i : ℕ) (hi : i ∈ I) : n i ≤ y := by
    linarith [(a.range i hi).2, pow_nonneg (amp_pos L).le 80]
  obtain ⟨hc, hc'⟩ := h₀.angular_cost ht s.size (s.bounds.1.trans s.bounds.2.1)
  obtain ⟨S, _, hs, hstable⟩ := f.stable (I := I) (v := v) h₀.angle
    (by positivity : 0 ≤ 6 * (y * sampleGap L) / mesh L)
    (fun i _ => a.spacing.log_clusters ht hd hy hN hf hn hδ hc i)
    (fun i hi => by linarith [hv i hi, Nat.cast_nonneg (α := ℝ) H])
  refine ⟨I \ S, Finset.sdiff_subset, ?_, ?_⟩
  · have h₁ := (mul_le_mul_of_nonneg_right hs hd.le).trans hc'
    have h₂ := discard_card_weight (I := I) (S := S) hd.le
    rw [show (1 - 5 / τ) * y = (1 - 4 / τ) * y - y / τ by ring]
    linarith only [a.mass, h₁, h₂]
  · intro i hi
    have hi' := (Finset.mem_sdiff.mp hi).1
    exact f.angles h₀.angle b.entire hp s.size (hv i hi') (hloc _ _ _ (a.profile i hi'))
      (hstable i hi)

structure ChosenWindow (c : ℕ → ℂ) (g : ℂ → ℂ) (r B t q L H τ y η x n : ℝ) (h : ℕ) : Prop where
  nonneg : 0 ≤ x
  small : |x| ≤ H / 2
  lower : Real.exp L / 2 ≤ n
  upper : n + amp L ^ 80 < y
  large : Real.exp L / 2 ≤ realPeak g (bandTime t q x)
  tangent : PeakWindow g (bandTime t q x) L n
  count : ((window (active c r B) n (amp L ^ 80)).card : ℝ) * (1 + 2 / τ) ≤
    2 * amp L ^ 80 * (η * (1 + 20 / τ))
  period : 0 < h
  size : (h : ℝ) ≤ amp L
  net : PeakNet g (bandTime t q x) L
  cover : ArcCover g (bandTime t q x) L τ h

theorem GridScale.choose {g : ℂ → ℂ} {t L q τ y R R' D η r B : ℝ} {H : ℕ}
    {n : ℝ → ℝ} {c : ℕ → ℂ}
    (s : GridScale L q τ y H) (b : RegularBand g t q L R)
    (a : FrequencyLaw g t q L H (1 / τ ^ 2) n)
    (cs : CellScale q L R' D H) (hR : 1000 * (R' + 8 * H + 4) + 1 ≤ R)
    (hη : 0 ≤ η) (hc : ((significant c r B y).card : ℝ) ≤ η * y) :
    ∃ x m : ℝ, ∃ h : ℕ, ChosenWindow c g r B t q L H τ y η x m h := by
  obtain ⟨I, x, m, ha⟩ := s.many b.entire a
  obtain ⟨J, hj, hm, hgood⟩ := ha.angular s b cs hR
  have hy := (Real.exp_pos L).trans_le (s.bounds.1.trans s.bounds.2.1)
  obtain ⟨i, hi, he⟩ := window_average s.accuracy (mesh_pos L) hy hη
    (pow_nonneg (amp_pos L).le 80) s.bounds.2.2.2.1 hm (ha.spacing.restrict hj)
    (fun i hi => (ha.range i (hj hi)).2) hc
  obtain ⟨hnet, h, hh, hh', hcover⟩ := hgood i hi
  exact ⟨x i, m i, h, (ha.coords i (hj hi)).1, (ha.coords i (hj hi)).2,
    (ha.range i (hj hi)).1, (ha.range i (hj hi)).2, ha.large i (hj hi), ha.tangent i (hj hi),
    he, hh, hh', hnet, hcover⟩


/- ## From a regular band to the circle used in the descent -/

def sampleEnd (p L : ℝ) := 4 * (p ^ 2) ^ 2 * (p ^ 100 * Real.exp L)

structure BandParameters (p L : ℝ) : Prop where
  scale : SamplingScale L
  large : 100 ≤ p
  ceiling : p ^ 96 ≤ L

theorem BandParameters.powers {p L : ℝ} (s : BandParameters p L) :
    1 ≤ p ^ 100 ∧ p ^ 100 ≤ L ^ 2 ∧ 100 ≤ p ^ 2 ∧ p ^ 2 ≤ L ^ 2 ∧
      8 * (p ^ 2) ^ 2 ≤ (cellHeight p : ℝ) ∧ (cellHeight p : ℝ) ≤ L := by
  have hp := s.large
  have h₁ : 1 ≤ p := by linarith
  have hl := s.ceiling
  have h₂ : p ≤ L := (le_self_pow₀ h₁ (by decide : 96 ≠ 0)).trans hl
  obtain ⟨h₃, h₄⟩ := cellHeight_bounds hp
  refine ⟨one_le_pow₀ h₁, ?_, by nlinarith, by gcongr, ?_, ?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h₁ (by decide)
  · rw [← pow_mul]
    calc
      _ ≤ p * p ^ (2 * 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ p ^ 20 := by rw [← pow_succ']; exact pow_le_pow_right₀ h₁ (by decide)
      _ ≤ _ := h₃
  · calc
      _ ≤ 2 * p ^ 20 := h₄
      _ ≤ p * p ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ p ^ 96 := by rw [← pow_succ']; exact pow_le_pow_right₀ h₁ (by decide)
      _ ≤ _ := hl

theorem BandParameters.end_bounds {p L : ℝ} (s : BandParameters p L) :
    Real.exp L ≤ sampleEnd p L ∧ sampleEnd p L ≤ Real.exp L * L ^ 20 ∧
      p ^ 100 * sampleEnd p L ≤ amp L ^ 101 := by
  have hp := s.large
  have hL := s.scale.angle.level
  have h₁ : 1 ≤ L := by linarith
  obtain ⟨hq, hq', ht, ht', _⟩ := s.powers
  have h₂ : 4 * (p ^ 2) ^ 2 * p ^ 100 ≤ L ^ 7 := by
    calc
      _ ≤ L * (L ^ 2) ^ 2 * L ^ 2 := by gcongr; linarith
      _ = _ := by ring
  unfold sampleEnd
  refine ⟨(le_mul_of_one_le_left (Real.exp_pos _).le hq).trans
    (le_mul_of_one_le_left (by positivity) (by nlinarith)), ?_, ?_⟩
  · rw [← mul_assoc, mul_comm (Real.exp L)]
    exact mul_le_mul_of_nonneg_right (h₂.trans (pow_le_pow_right₀ h₁ (by decide))) (by positivity)
  · calc
      _ = (p ^ 100 * (4 * (p ^ 2) ^ 2 * p ^ 100)) * Real.exp L := by ring
      _ ≤ (L ^ 2 * L ^ 7) * Real.exp L := by gcongr
      _ ≤ amp L * Real.exp L := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_right (by
          linarith [s.scale.poly (by decide : 2 + 7 ≤ 50), (by positivity : 0 ≤ L ^ (2 + 7))])
            (Real.exp_pos L).le
      _ = _ := by rw [← amp_whole, ← pow_succ']

theorem BandParameters.grid {p L y : ℝ} (s : BandParameters p L)
    (hy : y ∈ Icc (sampleEnd p L / 2) (sampleEnd p L)) :
    GridScale L (p ^ 100) (p ^ 2) y (cellHeight p) := by
  have hp := s.large
  obtain ⟨hq, _, ht, ht', hh, _⟩ := s.powers
  refine ⟨s.scale, hq, ht, ht', hh, ?_, hy.2,
    (mul_le_mul_of_nonneg_left hy.2 (by positivity)).trans s.end_bounds.2.2⟩
  exact (by unfold sampleEnd; ring :
    2 * (p ^ 2) ^ 2 * (p ^ 100 * Real.exp L) = sampleEnd p L / 2).trans_le hy.1

theorem BandParameters.width {p L : ℝ} (s : BandParameters p L) :
    3 * (cellHeight p : ℝ) + 10 ≤ p ^ 35 / 2 ∧
      6 * (3 * (cellHeight p : ℝ) + 34) ≤ 1 / (p ^ 2) ^ 2 * p ^ 35 := by
  have hp := s.large
  have h₁ : 1 ≤ p := by linarith
  have h₂ := one_le_pow₀ h₁ (n := 20)
  have h₃ := (cellHeight_bounds hp).2
  have h₄ := power_surplus hp
  refine ⟨by linarith, ?_⟩
  have h₅ : 100000000 * p ^ 20 ≤ p ^ 31 := by
    calc
      _ ≤ 100 ^ 11 * p ^ 20 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ p ^ 11 * p ^ 20 := by gcongr
      _ = _ := by rw [← pow_add]
  rw [show 1 / (p ^ 2) ^ 2 * p ^ 35 = p ^ 31 by field_simp]
  linarith

theorem BandParameters.choose {g : ℂ → ℂ} {c : ℕ → ℂ} {p t L r B η Y₀ : ℝ}
    (s : BandParameters p L) (b : RegularBand g t (p ^ 100) L (p ^ 35))
    (hc : Counting c r B η Y₀) (hη : 0 ≤ η) (hy : Y₀ ≤ Real.exp L)
    (hb : Real.exp L * L ^ 20 ≤ B) :
    ∃ y x n : ℝ, ∃ h : ℕ, y ≤ B ∧ y ≤ amp L ^ 101 ∧
      ChosenWindow c g r B t (p ^ 100) L (cellHeight p) (p ^ 2) y η x n h := by
  have hp := s.large
  obtain ⟨he, hu, _⟩ := s.end_bounds
  obtain ⟨y, hy', hcount⟩ := hc (sampleEnd p L) (hy.trans he) (hu.trans hb)
  have gr := s.grid hy'
  have ht := gr.accuracy
  have hε : 1 / (p ^ 2) ^ 2 ≤ 1 / 100 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
  obtain ⟨m, hm⟩ := b.frequencies (Nat.cast_nonneg (cellHeight p)) s.width.1
    (by positivity) hε s.width.2
  have cs := cell_scale hp s.ceiling s.scale.dimension
  obtain ⟨x, n, h, c'⟩ := gr.choose b hm cs (by linarith [(cells_fit hp).1]) hη hcount
  exact ⟨y, x, n, h, hy'.2.trans (hu.trans hb), gr.bounds.2.2.1, c'⟩


theorem BandParameters.outer {g : ℂ → ℂ} {p L t x : ℝ}
    (s : BandParameters p L) (b : RegularBand g t (p ^ 100) L (p ^ 35))
    (hx : 0 ≤ x) (hx' : |x| ≤ (cellHeight p : ℝ) / 2) :
    maxMod g (Real.exp (bandTime t (p ^ 100) x) * Real.exp (1 / L ^ 3)) ≤
      Real.exp (2 * L) := by
  have hp := s.large
  have hl := s.scale.angle.level
  have hq := s.powers.2.1
  have hh := s.powers.2.2.2.2.2
  have h₁ : p ^ 100 / L ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr
    (hq.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  have h₂ : 0 ≤ x + p ^ 100 / L ^ 3 := by positivity
  have h₃ : |x + p ^ 100 / L ^ 3| ≤ p ^ 35 := by
    rw [abs_of_nonneg h₂]
    linarith [(abs_le.mp hx').2, s.width.1, Nat.cast_nonneg (α := ℝ) (cellHeight p)]
  have he : bandTime t (p ^ 100) x + 1 / L ^ 3 =
      bandTime t (p ^ 100) (x + p ^ 100 / L ^ 3) := by
    unfold bandTime
    field_simp
    ring
  rw [← Real.exp_add, he]
  exact (b.bound _ h₃).trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx').2]))

theorem BandParameters.good {P : Polynomial ℂ} {g : ℂ → ℂ} {p L a t x n y B η : ℝ} {h : ℕ}
    (s : BandParameters p L) (b : RegularBand g t (p ^ 100) L (p ^ 35))
    (ht : 0 ≤ t) (ha : bandTime t (p ^ 100) (p ^ 35) ≤ a) (hal : a ≤ L)
    (hy : y ≤ B) (hy' : y ≤ amp L ^ 101)
    (c : ChosenWindow (taylorCoeff (productExp P g)) g (Real.exp a) B t (p ^ 100)
      L (cellHeight p) (p ^ 2) y η x n h) :
    t ≤ bandTime t (p ^ 100) x ∧
      GoodWindow P g a B (bandTime t (p ^ 100) x) L (η * (1 + 20 / p ^ 2)) n (p ^ 2) h := by
  have hp := s.large
  have hu := s.scale.projection
  have hx := c.nonneg
  have h₁ : t ≤ bandTime t (p ^ 100) x := le_add_of_nonneg_right (by positivity)
  have h₂ : x ≤ p ^ 35 := by
    linarith [s.width.1, (abs_le.mp c.small).2, Nat.cast_nonneg (α := ℝ) (cellHeight p)]
  have h₃ : bandTime t (p ^ 100) x ≤ a := le_trans
    (add_le_add (le_refl t) (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1 / p ^ 100))) ha
  have h₄ : amp L ^ 101 ≤ Real.exp (2 * L) := by
    rw [two_mul, Real.exp_add, ← amp_whole, ← pow_add]
    exact pow_le_pow_right₀ hu.one (by decide)
  refine ⟨h₁, ht.trans h₁, h₃.trans hal, h₃, ?_, s.outer b hx c.small, ?_, ?_,
    c.upper.le.trans (hy'.trans h₄), c.upper.le.trans hy, c.period, c.size,
    by nlinarith, s.powers.2.2.2.1.trans (by linarith [hu.growth]), c.count, c.tangent, c.cover⟩
  · rw [← b.value]
    exact maxMod_mono b.entire.continuous (Real.exp_pos _).le (Real.exp_le_exp.mpr h₁)
  · refine le_trans ?_ c.large
    rw [← amp_whole]
    linarith [hu.gap (by decide : 88 < 100), pow_nonneg (amp_pos L).le 88]
  · refine le_trans ?_ c.lower
    rw [← amp_whole]
    linarith [hu.gap (by decide : 80 < 100), pow_nonneg (amp_pos L).le 80]

structure RegularPoint (g : ℂ → ℂ) (k : ℕ) (T a t p L : ℝ) : Prop where
  band : RegularBand g t (p ^ 100) L (p ^ 35)
  parameters : BandParameters p L
  lower : (k : ℝ) * T / 2 ≤ L
  upper : L ≤ growth g a
  nonneg : 0 ≤ t
  old : a ≤ L
  room : bandTime t (p ^ 100) (p ^ 35) ≤ a
  distance : a - t ≤ loss k T L
  density : 20 / p ^ 2 ≤ loss k T L

def RegularSelection (P : Polynomial ℂ) (G : ℂ → ℂ) (k : ℕ) (T Y₀ : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ) (a B η : ℝ), Stage P G k T Y₀ g a B η →
    ∃ t p L : ℝ, RegularPoint g k T a t p L

theorem window_of_regular {P : Polynomial ℂ} {G : ℂ → ℂ} {k : ℕ} {T Y₀ : ℝ}
    (hk : taylorCoeff G k ≠ 0) (hy : Y₀ ≤ (k : ℝ) * T / 2)
    (hr : RegularSelection P G k T Y₀) : WindowSelection P G k T Y₀ := by
  intro g a B η z _
  obtain ⟨t, p, L, u⟩ := hr g a B η z
  have hL := u.parameters.scale.angle.level
  have hp := u.parameters.large
  have h₁ := u.upper
  have h₂ : Real.exp (growth g a) = maxMod g (Real.exp a) :=
    Real.exp_log (maxMod_pos z.entire (z.retains ▸ hk : taylorCoeff g k ≠ 0) (Real.exp_pos a))
  have hb : Real.exp L * L ^ 20 ≤ B := by
    refine le_trans ?_ z.cutoff
    rw [← h₂]
    gcongr
  obtain ⟨y, x, n, h, hy', hy'', c⟩ := u.parameters.choose u.band z.count z.pos.le
    (by linarith [u.lower, Real.add_one_le_exp L]) hb
  obtain ⟨ht, hg⟩ := u.parameters.good u.band u.nonneg u.room u.old hy' hy'' c
  exact ⟨_, L, _, n, p ^ 2, h, u.lower, u.upper, by linarith [u.distance],
    le_mul_of_one_le_right z.pos.le (by linarith [show 0 ≤ 20 / p ^ 2 by positivity]),
    mul_le_mul_of_nonneg_left (by linarith [u.density]) z.pos.le, hg, c.net⟩


/- ## Selection by an endpoint penalty

On the last unit interval, subtract a function which tends to infinity
at the right endpoint. At a maximum the graph of the growth function
lies below the translated penalty. Its first-order approximation on a
shorter interval provides all of the regularity used above.
-/

def penalty (a t : ℝ) := (1 / (a - t)) ^ 49 / 49

structure Contact (F : ℝ → ℝ) (a t : ℝ) : Prop where
  left : a - 1 ≤ t
  right : t < a
  level : penalty a t ≤ F t
  upper : ∀ s : ℝ, a - 1 ≤ s → s < a → F s - penalty a s ≤ F t - penalty a t

theorem contact_exists {F : ℝ → ℝ} {a : ℝ} (hc : Continuous F) (hm : Monotone F)
    (h₁ : 1 ≤ F (a - 1)) : ∃ t : ℝ, Contact F a t := by
  have h₂ : 1 ≤ F a := h₁.trans (hm (by linarith))
  let δ := 1 / (49 * F a)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := (div_le_one (by positivity : 0 < 49 * F a)).mpr (by linarith)
  have h₃ : ContinuousOn (fun s => F s - penalty a s) (Icc (a - 1) (a - δ)) := by
    refine hc.continuousOn.sub ?_
    unfold penalty
    refine ((continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_).pow 49).div_const _
    intro x hx
    change a - x ≠ 0
    exact (by linarith [hx.2] : 0 < a - x).ne'
  have h₄ : a - 1 ∈ Icc (a - 1) (a - δ) := ⟨le_rfl, by linarith⟩
  obtain ⟨t, ht, he⟩ := isCompact_Icc.exists_isMaxOn ⟨_, h₄⟩ h₃
  have h₅ : F (a - 1) - penalty a (a - 1) ≤ F t - penalty a t := he h₄
  have h₆ : penalty a t ≤ F t := by
    rw [show penalty a (a - 1) = 1 / 49 by simp [penalty]] at h₅
    linarith
  refine ⟨t, ht.1, by linarith [ht.2], h₆, ?_⟩
  intro s hs hs'
  by_cases h : s ≤ a - δ
  · exact he ⟨hs, h⟩
  have h₇ : 49 * F a ≤ 1 / (a - s) := by
    have heq : 49 * F a = 1 / δ := by unfold δ; field_simp
    rw [heq]
    exact one_div_le_one_div_of_le (sub_pos.mpr hs') (by linarith)
  have h₈ : F a ≤ penalty a s := by
    rw [penalty, le_div_iff₀ (by norm_num : (0 : ℝ) < 49), mul_comm]
    exact h₇.trans (le_self_pow₀ (by linarith) (by decide))
  linarith [hm hs'.le]

theorem growth_exp {g : ℂ → ℂ} {k : ℕ} (hg : Differentiable ℂ g)
    (hk : taylorCoeff g k ≠ 0) (t : ℝ) : Real.exp (growth g t) = maxMod g (Real.exp t) :=
  Real.exp_log (maxMod_pos hg hk (Real.exp_pos t))

theorem growth_continuous {g : ℂ → ℂ} {k : ℕ} (hg : Differentiable ℂ g)
    (hk : taylorCoeff g k ≠ 0) : Continuous (growth g) :=
  (continuous_log_radius hg).log (fun t => (maxMod_pos hg hk (Real.exp_pos t)).ne')

theorem growth_secant {g : ℂ → ℂ} {k : ℕ} {t u : ℝ} (hg : Differentiable ℂ g)
    (hk : taylorCoeff g k ≠ 0) (ht : 0 ≤ t) (htu : t < u) :
    (growth g t - growth g 0) * (u - t) ≤ t * (growth g u - growth g t) := by
  have hu := ht.trans_lt htu
  have h := three_circles hg hu ht htu.le (growth_exp hg hk 0).ge (growth_exp hg hk u).ge
  rw [← growth_exp hg hk t, Real.exp_le_exp, sub_zero, sub_zero] at h
  rw [← mul_div_assoc] at h
  have h' := (le_div_iff₀ hu).mp (show growth g t - growth g 0 ≤
    (growth g u - growth g 0) * t / u by linarith)
  linarith

def contactScale (a t : ℝ) := Real.sqrt (1 / (a - t))

theorem Contact.scale {F : ℝ → ℝ} {a t : ℝ} (c : Contact F a t) :
    0 < contactScale a t ∧ a - t = 1 / contactScale a t ^ 2 ∧
      penalty a t = contactScale a t ^ 98 / 49 := by
  have hp := sub_pos.mpr c.right
  have he : contactScale a t ^ 2 = 1 / (a - t) := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt_pos_of_pos (by positivity), by rw [he, one_div_one_div], ?_⟩
  rw [penalty, ← he, ← pow_mul]

theorem Contact.increase {F : ℝ → ℝ} {a t : ℝ} (c : Contact F a t) :
    F ((t + a) / 2) - F t ≤ 2 ^ 49 * contactScale a t ^ 98 := by
  have h := c.upper ((t + a) / 2) (by linarith [c.left]) (by linarith [c.right])
  have he : penalty a ((t + a) / 2) = 2 ^ 49 * penalty a t := by
    rw [penalty, penalty, show a - (t + a) / 2 = (a - t) / 2 by ring,
      div_div_eq_mul_div, one_mul, div_pow, one_div, inv_pow]
    ring
  rw [he, c.scale.2.2] at h
  linarith [pow_nonneg c.scale.1.le 98]

theorem Contact.growth_bound {g : ℂ → ℂ} {k : ℕ} {a t T : ℝ}
    (c : Contact (growth g) a t) (hg : Differentiable ℂ g) (hk : taylorCoeff g k ≠ 0)
    (ht : 0 ≤ t) (ht' : t ≤ T) (h₀ : growth g 0 ≤ growth g t / 2) :
    growth g t ≤ 2 ^ 51 * T * contactScale a t ^ 100 := by
  have hp := c.scale.1
  have h := growth_secant hg hk ht (by linarith [c.right] : t < (t + a) / 2)
  have h₁ := mul_le_mul_of_nonneg_left c.increase ht
  have h₂ := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (2 : ℝ) ^ 49 * contactScale a t ^ 98)
  have h₃ : (growth g t - growth g 0) * (a - t) ≤ 2 ^ 50 * T * contactScale a t ^ 98 := by
    linarith only [h, h₁, h₂]
  rw [c.scale.2.1, mul_one_div, div_le_iff₀ (by positivity)] at h₃
  linarith


theorem penalty_approximation {M x : ℝ} (hm : 0 < M)
    (hx : 100 * |x| ≤ M) (he : 49 * (x ^ 2 + x) ≤ M) :
    M / (49 * (1 - x / M) ^ 49) ≤ M / 49 + x + 1 := by
  have h₁ : -2 ≤ -(x / M) := by
    rw [le_neg, div_le_iff₀ hm]
    linarith [le_abs_self x]
  have h₂ : 1 - 49 * (x / M) ≤ (1 - x / M) ^ 49 := by
    simpa only [Nat.cast_ofNat, mul_neg, sub_eq_add_neg] using one_add_mul_le_pow h₁ 49
  have h₃ : 0 < 1 - 49 * (x / M) := by
    rw [sub_pos, ← mul_div_assoc, div_lt_one hm]
    linarith [le_abs_self x]
  refine (div_le_div_of_nonneg_left hm.le (by positivity : 0 < 49 * (1 - 49 * (x / M)))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans ?_
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith only [he]

theorem penalty_cost {p x : ℝ} (hp : 100 ≤ p) (hx : |x| ≤ p ^ 35) :
    100 * |x| ≤ p ^ 98 ∧ 49 * (x ^ 2 + x) ≤ p ^ 98 := by
  have h₁ : 1 ≤ p := by linarith
  have h₂ : 100 * p ^ 70 ≤ p ^ 98 := by
    refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ p ^ 70)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h₁ (by decide)
  have h₃ : |x| ≤ p ^ 70 := hx.trans (pow_le_pow_right₀ h₁ (by decide))
  have h₄ := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs, ← pow_mul] at h₄
  constructor
  · linarith
  · norm_num at h₄
    linarith [le_abs_self x, pow_nonneg (by linarith : 0 ≤ p) 70]

theorem band_distance {a t p : ℝ} (hp : 0 < p) (he : a - t = 1 / p ^ 2) (x : ℝ) :
    a - bandTime t (p ^ 100) x = (1 - x / p ^ 98) / p ^ 2 := by
  rw [bandTime, ← sub_sub, he]
  field_simp

theorem band_inside {a t p x : ℝ} (hp : 100 ≤ p) (he : a - t = 1 / p ^ 2)
    (hx : |x| ≤ p ^ 35) :
    a - 1 ≤ bandTime t (p ^ 100) x ∧ bandTime t (p ^ 100) x < a := by
  have hp' : 0 < p := by linarith
  have h₁ := (penalty_cost hp hx).1
  have h₂ : 0 < 1 - x / p ^ 98 := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith [le_abs_self x, pow_pos hp' 98]
  have h₃ : 1 - x / p ^ 98 ≤ 2 := by
    have h₄ : -1 ≤ x / p ^ 98 := (le_div_iff₀ (by positivity)).mpr
      (by linarith [neg_le_abs x, pow_pos hp' 98])
    linarith
  have h₄ := band_distance hp' he x
  have h₅ := (div_le_one (by positivity : 0 < p ^ 2)).mpr (h₃.trans (by nlinarith))
  exact ⟨by linarith, by linarith [div_pos h₂ (pow_pos hp' 2)]⟩

theorem penalty_band {a t p x : ℝ} (hp : 100 ≤ p) (he : a - t = 1 / p ^ 2)
    (hx : |x| ≤ p ^ 35) :
    penalty a (bandTime t (p ^ 100) x) ≤ p ^ 98 / 49 + x + 1 := by
  have hp' : 0 < p := by linarith
  obtain ⟨h₁, h₂⟩ := penalty_cost hp hx
  rw [penalty, band_distance hp' he, div_div_eq_mul_div, one_mul, div_pow, ← pow_mul,
    ← div_mul_eq_div_div_swap]
  exact penalty_approximation (pow_pos hp' 98) h₁ h₂

theorem Contact.regular {g : ℂ → ℂ} {k : ℕ} {a t : ℝ}
    (c : Contact (growth g) a t) (hg : Differentiable ℂ g) (hk : taylorCoeff g k ≠ 0)
    (hp : 100 ≤ contactScale a t) :
    RegularBand g t (contactScale a t ^ 100) (growth g t) (contactScale a t ^ 35) := by
  refine ⟨hg, pow_pos c.scale.1 100, pow_pos c.scale.1 35, (growth_exp hg hk _).symm, ?_⟩
  intro x hx
  obtain ⟨h₁, h₂⟩ := band_inside hp c.scale.2.1 hx
  have h₃ := c.upper _ h₁ h₂
  rw [c.scale.2.2] at h₃
  rw [← growth_exp hg hk, Real.exp_le_exp]
  linarith only [h₃, penalty_band hp c.scale.2.1 hx]


/- ## The cost of the selected interval -/

theorem allowance_power {k : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) :
    allowance k T L ^ 100 = (k : ℝ) * T / (10 * L) := by
  unfold allowance
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem allowance_factor {k : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) :
    101 / 100 * allowance k T L ≤ allowance k T (L / 5) := by
  apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (allowance_nonneg hT (by positivity))
  rw [mul_pow, allowance_power hT hL, allowance_power hT (by positivity)]
  have h : ((101 : ℝ) / 100) ^ 100 ≤ 5 := by norm_num
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k : ℝ) * T / (10 * L))).trans_eq
    (by ring)

theorem loss_pays {k : ℕ} {p T L : ℝ} (hT : 0 < T) (hL : 0 < L) (hp : 10000 ≤ p)
    (hk : 10 * 2 ^ 51 ≤ (k : ℝ)) (hb : L ≤ 2 ^ 51 * T * p ^ 100) :
    20 / p ^ 2 ≤ loss k T L := by
  have hp' : 0 < p := by linarith
  have h₁ : 1 / p ≤ allowance k T L := by
    apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (allowance_nonneg hT.le hL)
    rw [div_pow, one_pow, allowance_power hT.le hL, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hb, mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ T * p ^ 100)]
  have h₂ : 20 / p ^ 2 ≤ (1 / p) / 200 := by
    field_simp
    linarith
  unfold loss
  linarith only [h₁, h₂, allowance_factor (k := k) hT.le hL]

theorem contact_scale_large {k : ℕ} {p T L : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hk : 2 ^ 52 * (10000 : ℝ) ^ 100 ≤ (k : ℝ)) (hl : (k : ℝ) * T / 2 ≤ L)
    (hu : L ≤ 2 ^ 51 * T * p ^ 100) : 10000 ≤ p := by
  apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) hp.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ) ^ 52 * T)
  linarith only [mul_le_mul_of_nonneg_right hk hT.le, hl, hu]

theorem Contact.ceiling {F : ℝ → ℝ} {a t : ℝ} (c : Contact F a t)
    (hp : 100 ≤ contactScale a t) : contactScale a t ^ 96 ≤ F t := by
  refine le_trans ?_ c.level
  rw [c.scale.2.2, le_div_iff₀ (by norm_num : (0 : ℝ) < 49)]
  have h : 49 ≤ contactScale a t ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg c.scale.1.le 96)).trans_eq (by rw [← pow_add])

theorem contact_point {g : ℂ → ℂ} {k : ℕ} {a t T : ℝ}
    (c : Contact (growth g) a t) (hg : Differentiable ℂ g) (hk : taylorCoeff g k ≠ 0)
    (hk₁ : 2 ^ 52 * (10000 : ℝ) ^ 100 ≤ (k : ℝ)) (hk₂ : 10 * 2 ^ 51 ≤ (k : ℝ))
    (hT : 10 ≤ T) (ha : T - 1 ≤ a) (ha' : a ≤ T)
    (h₀ : growth g 0 ≤ growth g t / 2) (hl : (k : ℝ) * T / 2 ≤ growth g t)
    (hs : SamplingScale (growth g t)) :
    RegularPoint g k T a t (contactScale a t) (growth g t) := by
  have ht : 0 ≤ t := by linarith [c.left]
  have hT' : 0 < T := by linarith
  have hu := c.growth_bound hg hk ht (c.right.le.trans ha') h₀
  have hp := contact_scale_large hT' c.scale.1 hk₁ hl hu
  have hp' : 100 ≤ contactScale a t := by linarith
  have hL : 0 < growth g t := by linarith [hs.angle.level]
  have hd := loss_pays hT' hL hp hk₂ hu
  have hr := band_inside hp' c.scale.2.1
    (show |contactScale a t ^ 35| ≤ contactScale a t ^ 35 by rw [abs_of_pos (pow_pos c.scale.1 35)])
  refine ⟨c.regular hg hk hp', ⟨hs, hp', c.ceiling hp'⟩, hl, growth_mono hg hk c.right.le,
    ht, ?_, hr.2.le, ?_, hd⟩
  · have h₂ : 2 ≤ (k : ℝ) := by linarith
    linarith only [ha', hl, mul_le_mul_of_nonneg_right h₂ hT'.le]
  · rw [c.scale.2.1]
    exact (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 20) (sq_nonneg _)).trans hd


theorem regular_selection {P : Polynomial ℂ} {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {k : ℕ} (hk₀ : 0 < k) (hk : taylorCoeff G k ≠ 0)
    (hk₁ : 2 ^ 52 * (10000 : ℝ) ^ 100 ≤ (k : ℝ)) (hk₂ : 10 * 2 ^ 51 ≤ (k : ℝ)) (Y₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, RegularSelection P G k T Y₀ := by
  let C := ∑' j, ‖taylorCoeff G j‖ * (1 : ℝ) ^ j
  obtain ⟨M, hM⟩ := eventually_atTop.mp sampling_scale_eventually
  filter_upwards [uniform_growth_lower hk₀ hk, eventually_ge_atTop (10 : ℝ),
    eventually_ge_atTop M, eventually_ge_atTop (2 * C)] with T hlow hT hTM hTC
  intro g a B η s
  have hk' : taylorCoeff g k ≠ 0 := by rwa [s.retains]
  have h₂ : 2 ≤ (k : ℝ) := by linarith
  have hT' : 0 ≤ T := by linarith
  have h₁ : T ≤ (k : ℝ) * T / 2 := by linarith only [mul_le_mul_of_nonneg_right h₂ hT']
  have ha : 1 ≤ growth g (a - 1) :=
    le_trans (by linarith) (hlow g s.entire s.retains _ (by linarith [s.lower]))
  obtain ⟨t, c⟩ := contact_exists (growth_continuous s.entire hk') (growth_mono s.entire hk') ha
  have hl := hlow g s.entire s.retains t (by linarith [s.lower, c.left])
  have h₀ : growth g 0 ≤ C := by
    rw [growth, Real.exp_zero]
    exact (Real.log_le_self (maxMod_pos s.entire hk' zero_lt_one).le).trans
      (subseries_bound s.entire hG s.subseries zero_le_one)
  exact ⟨t, _, _, contact_point c s.entire hk' hk₁ hk₂ hT s.lower s.upper
    (by linarith) hl (hM _ (by linarith))⟩

theorem window_principle : WindowPrinciple := by
  intro P _ G hG _ _
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_ge_atTop ⌈2 ^ 52 * (10000 : ℝ) ^ 100⌉₊,
    eventually_ge_atTop ⌈10 * (2 : ℝ) ^ 51⌉₊] with k hk hk₁ hk₂
  intro hkG Y₀ _
  have hk₁' : 2 ^ 52 * (10000 : ℝ) ^ 100 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk₁)
  have hk₂' : 10 * (2 : ℝ) ^ 51 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk₂)
  filter_upwards [regular_selection (P := P) hG hk hkG hk₁' hk₂' Y₀,
    eventually_ge_atTop (2 * Y₀ / (k : ℝ))] with T h hT
  have h₁ := (div_le_iff₀ (by positivity : 0 < (k : ℝ))).mp hT
  exact window_of_regular hkG (by linarith) h

theorem descent_principle : DescentPrinciple :=
  descent_of_windows window_principle


end
end Fabry517

theorem target : fcTypeOfName% "Erdos517.erdos_517" := by
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  intro f n hn a ha hf w
  exact Fabry517.infinite_fibres_of_descent Fabry517.descent_principle hn ha hf w
