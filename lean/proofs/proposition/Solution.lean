import Target

open Matrix Finset

abbrev W3 := Fin 3
abbrev W9 := W3 × W3
abbrev WM (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι]

noncomputable def wMass (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

noncomputable def wLength (C : WM ι) (v : ι → ℂ) :=
  Real.sqrt (wMass (C *ᵥ v))

noncomputable def wOp (C : WM ι) :=
  sSup (wLength C '' {v | wMass v = 1})

lemma wLower (C : WM ι) (v : ι → ℂ) (hv : wMass v = 1) :
    wMass (C *ᵥ v) ≤ wOp C ^ 2 := by
  have hb : BddAbove (wLength C '' {u | wMass u = 1}) := by
    refine ⟨Real.sqrt (∑ i, (∑ j, ‖C i j‖)^2), ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    change wMass u = 1 at hu
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    rw [Complex.normSq_eq_norm_sq]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    have h : Complex.normSq (u j) ≤ 1 :=
      (Finset.single_le_sum (fun l _ => Complex.normSq_nonneg (u l)) (mem_univ j)).trans hu.le
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith
  have h : wLength C v ≤ wOp C := le_csSup hb ⟨v,hv,rfl⟩
  unfold wLength at h
  simpa only [Real.sq_sqrt (show 0 ≤ wMass (C *ᵥ v) from
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

-- Both parties use the same three observables. The third commutes with the
-- first two and acts as minus the identity on the first two coordinates.
def wA : W3 → WM W3 :=
  ![!![1,0,0; 0,-1,0; 0,0,-1],
    !![0,1,0; 1,0,0; 0,0,-1],
    !![-1,0,0; 0,-1,0; 0,0,1]]

def wM : Matrix W3 W3 ℝ := !![1,1,0; 1,-1,0; 0,0,1]

lemma wSharp (a : W3) : (wA a)ᴴ = wA a ∧ wA a * wA a = 1 := by
  constructor <;> ext i j <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [wA, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

def wK : WM W3 := !![0,2,0; -2,0,0; 0,0,0]

lemma wComm (a b : W3) :
    wA a * wA b - wA b * wA a =
      if a = 0 ∧ b = 1 then wK else if a = 1 ∧ b = 0 then -wK else 0 := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [wA, wK, Matrix.mul_apply, Fin.sum_univ_succ]

lemma wNeg (C : WM ι) : wOp (-C) = wOp C := by
  have he : wLength (-C) = wLength C := by
    funext v
    simp [wLength, wMass, Matrix.neg_mulVec]
  rw [wOp, he, ← wOp]

lemma wK_mass (v : W3 → ℂ) :
    wMass (wK *ᵥ v) = 4 * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
  norm_num [wK, wMass, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, map_mul,
    Complex.normSq_ofNat]
  ring

lemma wOp_K : wOp wK = 2 := by
  let e : W3 → ℂ := ![1,0,0]
  have he : wMass e = 1 := by norm_num [wMass, e, Fin.sum_univ_succ]
  have hf : wLength wK e = 2 := by norm_num [wLength, wK_mass, e, Real.sqrt_eq_iff_eq_sq]
  refine IsGreatest.csSup_eq (s := wLength wK '' {v | wMass v = 1}) ⟨⟨e,he,hf⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  change wMass v = 1 at hv
  norm_num [wMass, Fin.sum_univ_succ] at hv
  change Complex.normSq (v 0) + (Complex.normSq (v 1) + Complex.normSq (v 2)) = 1 at hv
  rw [wLength, wK_mass]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Complex.normSq_nonneg (v 2)]⟩

lemma wOp_zero : wOp (0 : WM W3) = 0 := by
  let e : W3 → ℂ := ![1,0,0]
  have he : wMass e = 1 := by norm_num [wMass, e, Fin.sum_univ_succ]
  refine IsGreatest.csSup_eq (s := wLength (0 : WM W3) '' {v | wMass v = 1})
    ⟨⟨e,he,by simp [wLength, wMass]⟩, ?_⟩
  rintro _ ⟨v,_,rfl⟩
  simp [wLength, wMass]

noncomputable def wScore (i j : W3) := wOp (wA i * wA j - wA j * wA i) / 4

lemma wScore_eq (i j : W3) : wScore i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1/2 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [wScore, wComm, wNeg, wOp_K, wOp_zero]

noncomputable def wOrder :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), ∑ k, ∑ l ∈ univ.filter (fun l => k ≠ l),
    |wM i k * wM j l| * wScore i j * wScore k l

lemma wOrder_eq : wOrder = 1 := by
  norm_num [wOrder, Finset.sum_filter, Fin.sum_univ_succ, wScore_eq, wM]

def wSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def wVal (st : (W3 → Bool) × (W3 → Bool)) :=
  ∑ i, ∑ j, wM i j * wSign (st.1 i) * wSign (st.2 j)

lemma wCHSH (a b c d : Bool) :
    wSign a * wSign c + wSign a * wSign d + wSign b * wSign c - wSign b * wSign d ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [wSign]

lemma wClass : sSup (Set.range wVal) = 3 := by
  refine IsGreatest.csSup_eq ⟨⟨(fun _ => true, fun _ => true), ?_⟩, ?_⟩
  · norm_num [wVal, wM, wSign, Fin.sum_univ_succ]
  rintro _ ⟨⟨s,t⟩,rfl⟩
  have h (a b : Bool) : wSign a * wSign b ≤ 1 := by
    cases a <;> cases b <;> norm_num [wSign]
  norm_num [wVal, wM, Fin.sum_univ_succ]
  linarith [wCHSH (s 0) (s 1) (t 0) (t 1), h (s 2) (t 2)]

noncomputable def wBell : WM W9 := fun i j =>
  ∑ x, ∑ y, (wM x y : ℂ) * wA x i.1 j.1 * wA y i.2 j.2

noncomputable def wInput (i : W9) : ℂ :=
  (!![7,1,0; 1,-7,0; 0,0,0] : WM W3) i.1 i.2 / 10

noncomputable def wOutput (i : W9) : ℂ :=
  (!![23,13,0; 13,-23,0; 0,0,0] : WM W3) i.1 i.2 / 10

lemma wActive (i j : W9) : wBell i j =
    wA 0 i.1 j.1 * (wA 0 i.2 j.2 + wA 1 i.2 j.2) +
    wA 1 i.1 j.1 * (wA 0 i.2 j.2 - wA 1 i.2 j.2) + wA 2 i.1 j.1 * wA 2 i.2 j.2 := by
  norm_num [wBell, wM, Fin.sum_univ_succ]
  ring

lemma wAction : wBell *ᵥ wInput = wOutput := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
      wActive, wInput, wOutput, wA]

lemma wWitness : (349:ℝ)/25 ≤ wOp wBell ^ 2 := by
  have hi : wMass wInput = 1 := by
    norm_num [wMass, Fintype.sum_prod_type, Fin.sum_univ_succ, wInput,
      map_div₀, Complex.normSq_ofNat]
  have ho : wMass wOutput = 349/25 := by
    norm_num [wMass, Fintype.sum_prod_type, Fin.sum_univ_succ, wOutput,
      map_div₀, Complex.normSq_ofNat]
  rw [← ho, ← wAction]
  exact wLower _ _ hi

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have he : wOp wBell ^ 2 ≤ sSup (Set.range wVal) ^ 2 + 4*wOrder :=
    h 3 3 3 3 (by decide) (by decide) (by decide) (by decide) wM wA wA wSharp wSharp
  rw [wClass, wOrder_eq] at he
  linarith [wWitness]
