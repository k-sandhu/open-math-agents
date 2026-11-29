import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R4.H2.R4.H2.R1.H2.R1.H1`

Projective chart sending the pencil center `p ∈ V` to vertical infinity via
`φ(q) = ((q 1 - p 1) / d(q), 1 / d(q))`, where `d(q) = (q 0 - p 0) + t * (q 1 - p 1)` avoids
zero on `V.erase p`. Lines through `p` map to vertical lines `z.1 = x` (at most 3 points of `W`,
and exactly 3 when `line[ℝ, p, q]` is a 4-point line of `V`), and lines `L ∈ B` avoiding `p` map
injectively to nonvertical affine lines `z.2 = a * z.1 + b`.
-/

-- Step Erdos101.erdos_101.R4.H2.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R4.H2.R1.H2.R1
-- Credit: @k-sandhu

open EuclideanGeometry
open scoped Classical

lemma mem_line_iff_cross {a b q : ℝ²} (hab : a ≠ b) :
    q ∈ line[ℝ, a, b] ↔ (b 1 - a 1) * (q 0 - a 0) = (b 0 - a 0) * (q 1 - a 1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hcross
    by_cases h0 : b 0 - a 0 ≠ 0
    · refine ⟨(q 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ h0]
        ring
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hmul : ((q 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1) * (b 0 - a 0) =
            q 1 * (b 0 - a 0) := by
          have hdiv : (q 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) * (b 0 - a 0) =
              (b 1 - a 1) * (q 0 - a 0) := by
            rw [mul_right_comm, div_mul_cancel₀ _ h0, mul_comm]
          calc
            ((q 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1) * (b 0 - a 0)
                = (q 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) * (b 0 - a 0) + a 1 * (b 0 - a 0) := by
                    ring
            _ = (b 1 - a 1) * (q 0 - a 0) + a 1 * (b 0 - a 0) := by rw [hdiv]
            _ = (b 0 - a 0) * (q 1 - a 1) + a 1 * (b 0 - a 0) := by rw [hcross]
            _ = q 1 * (b 0 - a 0) := by ring
        exact mul_right_cancel₀ h0 hmul
    · push Not at h0
      have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp h1).symm
      refine ⟨(q 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hq0 : q 0 - a 0 = 0 := by
          rw [h0, zero_mul] at hcross
          exact (mul_eq_zero.mp hcross).resolve_left h1
        rw [h0, mul_zero, zero_add]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ h1]
        ring

lemma card_filter_linear_le_four {V : Finset ℝ²} (hNC : NonCollinearFor 5 (V : Set ℝ²))
    (p : ℝ²) (α β γ : ℝ) (hne : α ≠ 0 ∨ β ≠ 0) :
    (V.filter (fun q => α * (q 0 - p 0) + β * (q 1 - p 1) = γ)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (V.filter (fun q => α * (q 0 - p 0) + β * (q 1 - p 1) = γ)).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h5
  have hAV : (A : Set ℝ²) ⊆ (V : Set ℝ²) := fun q hq =>
    Finset.mem_coe.mpr (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hq))).1
  have hAncard : (A : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hAcard
  have hnotcol : ¬ Collinear ℝ (A : Set ℝ²) := hNC (A : Set ℝ²) hAV A.finite_toSet hAncard
  apply hnotcol
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have ha_eq : α * (a 0 - p 0) + β * (a 1 - p 1) = γ := (Finset.mem_filter.mp (hAsub haA)).2
  let v : ℝ² := (-β) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    α • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  have hv0 : v 0 = -β := by
    simp [v, EuclideanSpace.single_apply]
  have hv1 : v 1 = α := by
    simp [v, EuclideanSpace.single_apply]
  refine ⟨a, v, fun q hq => ?_⟩
  have hq_eq : α * (q 0 - p 0) + β * (q 1 - p 1) = γ :=
    (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hq))).2
  have hdiff : α * (q 0 - a 0) + β * (q 1 - a 1) = 0 := by linarith
  rcases hne with hα | hβ
  · refine ⟨(q 1 - a 1) / α, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hv0]
      have hmul : q 0 * α = ((q 1 - a 1) / α * -β + a 0) * α := by
        have hd : (q 1 - a 1) / α * -β * α = -(β * (q 1 - a 1)) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hα]
          ring
        calc
          q 0 * α = a 0 * α - β * (q 1 - a 1) := by linarith
          _ = -(β * (q 1 - a 1)) + a 0 * α := by ring
          _ = (q 1 - a 1) / α * -β * α + a 0 * α := by rw [hd]
          _ = ((q 1 - a 1) / α * -β + a 0) * α := by ring
      exact mul_right_cancel₀ hα hmul
    · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hv1]
      rw [div_mul_cancel₀ _ hα]
      ring
  · refine ⟨-(q 0 - a 0) / β, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hv0]
      have hd : -(q 0 - a 0) / β * -β = q 0 - a 0 := by
        rw [mul_neg, div_mul_cancel₀ _ hβ]
        ring
      rw [hd]
      ring
    · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hv1]
      have hmul : q 1 * β = (-(q 0 - a 0) / β * α + a 1) * β := by
        have hd : -(q 0 - a 0) / β * α * β = -(α * (q 0 - a 0)) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hβ]
          ring
        calc
          q 1 * β = a 1 * β - α * (q 0 - a 0) := by linarith
          _ = -(α * (q 0 - a 0)) + a 1 * β := by ring
          _ = -(q 0 - a 0) / β * α * β + a 1 * β := by rw [hd]
          _ = (-(q 0 - a 0) / β * α + a 1) * β := by ring
      exact mul_right_cancel₀ hβ hmul

lemma ncard_inter_eq_filter_card (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    ((L : Set ℝ²) ∩ (V : Set ℝ²)).ncard = (V.filter (fun q => q ∈ L)).card := by
  have hset : ((L : Set ℝ²) ∩ (V : Set ℝ²)) = ((V.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext q
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

lemma exists_lin_eq_of_line_notMem {V : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (hpL : p ∉ L) :
    ∃ α β : ℝ, ∀ q : ℝ², q ∈ L ↔ α * (q 0 - p 0) + β * (q 1 - p 1) = 1 := by
  rcases hL.1 with ⟨u, -, v, -, huv, rfl⟩
  let α₀ : ℝ := v 1 - u 1
  let β₀ : ℝ := -(v 0 - u 0)
  let γ₀ : ℝ := α₀ * (u 0 - p 0) + β₀ * (u 1 - p 1)
  have hiff₀ : ∀ q : ℝ², q ∈ line[ℝ, u, v] ↔ α₀ * (q 0 - p 0) + β₀ * (q 1 - p 1) = γ₀ := by
    intro q
    rw [mem_line_iff_cross huv]
    have hid : α₀ * (q 0 - p 0) + β₀ * (q 1 - p 1) - γ₀ =
        (v 1 - u 1) * (q 0 - u 0) - (v 0 - u 0) * (q 1 - u 1) := by
      dsimp only [α₀, β₀, γ₀]
      ring
    constructor <;> intro h <;> linarith
  have hγ₀ : γ₀ ≠ 0 := by
    intro h0
    apply hpL
    rw [hiff₀ p]
    simp [h0]
  refine ⟨α₀ / γ₀, β₀ / γ₀, fun q => ?_⟩
  rw [hiff₀ q]
  constructor
  · intro h
    calc
      α₀ / γ₀ * (q 0 - p 0) + β₀ / γ₀ * (q 1 - p 1)
          = (α₀ * (q 0 - p 0) + β₀ * (q 1 - p 1)) / γ₀ := by ring
      _ = γ₀ / γ₀ := by rw [h]
      _ = 1 := div_self hγ₀
  · intro h
    have hmul : (α₀ / γ₀ * (q 0 - p 0) + β₀ / γ₀ * (q 1 - p 1)) * γ₀ = 1 * γ₀ := by rw [h]
    have hlhs : (α₀ / γ₀ * (q 0 - p 0) + β₀ / γ₀ * (q 1 - p 1)) * γ₀ =
        α₀ * (q 0 - p 0) + β₀ * (q 1 - p 1) := by
      calc
        (α₀ / γ₀ * (q 0 - p 0) + β₀ / γ₀ * (q 1 - p 1)) * γ₀
            = α₀ / γ₀ * γ₀ * (q 0 - p 0) + β₀ / γ₀ * γ₀ * (q 1 - p 1) := by ring
        _ = α₀ * (q 0 - p 0) + β₀ * (q 1 - p 1) := by
            rw [div_mul_cancel₀ _ hγ₀, div_mul_cancel₀ _ hγ₀]
    linarith

lemma card_image_filter_eq {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (hinj : Set.InjOn f (s : Set α)) (P : β → Prop)
    [DecidablePred P] [DecidablePred (fun a => P (f a))] :
    ((s.image f).filter P).card = (s.filter (fun a => P (f a))).card := by
  have heq : (s.image f).filter P = (s.filter (fun a => P (f a))).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hP⟩
      exact ⟨a, ⟨ha, hP⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hP⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hP⟩
  rw [heq, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1.H1 := by
  intro V p B hNC hpV hB
  let V' : Finset ℝ² := V.erase p
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (V'.image (fun q => -(q 0 - p 0) / (q 1 - p 1)))
  let d : ℝ² → ℝ := fun q => (q 0 - p 0) + t * (q 1 - p 1)
  have hd_ne : ∀ q ∈ V', d q ≠ 0 := by
    intro q hq h0
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    by_cases h1 : q 1 - p 1 = 0
    · have h0' : q 0 - p 0 = 0 := by
        dsimp only [d] at h0
        rw [h1, mul_zero, add_zero] at h0
        exact h0
      apply hqp
      ext i
      fin_cases i
      · exact sub_eq_zero.mp h0'
      · exact sub_eq_zero.mp h1
    · apply ht
      refine Finset.mem_image.mpr ⟨q, hq, ?_⟩
      have hmul : t * (q 1 - p 1) = -(q 0 - p 0) := by
        dsimp only [d] at h0
        linarith
      exact ((eq_div_iff h1).mpr hmul).symm
  let φ : ℝ² → ℝ × ℝ := fun q => ((q 1 - p 1) / d q, 1 / d q)
  have hφ_inj : Set.InjOn φ (V' : Set ℝ²) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hd1 : d q₁ ≠ 0 := hd_ne q₁ hq₁
    have hd2 : d q₂ ≠ 0 := hd_ne q₂ hq₂
    have h2 : 1 / d q₁ = 1 / d q₂ := congrArg Prod.snd heq
    have h1 : (q₁ 1 - p 1) / d q₁ = (q₂ 1 - p 1) / d q₂ := congrArg Prod.fst heq
    have hdeq : d q₁ = d q₂ := by
      have := congrArg Inv.inv h2
      simpa [one_div] using this
    rw [hdeq] at h1
    have hy : q₁ 1 - p 1 = q₂ 1 - p 1 := by
      have hm := congrArg (· * d q₂) h1
      rwa [div_mul_cancel₀ _ hd2, div_mul_cancel₀ _ hd2] at hm
    have hx : q₁ 0 - p 0 = q₂ 0 - p 0 := by
      dsimp only [d] at hdeq
      rw [hy] at hdeq
      linarith
    ext i
    fin_cases i
    · change q₁ 0 = q₂ 0
      linarith
    · change q₁ 1 = q₂ 1
      linarith
  let W : Finset (ℝ × ℝ) := V'.image φ
  have hW_card : W.card + 1 = V.card := by
    dsimp only [W, V']
    rw [Finset.card_image_of_injOn hφ_inj, Finset.card_erase_add_one hpV]
  have hvert_iff : ∀ q ∈ V', ∀ x : ℝ,
      (φ q).1 = x ↔ (-x) * (q 0 - p 0) + (1 - x * t) * (q 1 - p 1) = 0 := by
    intro q hq x
    have hdq : d q ≠ 0 := hd_ne q hq
    dsimp only [φ]
    rw [div_eq_iff hdq]
    have hid : (q 1 - p 1) - x * d q = (-x) * (q 0 - p 0) + (1 - x * t) * (q 1 - p 1) := by
      dsimp only [d]
      ring
    constructor <;> intro h <;> linarith
  have hgraph_iff : ∀ q ∈ V', ∀ a b : ℝ,
      (φ q).2 = a * (φ q).1 + b ↔ b * (q 0 - p 0) + (a + b * t) * (q 1 - p 1) = 1 := by
    intro q hq a b
    have hdq : d q ≠ 0 := hd_ne q hq
    dsimp only [φ]
    constructor
    · intro h
      have hm := congrArg (· * d q) h
      have hlhs : 1 / d q * d q = 1 := div_mul_cancel₀ 1 hdq
      have hrhs : (a * ((q 1 - p 1) / d q) + b) * d q =
          b * (q 0 - p 0) + (a + b * t) * (q 1 - p 1) := by
        have h1 : a * ((q 1 - p 1) / d q) * d q = a * (q 1 - p 1) := by
          rw [mul_assoc, div_mul_cancel₀ _ hdq]
        calc
          (a * ((q 1 - p 1) / d q) + b) * d q
              = a * ((q 1 - p 1) / d q) * d q + b * d q := by ring
          _ = a * (q 1 - p 1) + b * ((q 0 - p 0) + t * (q 1 - p 1)) := by rw [h1]
          _ = b * (q 0 - p 0) + (a + b * t) * (q 1 - p 1) := by ring
      linarith
    · intro h
      apply mul_right_cancel₀ hdq
      have hlhs : 1 / d q * d q = 1 := div_mul_cancel₀ 1 hdq
      have hrhs : (a * ((q 1 - p 1) / d q) + b) * d q =
          b * (q 0 - p 0) + (a + b * t) * (q 1 - p 1) := by
        have h1 : a * ((q 1 - p 1) / d q) * d q = a * (q 1 - p 1) := by
          rw [mul_assoc, div_mul_cancel₀ _ hdq]
        calc
          (a * ((q 1 - p 1) / d q) + b) * d q
              = a * ((q 1 - p 1) / d q) * d q + b * d q := by ring
          _ = a * (q 1 - p 1) + b * ((q 0 - p 0) + t * (q 1 - p 1)) := by rw [h1]
          _ = b * (q 0 - p 0) + (a + b * t) * (q 1 - p 1) := by ring
      linarith
  have hvert : ∀ x : ℝ, (W.filter (fun z => z.1 = x)).card ≤ 3 := by
    intro x
    dsimp only [W]
    rw [card_image_filter_eq V' φ hφ_inj (fun z => z.1 = x)]
    have hne : -x ≠ 0 ∨ 1 - x * t ≠ 0 := by
      by_cases hx : x = 0
      · right
        simp [hx]
      · left
        exact neg_ne_zero.mpr hx
    have h4 := card_filter_linear_le_four hNC p (-x) (1 - x * t) 0 hne
    have hpeq : p ∈ V.filter (fun q => (-x) * (q 0 - p 0) + (1 - x * t) * (q 1 - p 1) = 0) := by
      refine Finset.mem_filter.mpr ⟨hpV, ?_⟩
      ring
    have heq : V'.filter (fun q => (φ q).1 = x) =
        (V.filter (fun q => (-x) * (q 0 - p 0) + (1 - x * t) * (q 1 - p 1) = 0)).erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase, V']
      constructor
      · rintro ⟨⟨hqp, hqV⟩, hφx⟩
        exact ⟨hqp, hqV, (hvert_iff q (Finset.mem_erase.mpr ⟨hqp, hqV⟩) x).mp hφx⟩
      · rintro ⟨hqp, hqV, hlin⟩
        exact ⟨⟨hqp, hqV⟩, (hvert_iff q (Finset.mem_erase.mpr ⟨hqp, hqV⟩) x).mpr hlin⟩
    rw [heq]
    have her := Finset.card_erase_add_one hpeq
    omega
  have hgraph : ∀ a b : ℝ, (W.filter (fun z => z.2 = a * z.1 + b)).card ≤ 4 := by
    intro a b
    dsimp only [W]
    rw [card_image_filter_eq V' φ hφ_inj (fun z => z.2 = a * z.1 + b)]
    by_cases hzero : b = 0 ∧ a + b * t = 0
    · have hempty : V'.filter (fun q => (φ q).2 = a * (φ q).1 + b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqV', hqeq⟩
        have hlin := (hgraph_iff q hqV' a b).mp hqeq
        rw [hzero.2, hzero.1] at hlin
        linarith
      rw [hempty]
      simp
    · have hne : b ≠ 0 ∨ a + b * t ≠ 0 := by
        by_cases hb : b = 0
        · right
          intro hab
          exact hzero ⟨hb, hab⟩
        · exact Or.inl hb
      have hsub : V'.filter (fun q => (φ q).2 = a * (φ q).1 + b) ⊆
          V.filter (fun q => b * (q 0 - p 0) + (a + b * t) * (q 1 - p 1) = 1) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqV', hqeq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hqV', (hgraph_iff q hqV' a b).mp hqeq⟩
      exact (Finset.card_le_card hsub).trans (card_filter_linear_le_four hNC p b (a + b * t) 1 hne)
  have hvert3 : ∀ q ∈ V', line[ℝ, p, q] ∈ linesWithPointsFor 4 (V : Set ℝ²) →
      (W.filter (fun u => u.1 = (φ q).1)).card = 3 := by
    intro q hq hpq4
    have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    have hdq : d q ≠ 0 := hd_ne q hq
    dsimp only [W]
    rw [card_image_filter_eq V' φ hφ_inj (fun u => u.1 = (φ q).1)]
    have hiff_r : ∀ r ∈ V', (φ r).1 = (φ q).1 ↔ r ∈ line[ℝ, p, q] := by
      intro r hr
      have hdr : d r ≠ 0 := hd_ne r hr
      rw [mem_line_iff_cross hpq]
      dsimp only [φ]
      rw [div_eq_div_iff hdr hdq]
      have hid : (r 1 - p 1) * d q - (q 1 - p 1) * d r =
          (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
        dsimp only [d]
        ring
      constructor <;> intro h <;> linarith
    have heq : V'.filter (fun r => (φ r).1 = (φ q).1) = (V.filter (fun r => r ∈ line[ℝ, p, q])).erase p := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, V']
      constructor
      · rintro ⟨⟨hrp, hrV⟩, hφr⟩
        exact ⟨hrp, hrV, (hiff_r r (Finset.mem_erase.mpr ⟨hrp, hrV⟩)).mp hφr⟩
      · rintro ⟨hrp, hrV, hrL⟩
        exact ⟨⟨hrp, hrV⟩, (hiff_r r (Finset.mem_erase.mpr ⟨hrp, hrV⟩)).mpr hrL⟩
    rw [heq]
    have hpmem : p ∈ V.filter (fun r => r ∈ line[ℝ, p, q]) :=
      Finset.mem_filter.mpr ⟨hpV, left_mem_affineSpan_pair ℝ p q⟩
    have hcard4 : (V.filter (fun r => r ∈ line[ℝ, p, q])).card = 4 := by
      rw [← ncard_inter_eq_filter_card]
      exact hpq4.2
    have her := Finset.card_erase_add_one hpmem
    omega
  have hex_ab : ∀ L ∈ B, ∃ ab : ℝ × ℝ,
      ∀ q : ℝ², q ∈ L ↔ ab.2 * (q 0 - p 0) + (ab.1 + ab.2 * t) * (q 1 - p 1) = 1 := by
    intro L hL
    obtain ⟨α, β, hαβ⟩ := exists_lin_eq_of_line_notMem (hB L hL).1 (hB L hL).2.1
    refine ⟨(β - α * t, α), fun q => ?_⟩
    have hβ : β - α * t + α * t = β := by ring
    rw [hβ]
    exact hαβ q
  let ψ : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if hL : L ∈ B then Classical.choose (hex_ab L hL) else (0, 0)
  have hψ_spec : ∀ L (hL : L ∈ B) (q : ℝ²),
      q ∈ L ↔ (ψ L).2 * (q 0 - p 0) + ((ψ L).1 + (ψ L).2 * t) * (q 1 - p 1) = 1 := by
    intro L hL q
    simpa only [ψ, dif_pos hL] using Classical.choose_spec (hex_ab L hL) q
  have hψ_inj : Set.InjOn ψ (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    ext q
    rw [hψ_spec L₁ hL₁ q, hψ_spec L₂ hL₂ q, heq]
  let T : Finset (ℝ × ℝ) := B.image ψ
  have hT_card : B.card ≤ T.card := by
    dsimp only [T]
    rw [Finset.card_image_of_injOn hψ_inj]
  refine ⟨W, T, hW_card, hT_card, hvert, hgraph, ?_⟩
  intro ab hab
  rcases Finset.mem_image.mp hab with ⟨L, hLB, rfl⟩
  have hL4 : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := (hB L hLB).1
  have hpL : p ∉ L := (hB L hLB).2.1
  have hL_two : 2 ≤ (V.filter (fun q => q ∈ L ∧ line[ℝ, p, q] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card :=
    (hB L hLB).2.2
  have hmem_iff : ∀ q ∈ V', (φ q).2 = (ψ L).1 * (φ q).1 + (ψ L).2 ↔ q ∈ L := by
    intro q hq
    rw [hgraph_iff q hq (ψ L).1 (ψ L).2, ← hψ_spec L hLB q]
  constructor
  · have h1 : (V'.filter (fun q => (φ q).2 = (ψ L).1 * (φ q).1 + (ψ L).2)).card = 4 := by
      have heq : V'.filter (fun q => (φ q).2 = (ψ L).1 * (φ q).1 + (ψ L).2) =
          V.filter (fun q => q ∈ L) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase, V']
        constructor
        · rintro ⟨⟨hqp, hqV⟩, hqφ⟩
          exact ⟨hqV, (hmem_iff q (Finset.mem_erase.mpr ⟨hqp, hqV⟩)).mp hqφ⟩
        · rintro ⟨hqV, hqL⟩
          have hqp : q ≠ p := fun h => hpL (h ▸ hqL)
          exact ⟨⟨hqp, hqV⟩, (hmem_iff q (Finset.mem_erase.mpr ⟨hqp, hqV⟩)).mpr hqL⟩
      rw [heq, ← ncard_inter_eq_filter_card]
      exact hL4.2
    exact (card_image_filter_eq V' φ hφ_inj _).trans h1
  · refine hL_two.trans ?_
    refine Finset.card_le_card_of_injOn φ (fun q hq => ?_) (hφ_inj.mono ?_)
    · rcases Finset.mem_filter.mp hq with ⟨hqV, hqL, hpq4⟩
      have hqp : q ≠ p := fun h => hpL (h ▸ hqL)
      have hqV' : q ∈ V' := Finset.mem_erase.mpr ⟨hqp, hqV⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ hqV', (hmem_iff q hqV').mpr hqL, ?_⟩
      exact (congrArg Finset.card (by ext u; simp)).trans (hvert3 q hqV' hpq4)
    · intro q hq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hq) with ⟨hqV, hqL, _⟩
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ hqL), hqV⟩)
