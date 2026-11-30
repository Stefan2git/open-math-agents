import FormalConjectures.ErdosProblems.«942»
import Mathlib

/-! # Powerful numbers in half-open square intervals

For all N and t ≥ 1, at most 6N/t³ of the indices n < N have at least 2t² powerful
numbers in [n²,(n+1)²). Consequently, the indices with h(n) at least f(n) have
natural density zero for every real threshold f tending to infinity. The uniform
polylogarithmic upper bound in Erdős problem 942 remains open.

The finite counting proof groups representations a²b³ by dyadic ranges of b.
The formalization uses the project's Nat.Powerful predicate, including its
convention at zero. Replay in the pinned google-deepmind/formal-conjectures
checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with lake env lean.
-/

namespace Power942

theorem next_square_factor {a B n : ℕ} (hB : 1 ≤ B) (hlo : n ^ 2 ≤ a ^ 2 * B) :
    (n + 1) ^ 2 ≤ (a + 1) ^ 2 * B := by
  have hz : a ^ 2 * B ≤ (a * B) ^ 2 := by
    calc
      a ^ 2 * B ≤ a ^ 2 * B * B := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  have hna : n ≤ a * B := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (hlo.trans hz)
  nlinarith only [hlo, hna, hB]

theorem square_factor_unique {a d B n : ℕ} (hB : 1 ≤ B)
    (hal : n ^ 2 ≤ a ^ 2 * B) (hau : a ^ 2 * B < (n + 1) ^ 2)
    (hdl : n ^ 2 ≤ d ^ 2 * B) (hdu : d ^ 2 * B < (n + 1) ^ 2) : a = d := by
  wlog h : a ≤ d generalizing a d
  · exact (this hdl hdu hal hau (by omega)).symm
  by_contra hh
  have had : a + 1 ≤ d := by omega
  have hsq : (a + 1) ^ 2 * B ≤ d ^ 2 * B :=
    Nat.mul_le_mul_right B (Nat.pow_le_pow_left had 2)
  exact (not_lt_of_ge ((next_square_factor hB hal).trans hsq)) hdu

end Power942

namespace Power942

theorem powerful_rep_pos {m : ℕ} (hm : 0 < m) (hf : Nat.Powerful m) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ a ^ 2 * b ^ 3 = m := by
  obtain ⟨b, u, hb, hu, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos hm
  have hsub : b.primeFactors ⊆ u.primeFactors := by
    intro p hpb
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hpb
    apply (Nat.mem_primeFactors_of_ne_zero hu.ne').mpr
    refine ⟨hpp, ?_⟩
    by_contra hpu
    have hpm : p ∣ m := he ▸ dvd_mul_of_dvd_right hd _
    have hp2 := hf p ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hpp, hpm⟩)
    rw [← he] at hp2
    have hcop : (p ^ 2).Coprime (u ^ 2) := ((hpp.coprime_iff_not_dvd.mpr hpu).pow_left 2).pow_right 2
    have hbad : p ^ 2 ∣ b := hcop.dvd_of_dvd_mul_left hp2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf p hpp) (by simpa [pow_two] using hbad)
  have hbu : b ∣ u := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact (Nat.prod_primeFactors_dvd_iff hu.ne').mpr hsub
  obtain ⟨a, ha⟩ := hbu
  have hapos : 0 < a := by
    by_contra hh
    have hzero : a = 0 := by omega
    simp [hzero] at ha
    omega
  exact ⟨a, b, hapos, hb, hsf, by rw [← he, ha]; ring⟩

def Good (m : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.2 ∧ (0 < m → 0 < p.1) ∧ p.1 ^ 2 * p.2 ^ 3 = m

theorem exists_good {m : ℕ} (hf : Nat.Powerful m) : ∃ p, Good m p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨(0, 1), by simp [Good]⟩
  · obtain ⟨a,b,ha,hb,_,he⟩ := powerful_rep_pos hm hf
    exact ⟨(a,b), hb, fun _ => ha, he⟩

noncomputable def rep (m : ℕ) : ℕ × ℕ := by
  classical
  exact if hf : Nat.Powerful m then Classical.choose (exists_good hf) else (0,1)

theorem rep_good {m : ℕ} (hf : Nat.Powerful m) : Good m (rep m) := by
  classical
  simpa [rep, hf] using Classical.choose_spec (exists_good hf)

end Power942

namespace Power942

def largePairs (N t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    fun p => t ^ 2 ≤ p.2 ∧ p.1 ^ 2 * p.2 ^ 3 < N ^ 2

def shellBox (N t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (N / t ^ 3)) ×ˢ (Finset.Ico (t ^ 2) ((2 * t) ^ 2))

theorem largePairs_cover (N t : ℕ) (ht : 0 < t) :
    largePairs N t ⊆ shellBox N t ∪ largePairs N (2 * t) := by
  rintro ⟨a, b⟩ hp
  simp only [largePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨ha, hb⟩, hbt, hab⟩
  apply Finset.mem_union.mpr
  by_cases hd : (2 * t) ^ 2 ≤ b
  · right
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ha, Finset.mem_Icc.mpr hb⟩, hd, hab⟩
  · left
    have hsq : (a * t ^ 3) ^ 2 ≤ N ^ 2 := calc
      _ = a ^ 2 * (t ^ 2) ^ 3 := by ring
      _ ≤ a ^ 2 * b ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbt 3)
      _ ≤ N ^ 2 := hab.le
    have haN := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨ha.1, (Nat.le_div_iff_mul_le (by positivity)).mpr haN⟩,
      Finset.mem_Ico.mpr ⟨hbt, Nat.lt_of_not_ge hd⟩⟩

theorem shell_bound (N t : ℕ) : t * (shellBox N t).card ≤ 3 * N := by
  have hr : (2*t)^2 = t^2 + 3*t^2 := by ring
  have hc : (shellBox N t).card = (N / t ^ 3) * (3 * t ^ 2) := by
    simp [shellBox, hr]
  rw [hc]
  calc
    t * (N / t ^ 3 * (3 * t ^ 2)) = 3 * (N / t ^ 3 * t ^ 3) := by ring
    _ ≤ 3 * N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self N _)

theorem largePairs_bound (N t : ℕ) (ht : 0 < t) :
    t * (largePairs N t).card ≤ 6 * N := by
  by_cases h : N < t
  · have he : largePairs N t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hp
      simp only [largePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have h1 := hp.1.2.2
      have h2 := hp.2.1
      have h3 : t ≤ t ^ 2 := by nlinarith [Nat.zero_le (t - 1)]
      omega
    simp [he]
  · have hr := largePairs_bound N (2 * t) (by omega)
    have hs := shell_bound N t
    have hcover := (Finset.card_le_card (largePairs_cover N t ht)).trans
      (Finset.card_union_le (shellBox N t) (largePairs N (2 * t)))
    have hm := Nat.mul_le_mul_left t hcover
    nlinarith only [hr, hs, hm]
termination_by N + 1 - t
decreasing_by omega

end Power942

namespace Power942

open Erdos942

def window (n : ℕ) : Finset ℕ :=
  (Finset.Ico (n^2) ((n+1)^2)).filter Nat.Powerful

noncomputable def smallWindow (n t : ℕ) : Finset ℕ :=
  (window n).filter (fun m => (rep m).2 < t^2)

noncomputable def largeWindow (n t : ℕ) : Finset ℕ :=
  (window n).filter (fun m => ¬ (rep m).2 < t^2)

def heavy (N t : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => 2 * t^2 ≤ erdos_942.h n)

theorem mem_window {m n : ℕ} : m ∈ window n ↔
    (n^2 ≤ m ∧ m < (n+1)^2) ∧ Nat.Powerful m := by
  simp [window]

theorem window_index_unique {m i j : ℕ} (hi : m ∈ window i) (hj : m ∈ window j) : i = j := by
  obtain ⟨⟨hil, hiu⟩, _⟩ := mem_window.mp hi
  obtain ⟨⟨hjl, hju⟩, _⟩ := mem_window.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2)) (hjl.trans_lt hiu))
  · exact h
  · exact False.elim ((not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2)) (hil.trans_lt hju))

theorem smallWindow_bound (n t : ℕ) : (smallWindow n t).card ≤ t ^ 2 := by
  apply le_trans ?_ (Finset.card_range (t ^ 2)).le
  apply Finset.card_le_card_of_injOn (fun m => (rep m).2)
  · intro m hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  · intro x hx y hy hk
    obtain ⟨⟨hxlo,hxhi⟩, hpx⟩ := mem_window.mp (Finset.mem_filter.mp hx).1
    obtain ⟨⟨hylo,hyhi⟩, hpy⟩ := mem_window.mp (Finset.mem_filter.mp hy).1
    have gx := rep_good hpx
    have gy := rep_good hpy
    have ex := gx.2.2
    have ey := gy.2.2
    change (rep x).2 = (rep y).2 at hk
    rw [← hk] at ey
    have pos : 1 ≤ (rep x).2 ^ 3 := Nat.succ_le_of_lt (pow_pos gx.1 _)
    have ha := square_factor_unique pos (hxlo.trans_eq ex.symm) (ex.trans_lt hxhi) (hylo.trans_eq ey.symm) (ey.trans_lt hyhi)
    exact ex.symm.trans (by rwa [ha])

theorem heavy_contribution {n t : ℕ} (hn : 2 * t ^ 2 ≤ erdos_942.h n) :
    t ^ 2 ≤ (largeWindow n t).card := by
  have hc : (smallWindow n t).card + (largeWindow n t).card = erdos_942.h n :=
    Finset.card_filter_add_card_filter_not (s := window n) _
  have hs := smallWindow_bound n t
  omega

theorem rep_mem_largePairs {N n t m : ℕ} (hn : n < N) (hpos : 0 < n)
    (hm : m ∈ largeWindow n t) : rep m ∈ largePairs N t := by
  obtain ⟨hw, hk⟩ := Finset.mem_filter.mp hm
  obtain ⟨⟨hl, hh⟩, hf⟩ := mem_window.mp hw
  have g := rep_good hf
  have ha := g.2.1 ((pow_pos hpos 2).trans_le hl)
  have hb := g.1
  have he := g.2.2
  have hmN := hh.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt hn) 2)
  have hu : (rep m).1 ^ 2 * (rep m).2 ^ 3 ≤ N^2 := he.le.trans hmN.le
  have ha2 : (rep m).1 ^ 2 ≤ N^2 :=
    (Nat.le_mul_of_pos_right _ (pow_pos hb 3)).trans hu
  have hb2 : (rep m).2 ^ 2 ≤ N^2 := calc
    _ ≤ (rep m).2 ^ 3 := Nat.pow_le_pow_right hb (by decide)
    _ ≤ (rep m).1 ^ 2 * (rep m).2 ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos ha 2)
    _ ≤ N^2 := hu
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ?_⟩, Finset.mem_Icc.mpr ⟨hb, ?_⟩⟩,
    Nat.le_of_not_gt hk, he.trans_lt hmN⟩
  · exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le N) ha2
  · exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le N) hb2

theorem frequency_bound (N t : ℕ) (ht : 0 < t) : t^3 * (heavy N t).card ≤ 6 * N := by
  have disj : ((heavy N t : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun n => largeWindow n t) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro m hi hj
    exact hij (window_index_unique (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1)
  have inj : ((heavy N t).biUnion (fun n => largeWindow n t)).card ≤ (largePairs N t).card := by
    apply Finset.card_le_card_of_injOn rep
    · intro m hm
      obtain ⟨n, hn, hw⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨hr, hsize⟩ := Finset.mem_filter.mp hn
      have hnpos : 0 < n := by
        by_contra h
        have hz : n = 0 := by omega
        have h0 : erdos_942.h 0 ≤ 1 := calc
          _ ≤ (Finset.Ico (0^2 : ℕ) ((0+1)^2)).card := Finset.card_filter_le ..
          _ = 1 := by norm_num
        rw [hz] at hsize
        have ht2 : 0 < t ^ 2 := pow_pos ht _
        omega
      exact rep_mem_largePairs (Finset.mem_range.mp hr) hnpos hw
    · intro x hx y hy he
      obtain ⟨_, _, hwx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨_, _, hwy⟩ := Finset.mem_biUnion.mp hy
      have gx := (rep_good (mem_window.mp (Finset.mem_filter.mp hwx).1).2).2.2
      have gy := (rep_good (mem_window.mp (Finset.mem_filter.mp hwy).1).2).2.2
      rw [he] at gx
      exact gx.symm.trans gy
  have counting : (heavy N t).card * t^2 ≤ (largePairs N t).card := calc
    _ = ∑ _n ∈ heavy N t, t^2 := by simp
    _ ≤ ∑ n ∈ heavy N t, (largeWindow n t).card :=
      Finset.sum_le_sum (fun n hn => heavy_contribution (Finset.mem_filter.mp hn).2)
    _ = _ := (Finset.card_biUnion disj).symm
    _ ≤ _ := inj
  calc
    _ = t * ((heavy N t).card * t^2) := by ring
    _ ≤ t * (largePairs N t).card := Nat.mul_le_mul_left _ counting
    _ ≤ 6*N := largePairs_bound N t ht

end Power942

namespace Power942

open Erdos942 Filter Topology

theorem exceptional_density_zero {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    {n : ℕ | f n ≤ (erdos_942.h n : ℝ)}.HasDensity 0 := by
  classical
  let S : Set ℕ := {n | f n ≤ (erdos_942.h n : ℝ)}
  let hits (N : ℕ) := (Finset.range N).filter (fun n => f n ≤ (erdos_942.h n : ℝ))
  have partial_eq (N : ℕ) : S.partialDensity Set.univ N = ((hits N).card : ℝ) / N := by
    have hnum : S ∩ Set.Iio N = (↑(hits N) : Set ℕ) := by
      ext n
      simp [S, hits, and_comm]
    have hden : Set.Iio N = (↑(Finset.range N) : Set ℕ) := by ext n; simp
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    rw [hnum, hden, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  change Tendsto (fun N => S.partialDensity Set.univ N) atTop (𝓝 0)
  simp only [partial_eq]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t, hlarge⟩ := exists_nat_gt (12 / ε : ℝ)
  have ht' : (0:ℝ) < t := (by positivity : (0:ℝ) < 12 / ε).trans hlarge
  have ht : 0 < t := by exact_mod_cast ht'
  have ht3 := pow_pos ht' 3
  have hc : (6:ℝ) / (t:ℝ)^3 < ε/2 := by
    have h1 : 12 < (t:ℝ)*ε := (div_lt_iff₀ hε).mp hlarge
    have h2 : (t:ℝ) ≤ (t:ℝ)^3 := by
      exact_mod_cast (show t ≤ t^3 from by simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 3))
    have h3 := mul_le_mul_of_nonneg_right h2 hε.le
    apply (div_lt_iff₀ ht3).mpr
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop (2*(t:ℝ)^2)))
  have hprefix := (tendsto_const_div_atTop_nhds_zero_nat (M:ℝ)).eventually_lt_const
    (show 0 < ε/2 by positivity)
  filter_upwards [hprefix, eventually_gt_atTop 0] with N hpre hN
  have cover : hits N ⊆ Finset.range M ∪ heavy N t := by
    intro n hn
    obtain ⟨hr, hx⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    by_cases h : n < M
    · exact Or.inl (Finset.mem_range.mpr h)
    · have hle := (hM n (Nat.le_of_not_gt h)).trans hx
      exact Or.inr (Finset.mem_filter.mpr ⟨hr, by exact_mod_cast hle⟩)
  have hcard' := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  rw [Finset.card_range] at hcard'
  have hcard : ((hits N).card : ℝ) ≤ (M:ℝ) + (heavy N t).card := by exact_mod_cast hcard'
  have hbound : (t:ℝ)^3 * ((heavy N t).card:ℝ) ≤ 6*(N:ℝ) := by
    exact_mod_cast frequency_bound N t ht
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hratio : ((heavy N t).card : ℝ)/(N:ℝ) ≤ 6/(t:ℝ)^3 :=
    (div_le_div_iff₀ hN' ht3).mpr (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((M:ℝ) + (heavy N t).card)/N := div_le_div_of_nonneg_right hcard hN'.le
    _ = (M:ℝ)/N + ((heavy N t).card:ℝ)/N := add_div .. 
    _ < ε := by linarith

theorem exceptional_log_density_zero :
    {n : ℕ | Real.log (n:ℝ) ≤ (erdos_942.h n : ℝ)}.HasDensity 0 :=
  exceptional_density_zero (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end Power942

#print axioms Power942.square_factor_unique
#print axioms Power942.powerful_rep_pos
#print axioms Power942.largePairs_bound
#print axioms Power942.frequency_bound
#print axioms Power942.exceptional_density_zero
#print axioms Power942.exceptional_log_density_zero
