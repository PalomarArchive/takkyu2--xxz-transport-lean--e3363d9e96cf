module

public import XXZ.Perturbations

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

variable {m k : ℕ} {lam : ℝ} {I J : Span}

theorem Span.cross_endpoint (ht : I.touches J) (hm : J.right < m)
    (hb : ¬ (I.padded m k).covers J) :
    k+1 ≤ J.width ∧ (I.left ∈ J.points ∨ I.right ∈ J.points) := by
  obtain ⟨i,hi,hj⟩ := ht
  simp only [Span.mem_points] at hi hj
  rw [padded,around_iff] at hb
  simp only [Span.width,Span.mem_points]
  omega

namespace Atom

variable {x y : Tile} {s t : Config m} {us : List (Atom m)} {u : Atom m}

theorem Kept.long_weight (h : u.Kept lam k) (hl : 0 ≤ lam)
    (hw : radius k + 1 ≤ u.tile.seg.width) :
    gain lam k * u.bound ≤ u.weigh lam (reserve k) := by
  apply le_trans _ (h.weighted hl (reserve_pos _).le)
  apply mul_le_mul_of_nonneg_right _ u.nonneg
  apply exp_le_exp.mpr
  have hb : (radius k:ℝ) + 1 ≤ u.tile.seg.width := by exact_mod_cast hw
  have he : wave k ≤ 28*(u.tile.seg.width:ℝ) := by linarith [radius_lower k]
  have hp := mul_nonneg hl (zero_le_one.trans (wave_one u.rank))
  linarith only [mul_le_mul_of_nonneg_left he hl,hp]

theorem Kept.far_term (h : u.Kept lam k) (hl : 0 ≤ lam) (hx : x.Acts s t)
    (hi : J.covers (x.seg.padded m (radius k))) (a : Fields m) :
    gain lam k * |adjust J s t a u - adjust (x.seg.padded m (radius k)) s t a u| ≤
      point lam (reserve k) x.seg.left u + point lam (reserve k) x.seg.right u := by
  have h₁ := point_nonneg lam (reserve k) x.seg.left u
  have h₂ := point_nonneg lam (reserve k) x.seg.right u
  have hn := add_nonneg h₁ h₂
  by_cases hb : (x.seg.padded m (radius k)).covers u.tile.seg
  · rwa [adjust,adjust,ite_eq_left hb,ite_eq_left (hi.trans hb),sub_self,abs_zero,mul_zero]
  rw [adjust,adjust,ite_eq_right hb,sub_zero]
  split
  · by_cases he : u.tile.effect s t = 0
    · rwa [shift,he,mul_zero,abs_zero,mul_zero]
    obtain ⟨hw,hp⟩ := Span.cross_endpoint (hx.touches he) h.fits hb
    refine le_trans (b := u.weigh lam (reserve k)) ?_ ?_
    · apply le_trans _ (h.long_weight hl hw)
      apply mul_le_mul_of_nonneg_left _ (gain_pos _ _).le
      rw [shift,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Tile.effect_le _ _ _)).trans (h.size.size a)
    rcases hp with hp|hp
    · rwa [point,ite_eq_left hp,le_add_iff_nonneg_right]
    rw [point,point,ite_eq_left hp,le_add_iff_nonneg_left]
    exact h₁
  rwa [abs_zero,mul_zero]

/-- Bounds the diagonal change under an arbitrary interval enlargement, taking
the two endpoint sums before any maximum over position or volume. -/
theorem Stock.far (h : Stock lam k us) (hl : 64 ≤ lam) (hx : x.Acts s t)
    (hi : J.covers (x.seg.padded m (radius k))) (a : Fields m) :
    NearGap (gain lam k) (localGap us (x.seg.padded m (radius k)) s t a)
      (localGap us J s t a) := by
  let I := x.seg.padded m (radius k)
  have hp := gain_pos lam k
  unfold NearGap
  change gain lam k * |(fieldGap s t a + Atom.correction us J s t a) -
    (fieldGap s t a + Atom.correction us I s t a)| ≤ _
  rw [add_sub_add_left_eq_sub,Atom.correction,Atom.correction,← collect_sub,← abs_of_pos hp,
    ← abs_mul,← mul_collect]
  refine le_trans (b := collect us fun u => point lam (reserve k) x.seg.left u +
      point lam (reserve k) x.seg.right u) ?_ ?_
  · apply abs_collect_le
    intro u hu
    rw [abs_mul,abs_of_pos hp]
    exact (h.valid _ hu).far_term (by linarith) hx hi a
  rw [collect_add]
  linarith only [h.small x.seg.left,h.small x.seg.right,exp_small hl]

theorem Stock.near (h : Stock lam k us) (hl : 64 ≤ lam) (hx : x.Beneath y)
    (he : y.seg = x.seg.padded m (radius k)) (hy : y.Acts s t) (a : Fields m) (i j : ℕ) :
    NearGap (gain lam k) (profile us y.seg s t a 0 0) (profile us y.seg s t a i j) := by
  rw [profile_zero,profile_eq,he]
  exact h.far hl (hx.acts hy) (Span.around_covers _ _ _) _

theorem Stock.full_gap (hm : y.fits m) (h : Stock lam k us) (hl : 64 ≤ lam) (hx : x.Beneath y)
    (he : y.seg = x.seg.padded m (radius k)) (hy : y.Acts s t) (a : Fields m) :
    NearGap (gain lam k) (testGap us y a) (gap us s t a) := by
  let J := y.seg.around m m
  have hi : J.covers (x.seg.padded m (radius k)) := by rw [← he]; exact y.seg.around_covers m m
  have ha := h.far hl (hx.acts hy) hi a
  rw [← he,testGap_apply hy] at ha
  have hb : localGap us J s t a = gap us s t a := by
    unfold localGap gap
    congr 1
    apply collect_congr
    intro u hu
    have hf := (h.valid u hu).fits
    have hg : J.covers u.tile.seg := by
      unfold J
      rw [Span.around_iff]
      unfold Tile.fits at hf hm
      have := y.seg.proper
      omega
    exact ite_eq_left hg
  rwa [hb] at ha

end Atom

end XXZ
