module

public import XXZ.Cutoff

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

def qOne (d x y : ℝ) := -(safeInv d x * safeInv d y)
def qCorner (d x y z v : ℝ) := qOne d (y+z-x) v
def qPair (d x y z : ℝ) :=
  safeInv d (y+z-x) * safeInv d x * (safeInv d y + safeInv d z)

theorem safeInv_ne {d x : ℝ} (h : 1/2 ≤ d * |x|) : x ≠ 0 := by
  rintro rfl
  norm_num at h

theorem first_diff {d x y : ℝ} (hd : 0 < d) (hx : 1/2 ≤ d * |x|) (hy : 1/2 ≤ d * |y|) :
    safeInv d y - safeInv d x = (y-x)*qOne d x y := by
  rw [qOne,safeInv_eq hd hx,safeInv_eq hd hy]
  have hx' := safeInv_ne hx
  have hy' := safeInv_ne hy
  field_simp
  ring

/-- Local expansion of a mixed inverse difference. A diagonal term reaching
both new endpoints is paid once. Otherwise two increments are needed. -/
theorem second_diff {d x y z v : ℝ} (hd : 0 < d)
    (hx : 1/2 ≤ d * |x|) (hy : 1/2 ≤ d * |y|) (hz : 1/2 ≤ d * |z|)
    (hv : 1/2 ≤ d * |v|) (hu : 1/2 ≤ d * |y+z-x|) :
    safeInv d v - safeInv d y - safeInv d z + safeInv d x =
      (v-y-z+x)*qCorner d x y z v + (y-x)*(z-x)*qPair d x y z := by
  have he := first_diff hd hu hv
  rw [show v-y-z+x = v-(y+z-x) by ring,qCorner,← he,qPair,
    safeInv_eq hd hx,safeInv_eq hd hy,safeInv_eq hd hz,safeInv_eq hd hu]
  have hx' := safeInv_ne hx
  have hy' := safeInv_ne hy
  have hz' := safeInv_ne hz
  have hu' := safeInv_ne hu
  field_simp
  ring

variable {m : ℕ} {I : Span} {d : ℝ} {x y z v : Scalar m}

theorem Regular.qOne (hx : Regular I 2 x) (hy : Regular I 2 y) (hd : 0 ≤ d) :
    Sized I d (128*d^2) (fun a => XXZ.qOne d (x a) (y a)) :=
  ((hx.inv hd (by norm_num)).mul (hy.inv hd (by norm_num))).neg.mono hd
    (by apply le_of_eq; ring)

theorem Regular.qCorner (hx : Regular I 2 x) (hy : Regular I 2 y) (hz : Regular I 2 z)
    (hv : Regular I 2 v) (hd : 0 ≤ d) :
    Sized I d (384*d^2) (fun a => XXZ.qCorner d (x a) (y a) (z a) (v a)) := by
  have hu := ((hy.add hz).sub hx).inv hd (by norm_num)
  exact (hu.mul (hv.inv hd (by norm_num))).neg.mono hd (by apply le_of_eq; ring)

theorem Regular.qPair (hx : Regular I 2 x) (hy : Regular I 2 y) (hz : Regular I 2 z)
    (hd : 0 ≤ d) :
    Sized I d (12288*d^3) (fun a => XXZ.qPair d (x a) (y a) (z a)) := by
  have hu := ((hy.add hz).sub hx).inv hd (by norm_num)
  have h := (hu.mul (hx.inv hd (by norm_num))).mul
    ((hy.inv hd (by norm_num)).add (hz.inv hd (by norm_num)))
  exact h.mono hd (by apply le_of_eq; ring)

def NearGap (d base u : ℝ) := d * |u-base| ≤ 1/10

namespace NearGap
variable {b u w t r : ℝ}

theorem safe (h : NearGap d b u) (hd : 0 ≤ d) (ha : switch d b ≠ 0) :
    1/2 ≤ d * |u| := by
  have he' := mul_le_mul_of_nonneg_left (abs_add_le (b-u) u) hd
  rw [sub_add_cancel,abs_sub_comm b u] at he'
  unfold NearGap at h
  linarith only [he',h,switch_high hd ha]

theorem middle (hu : NearGap d b u) (hw : NearGap d b w) (ht : NearGap d b t)
    (hd : 0 ≤ d) (ha : switch d b ≠ 0) :
    1/2 ≤ d * |u+w-t| := by
  have h₁ : |b| ≤ |u+w-t| + |u-b| + |w-b| + |t-b| := by
    calc
      _ = |u+w-t-(u-b)-(w-b)+(t-b)| := by ring_nf
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        apply add_le_add_left
        apply (abs_sub _ _).trans
        exact add_le_add_left (abs_sub _ _) _
  unfold NearGap at hu hw ht
  linarith only [hu,hw,ht,mul_le_mul_of_nonneg_left h₁ hd,switch_high hd ha]

theorem first (hu : NearGap d b u) (hw : NearGap d b w) (hd : 0 < d) :
    switch d b * (safeInv d w - safeInv d u) =
      switch d b * ((w-u)*qOne d u w) := by
  by_cases ha : switch d b = 0
  · simp [ha]
  rw [first_diff hd (hu.safe hd.le ha) (hw.safe hd.le ha)]

theorem second (hu : NearGap d b u) (hw : NearGap d b w) (ht : NearGap d b t)
    (hr : NearGap d b r) (hd : 0 < d) :
    switch d b * (safeInv d r - safeInv d w - safeInv d t + safeInv d u) =
      switch d b * ((r-w-t+u)*qCorner d u w t r + (w-u)*(t-u)*qPair d u w t) := by
  by_cases ha : switch d b = 0
  · simp [ha]
  rw [second_diff hd (hu.safe hd.le ha) (hw.safe hd.le ha) (ht.safe hd.le ha)
    (hr.safe hd.le ha) (middle hw ht hu hd.le ha)]

end NearGap

end XXZ
