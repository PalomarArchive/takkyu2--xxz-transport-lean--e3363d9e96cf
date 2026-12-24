module

public import XXZ.Dressing

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

namespace Atom

variable {m k t q : ℕ} {O : Oracle m} {u : Atom m} {lam c : ℝ} {us : List (Atom m)}

def scaleBy (c : ℝ) (u : Atom m) : Atom m :=
  {u with coeff := fun a => c * u.coeff a, bound := |c| * u.bound,
          nonneg := mul_nonneg (abs_nonneg _) u.nonneg}

def rev (u : Atom m) : Atom m := ⟨u.toStamp.rev,u.coeff,u.bound,u.nonneg⟩

def reflect (c : ℝ) (us : List (Atom m)) :=
  (us.map (scaleBy (1/2))) ++ (us.map fun u => u.rev.scaleBy (c/2))

def project (c : ℝ) (A : Op m) := (1/2:ℝ) • A + (c/2) • Aᵀ

theorem scaleBy_op (c : ℝ) (u : Atom m) (a : Fields m) :
    op a (u.scaleBy c) = c • op a u := by
  unfold op scaleBy
  simp only [smul_smul]

theorem rev_op (u : Atom m) (a : Fields m) : op a u.rev = (op a u)ᵀ := by
  simp only [op,transpose_smul,Tile.mat_transpose,rev,Stamp.rev]

theorem value_scaleBy (c : ℝ) (us : List (Atom m)) (a : Fields m) :
    value (us.map (scaleBy c)) a = c • value us a := by
  induction us <;> simp_all [value_cons,scaleBy_op,smul_add]

theorem value_rev (us : List (Atom m)) (a : Fields m) :
    value (us.map rev) a = (value us a)ᵀ := by
  induction us <;> simp_all [value_cons,rev_op,transpose_add]

theorem value_reflect (c : ℝ) (us : List (Atom m)) (a : Fields m) :
    value (reflect c us) a = project c (value us a) := by
  rw [reflect,value_append,value_scaleBy,project,
    show (fun u : Atom m => u.rev.scaleBy (c/2)) = (scaleBy (c/2)) ∘ rev by rfl,
    ← List.map_map,value_scaleBy,value_rev]

theorem project_sym (A : Op m) : (project 1 A)ᵀ = project 1 A := by
  simp only [project,transpose_add,transpose_smul,transpose_transpose,add_comm]

theorem project_skew (A : Op m) : (project (-1) A)ᵀ = -project (-1) A := by
  simp only [project,transpose_add,transpose_smul,transpose_transpose,transpose_neg,neg_div,neg_smul,neg_add,neg_neg]
  abel

theorem project_fix {A : Op m} (he : Aᵀ = A) : project 1 A = A := by
  rw [project,he,← add_smul,show (1:ℝ)/2+1/2=1 by norm_num,one_smul]

theorem project_add (c : ℝ) (A B : Op m) : project c (A+B) = project c A + project c B := by
  rw [project,project,project,transpose_add,smul_add,smul_add]
  abel

theorem project_liouv {A D V : Op m} (hD : Dᵀ = D) (he : liouv A D = -V) :
    liouv (project (-1) A) D = -project 1 V := by
  have ht : liouv Aᵀ D = Vᵀ := by
    have hh := congrArg Matrix.transpose he
    rw [liouv,transpose_sub,transpose_mul,transpose_mul,hD,transpose_neg] at hh
    unfold liouv
    exact neg_injective (by rw [neg_sub]; exact hh)
  rw [project,project,add_liouv,smul_liouv,smul_liouv,he,ht,neg_div,neg_smul,smul_neg,neg_add]

theorem Good.rev (h : u.Good lam) : u.rev.Good lam :=
  ⟨h.fits,h.neutral.rev,h.size⟩

theorem Good.scaleBy (h : u.Good lam) (c : ℝ) : (u.scaleBy c).Good lam :=
  ⟨h.fits,h.neutral,h.size.scale c⟩

theorem Accurate.rev (h : u.Accurate lam O) : u.rev.Accurate lam O :=
  fun a ha => (h a ha).rev

theorem Accurate.scaleBy (h : u.Accurate lam O) (c : ℝ) : (u.scaleBy c).Accurate lam O :=
  fun a ha => h a (mul_ne_zero_iff.mp ha).2

theorem Source.rev (h : u.Source lam k O t q) : u.rev.Source lam k O t q := by
  refine ⟨h.fits,h.neutral.rev,h.size,h.credit,?_⟩
  intro a ha
  obtain ⟨xs,hx,hs⟩ := h.inputs a ha
  exact ⟨_,hx.rev,by simpa using hs⟩

theorem Source.scaleBy (h : u.Source lam k O t q) (c : ℝ) : (u.scaleBy c).Source lam k O t q :=
  ⟨h.fits,h.neutral,h.size.scale c,h.credit,fun a ha => h.inputs a (mul_ne_zero_iff.mp ha).2⟩

theorem reflect_rec {P : Atom m → Prop} (h : ∀ v ∈ us, P v)
    (hr : ∀ v, P v → P v.rev) (hc : ∀ c v, P v → P (v.scaleBy c)) :
    ∀ v ∈ reflect c us, P v := by
  intro v hv
  rcases List.mem_append.mp hv with hv|hv <;> obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  · exact hc _ _ (h _ hw)
  exact hc _ _ (hr _ (h _ hw))

theorem source_reflect (h : ∀ v ∈ us, v.Source lam k O t q) :
    ∀ v ∈ reflect c us, v.Source lam k O t q :=
  reflect_rec h (fun _ hv => hv.rev) (fun d _ hv => hv.scaleBy d)

theorem scaleBy_point (u : Atom m) (c lam s : ℝ) (i : ℕ) :
    (u.scaleBy c).point lam s i = |c| * u.point lam s i := by
  have he : (u.scaleBy c).weigh lam s = |c| * u.weigh lam s := by
    simp only [weigh,scaleBy]
    ring
  rw [point,point,he,mul_ite,mul_zero]
  rfl

theorem rev_point (u : Atom m) (lam s : ℝ) (i : ℕ) :
    u.rev.point lam s i = u.point lam s i := rfl

theorem reflect_point (hc : |c| = 1) (us : List (Atom m)) (lam s : ℝ) (i : ℕ) :
    collect (reflect c us) (point lam s i) = collect us (point lam s i) := by
  rw [reflect,collect_append,collect_map,collect_map]
  simp only [scaleBy_point,rev_point,abs_div,abs_one,hc,mul_collect]
  norm_num
  ring

end Atom

end XXZ
