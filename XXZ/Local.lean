module

public import XXZ.Model

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


variable {L : ℕ} {S T : Set ℕ} {A B : Op L}

/-- Predicate asserting that an operator acts trivially (as the identity tensor
factor) outside the site set `S`. -/
def flipSites (z : Config L) : Equiv.Perm (Config L) :=
  Function.Involutive.toPerm (fun s i => z i ^^ s i) (by
    intro s
    funext i
    simp)

@[simp] theorem flipSites_apply (z s : Config L) (i : Fin L) :
    flipSites z s i = (z i ^^ s i) := rfl

structure Local (S : Set ℕ) (A : Op L) : Prop where
  off : ∀ s t, A s t ≠ 0 → ∀ i : Fin L, i.val ∉ S → s i = t i
  flip : ∀ z : Config L, (∀ i : Fin L, i.val ∈ S → z i = false) →
    ∀ s t, A (flipSites z s) (flipSites z t) = A s t

theorem Local.mono (hA : Local S A) (h : S ⊆ T) : Local T A :=
  ⟨fun s t ha i hi => hA.off s t ha i (mt (@h i.val) hi),
   fun z hz => hA.flip z (fun i hi => hz i (h hi))⟩

theorem local_zero : Local S (0 : Op L) :=
  ⟨by simp, by simp⟩

theorem local_one : Local S (1 : Op L) := by
  constructor
  · intro s t h
    have : s = t := by simpa [Matrix.one_apply] using h
    subst t
    simp
  · intros
    simp [Matrix.one_apply]

theorem Local.add (hA : Local S A) (hB : Local S B) : Local S (A+B) := by
  constructor
  · intro s t h
    by_cases e : A s t = 0
    · exact hB.off s t (by simpa [e] using h)
    · exact hA.off s t e
  · intro z hz s t
    simp [hA.flip z hz, hB.flip z hz]

theorem Local.smul (hA : Local S A) (r : ℝ) : Local S (r • A) := by
  constructor
  · intro s t h
    exact hA.off s t (fun e => h (by simp [e]))
  · intro z hz s t
    simp [hA.flip z hz]

theorem Local.neg (hA : Local S A) : Local S (-A) := by
  simpa using hA.smul (-1)

theorem Local.sub (hA : Local S A) (hB : Local S B) : Local S (A-B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem Local.mul (hA : Local S A) (hB : Local S B) : Local S (A*B) := by
  constructor
  · intro s t h i hi
    contrapose! h
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun u _ => by
      by_contra e
      have hm := mul_ne_zero_iff.mp e
      exact h ((hA.off _ _ hm.1 i hi).trans (hB.off _ _ hm.2 i hi))
  · intro z hz s t
    rw [Matrix.mul_apply, ← Equiv.sum_comp (flipSites z), Matrix.mul_apply]
    simp only [hA.flip z hz, hB.flip z hz]

theorem Local.comm (hA : Local S A) (hB : Local S B) : Local S (liouv A B) :=
  (hA.mul hB).sub (hB.mul hA)

theorem Local.transpose (hA : Local S A) : Local S Aᵀ :=
  ⟨fun s t h i hi => (hA.off t s h i hi).symm,
   fun z hz s t => hA.flip z hz t s⟩

theorem local_sum {ι : Type} {w : Finset ι} {f : ι → Op L}
    (h : ∀ x ∈ w, Local S (f x)) : Local S (∑ x ∈ w, f x) := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa using (local_zero (S := S) (L := L))
  | @insert x w hx ih =>
    rw [sum_insert hx]
    exact (h x (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem local_diag (d : Config L → ℝ)
    (hd : ∀ s t : Config L, (∀ i : Fin L, i.val ∈ S → s i = t i) → d s = d t) :
    Local S (diagonal d) := by
  constructor
  · intro s t h
    by_cases e : s = t
    · subst t
      simp
    · simp [e] at h
  · intro z hz s t
    have : d (flipSites z s) = d s := hd _ _ fun i hi => by simp [hz i hi]
    simp [diagonal_apply, this]

theorem Local.diag_eq (hA : Local S A) (s t : Config L)
    (he : ∀ i : Fin L, i.val ∈ S → s i = t i) : A s s = A t t := by
  let z : Config L := fun i => s i ^^ t i
  have hs : flipSites z t = s := by ext; simp [z]
  simpa only [hs] using hA.flip z (by intro i hi; simp [z, he i hi]) t t

theorem Local.cross (hA : Local S A) (hB : Local T B) (h : Disjoint S T)
    (s t u : Config L) (hne : A s u * B u t ≠ 0) :
    A s u * B u t = B s (flipSites (fun i => s i ^^ t i) u) *
      A (flipSites (fun i => s i ^^ t i) u) t := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  have ea := hA.flip (fun i => t i ^^ u i) (by
    intro i hi
    simp [hB.off u t hb i (Set.disjoint_left.mp h hi)]) s u
  have eb := hB.flip (fun i => s i ^^ u i) (by
    intro i hi
    simp [hA.off s u ha i (Set.disjoint_right.mp h hi)]) u t
  have e₁ : flipSites (fun i => t i ^^ u i) u = t := by ext; simp
  have e₂ : flipSites (fun i => s i ^^ u i) u = s := by ext; simp
  have e₃ : flipSites (fun i => t i ^^ u i) s = flipSites (fun i => s i ^^ t i) u := by
    funext i
    simp only [flipSites_apply]
    cases s i <;> cases u i <;> cases t i <;> rfl
  have e₄ : flipSites (fun i => s i ^^ u i) t = flipSites (fun i => s i ^^ t i) u := by
    funext i
    simp only [flipSites_apply]
    cases s i <;> cases u i <;> cases t i <;> rfl
  rw [e₁,e₃] at ea
  rw [e₂,e₄] at eb
  rw [ea,eb,mul_comm]

theorem Local.commute (hA : Local S A) (hB : Local T B) (h : Disjoint S T) :
    Commute A B := by
  change A * B = B * A
  ext s t
  let z : Config L := fun i => s i ^^ t i
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (flipSites z) (fun u => B s u * A u t)]
  refine sum_congr rfl ?_
  intro u _
  by_cases hne : A s u * B u t = 0
  · by_cases hne' : B s (flipSites z u) * A (flipSites z u) t = 0
    · exact hne.trans hne'.symm
    · have e : flipSites z (flipSites z u) = u := by ext; simp
      simpa only [show (fun i => s i ^^ t i) = z from rfl,e] using
        (hB.cross hA h.symm s t (flipSites z u) hne').symm
  · exact hA.cross hB h s t u hne

theorem Local.liouv_zero (hA : Local S A) (hB : Local T B) (h : Disjoint S T) :
    liouv A B = 0 := sub_eq_zero.mpr (hA.commute hB h).eq

theorem Local.diag_mul (hA : Local S A) (hB : Local T B) (h : Disjoint S T) (s : Config L) :
    (A * B) s s = A s s * B s s := by
  rw [Matrix.mul_apply]
  apply sum_eq_single_of_mem _ (mem_univ s)
  intro t _ ne
  by_contra e
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp e
  apply ne
  funext i
  by_cases hi : i.val ∈ S
  · exact hB.off _ _ hb i (Set.disjoint_left.mp h hi)
  · exact (hA.off _ _ ha i hi).symm

open Classical in
def stitch (S : Set ℕ) (s t : Config L) : Config L :=
  fun i => if i.val ∈ S then s i else t i

def exchangeOutside (S : Set ℕ) (L : ℕ) : Equiv.Perm (Config L × Config L) :=
  Function.Involutive.toPerm (fun u => (stitch S u.1 u.2, stitch S u.2 u.1)) (by
    rintro ⟨s,t⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i.val ∈ S <;> simp [stitch,hi])

/-- Unnormalized trace factorization for commuting operators with disjoint site
supports (before dividing by the Hilbert-space dimension). -/
theorem Local.trace_mul (hA : Local S A) (hB : Local T B) (h : Disjoint S T) :
    (Fintype.card (Config L) : ℝ) * trace (A * B) = trace A * trace B := by
  let f := fun u : Config L × Config L => A u.1 u.1 * B u.2 u.2
  have he : ∀ s t : Config L, f (exchangeOutside S L (s,t)) = (A*B) s s := by
    intro s t
    change A (stitch S s t) (stitch S s t) * B (stitch S t s) (stitch S t s) = _
    rw [hA.diag_eq _ s (fun i hi => by simp [stitch, hi]),
        hB.diag_eq _ s (fun i hi => by simp [stitch, Set.disjoint_right.mp h hi]),
        hA.diag_mul hB h]
  have hh := Equiv.sum_comp (exchangeOutside S L) f
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type f] at hh
  simp only [he, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hh
  simp only [trace, diag_apply]
  rw [Finset.sum_mul]
  simpa only [f, Finset.mul_sum] using hh

theorem zval_congr {x : ℕ} (hx : x ∈ S) (s t : Config L)
    (e : ∀ i : Fin L, i.val ∈ S → s i = t i) : zval s x = zval t x := by
  unfold zval
  split
  · rename_i h
    rw [e ⟨x,h⟩ hx]
  · rfl

theorem spin_local {x : ℕ} (hx : x ∈ S) : Local S (spin L x) :=
  local_diag _ (zval_congr hx)

theorem exchange_local {a b : Fin L} (ha : a.val ∈ S) (hb : b.val ∈ S) :
    Local S (exchange a b) := by
  constructor
  · intro s t h i hi
    have e : s ∘ Equiv.swap a b = t := by simpa [exchange] using h
    rw [← e, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl
      exact hi ha
    · rintro rfl
      exact hi hb
  · intro z hz s t
    have eq : flipSites z s ∘ Equiv.swap a b = flipSites z (s ∘ Equiv.swap a b) := by
      funext i
      by_cases h : i = a
      · simp [h, hz _ ha, hz _ hb]
      by_cases h' : i = b
      · simp [h', hz _ ha, hz _ hb]
      simp [Equiv.swap_apply_of_ne_of_ne h h']
    simp [exchange, eq]

theorem link_local {k : ℕ} {J Δ : ℝ} (hl : k-1 ∈ S) (hr : k ∈ S) :
    Local S (link L J Δ k) := by
  unfold link
  split
  · refine (Local.smul (exchange_local hl hr) _).add (local_diag _ ?_)
    intro s t e
    rw [zval_congr hl s t e, zval_congr hr s t e]
  · exact local_zero

def neighborhood (x : ℕ) : Set ℕ := {i | x ≤ i + 1 ∧ i ≤ x + 1}

theorem density_local (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (x : ℕ) :
    Local (neighborhood x) (density L J Δ h u v x) := by
  unfold density
  apply Local.add
  · exact (spin_local (by simp [neighborhood])).smul _
  apply Local.smul
  apply Local.add
  · exact (spin_local (by simp [neighborhood])).smul _
  apply Local.smul
  apply Local.add <;> apply link_local <;> simp [neighborhood] <;> omega

end XXZ
