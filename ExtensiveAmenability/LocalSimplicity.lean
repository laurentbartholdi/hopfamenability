/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.LocalOperators

/-! # Simplicity of the local operator algebra -/

@[expose] public section

namespace ExtensiveAmenability.Local
noncomputable section

open Words
variable {k : Type*} [Field k] {w : Word} {r : ℕ} {a : Op k}

theorem separated (hn : Aperiodic w) (r : ℕ) (i : ℤ) :
    ∃ n ≥ r, ∀ u v, Window w n u i → Window w n v i → (u-v).natAbs ≤ r → u = v := by
  classical
  let D := Finset.Icc 1 (r : ℤ)
  have hex : ∀ d ∈ D, ∃ t, w (i + t + d) ≠ w (i + t) := by
    intro d hd
    obtain ⟨x,hx⟩ := hn d (Finset.mem_Icc.mp hd).1
    exact ⟨x-i, by simpa using hx⟩
  choose! t ht using hex
  let n := r + D.sup (fun d => (t d).natAbs)
  have h (u v : ℤ) (hu : Window w n u i) (hv : Window w n v i)
      (h1 : u < v) (h2 : v-u ≤ r) : False := by
    let d := v-u
    have hd : d ∈ D := Finset.mem_Icc.mpr ⟨by unfold d; omega,h2⟩
    have hle : (t d).natAbs ≤ D.sup (fun d => (t d).natAbs) :=
      Finset.le_sup (f := fun d => (t d).natAbs) hd
    apply ht d hd
    have hd' : d = v-u := rfl
    rw [add_assoc, ← hu (t d+d) (by unfold n; omega), ← hv (t d) (by unfold n; omega)]
    congr 1
    omega
  refine ⟨n, Nat.le_add_right _ _, fun u v hu hv huv => ?_⟩
  rcases lt_trichotomy u v with h' | h' | h'
  · exact (h u v hu hv h' (by omega)).elim
  · exact h'
  · exact (h v u hv hu h' (by omega)).elim

theorem compress (hn : Aperiodic w) (ha : IsLocal w r a) (i : ℤ) :
    ∃ n : ℕ, let p := proj k (fun j => Window w n j i)
             p * a * p = entry a i i • p := by
  classical
  obtain ⟨n,hr,hs⟩ := separated hn r i
  refine ⟨n, ?_⟩
  dsimp only
  apply entry_ext
  intro u v
  unfold proj
  rw [entry_mul_diag, entry_diag_mul, entry_smul, entry_diag]
  by_cases hu : Window w n u i
  · by_cases hv : Window w n v i
    · by_cases he : v = u
      · subst v
        rw [ha.same u u i i (by omega) (fun t ht => hu t (ht.trans hr))]
        simp [hu]
      · have hd : r < (u-v).natAbs := lt_of_not_ge (fun h => he (hs u v hu hv h).symm)
        simp [ha.band u v hd, he]
    · simp [hv]
  · by_cases he : v = u
    · subst v; simp [hu]
    · simp [hu, he]

theorem window_cover (hw : Toeplitz w) (n : ℕ) (i : ℤ) :
    ∃ t : Finset ℤ, ∀ j : ℤ, ∃ d ∈ t, Window w n (j+d) i := by
  obtain ⟨p,hp,h⟩ := common hw ((offsets n).image (i + ·))
  refine ⟨Finset.Ico 0 (p : ℤ), fun j => ⟨(i-j) % p, Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩⟩
  intro x hx
  have he := h (i+x) (Finset.mem_image.mpr ⟨x,mem_offsets.mpr hx,rfl⟩) (-((i-j)/p))
  rw [neg_mul, mul_comm _ (p : ℤ)] at he
  have := Int.emod_add_mul_ediv (i-j) p
  convert he using 2
  omega

theorem proj_or (P Q : ℤ → Prop) :
    proj k (fun j => P j ∨ Q j) = proj k P + proj k Q - proj k P * proj k Q := by
  classical
  rw [proj_and]
  apply entry_ext
  intro i j
  simp only [entry_sub, entry_add, proj, entry_diag]
  split_ifs <;> simp_all

theorem full (hw : Toeplitz w) (hn : Aperiodic w) (J : Submodule k (Op k))
    (hl : ∀ b ∈ ringOf k w, ∀ x ∈ J, b * x ∈ J)
    (hr : ∀ b ∈ ringOf k w, ∀ x ∈ J, x * b ∈ J)
    (ha : a ∈ ringOf k w) (h : a ∈ J) (hne : a ≠ 0) : (1 : Op k) ∈ J := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, entry a i j ≠ 0 := by
    by_contra! e
    exact hne (entry_ext e)
  let c := a * shift k (j-i)
  have hc : c ∈ J := hr _ (shift_mem _) _ h
  have he : entry c i i ≠ 0 := by simpa [c, entry_mul_shift] using hij
  obtain ⟨r,hrc⟩ := local_of_mem (mul_mem ha (shift_mem (j-i)))
  obtain ⟨n,hp⟩ := compress hn hrc i
  let P := fun d j => Window w n (j+d) i
  have hm := window_mem (w := w) (k := k) i n
  have hj : proj k (fun j => Window w n j i) ∈ J := by
    rw [← J.smul_mem_iff he, ← hp]
    exact hr _ hm _ (hl _ hm _ hc)
  have hu (t : Finset ℤ) : proj k (fun j => ∃ d ∈ t, P d j) ∈ J := by
    induction t using Finset.induction_on with
    | empty =>
      convert J.zero_mem using 1
      apply entry_ext
      simp [proj]
    | @insert d t _ ih =>
      simp only [Finset.exists_mem_insert]
      rw [proj_or (P d)]
      have hd : proj k (P d) ∈ J := by
        rw [show proj k (P d) = _ from (proj_translate (k := k) (fun j => Window w n j i) d).symm]
        exact hr _ (shift_mem _) _ (hl _ (shift_mem _) _ hj)
      have hd' : proj k (P d) ∈ ringOf k w := by
        simpa only [proj_translate, P] using translate_mem d hm
      exact J.sub_mem (J.add_mem hd ih) (hl _ hd' _ ih)
  obtain ⟨t,ht⟩ := window_cover hw n i
  have htrue : (fun j => ∃ d ∈ t, P d j) = (fun _ => True) :=
    funext fun j => propext (iff_true_intro (ht j))
  simpa only [htrue, proj_true] using hu t


theorem ring_full (hw : Toeplitz w) (hn : Aperiodic w)
    (J : Submodule k (ringOf k w))
    (hl : ∀ b x, x ∈ J → b * x ∈ J) (hr : ∀ b x, x ∈ J → x * b ∈ J)
    (c : ringOf k w) (hc : c ∈ J) (hne : c ≠ 0) : (1 : ringOf k w) ∈ J := by
  let f := (ringOf k w).val.toLinearMap
  have he : (1 : Op k) ∈ J.map f := by
    apply full hw hn _ _ _ c.property (Submodule.mem_map_of_mem hc)
      (fun h => hne (Subtype.ext h))
    · rintro b hb _ ⟨x,hx,rfl⟩
      exact ⟨⟨b,hb⟩ * x, hl _ _ hx, rfl⟩
    · rintro b hb _ ⟨x,hx,rfl⟩
      exact ⟨x * ⟨b,hb⟩, hr _ _ hx, rfl⟩
  obtain ⟨y,hy,hey⟩ := he
  exact (show y = 1 from Subtype.ext hey) ▸ hy

theorem scalar_center (hn : Aperiodic w) (a : ringOf k w)
    (h : ∀ b : ringOf k w, a * b = b * a) : ∃ c : k, a = c • (1 : ringOf k w) := by
  have hc (b : Op k) (hb : b ∈ ringOf k w) : a.val * b = b * a.val :=
    congrArg Subtype.val (h ⟨b,hb⟩)
  have hs (i j d : ℤ) : entry a.val (i+d) (j+d) = entry a.val i j := by
    rw [← entry_mul_shift, hc _ (shift_mem _), entry_shift_mul, add_sub_cancel_right]
  have hw (i j : ℤ) (he : entry a.val i j ≠ 0) : w i = w j := by
    have ht := congrArg (fun b => entry b i j) (hc _ (color_mem (w j)))
    simp only [color, entry_mul_diag, entry_diag_mul] at ht
    by_contra hne
    simp [hne,he] at ht
  refine ⟨entry a.val 0 0, Subtype.ext ?_⟩
  change a.val = entry a.val 0 0 • (1 : Op k)
  apply entry_ext
  intro i j
  rw [entry_smul, entry_one]
  by_cases hij : j = i
  · subst j
    simpa using hs 0 0 i
  rw [ite_eq_right hij, mul_zero]
  by_contra he
  have hp (t : ℤ) := hw (i+t) (j+t) (by rwa [hs])
  rcases lt_or_gt_of_ne hij with h' | h'
  · obtain ⟨t,ht⟩ := hn (i-j) (by omega)
    apply ht
    convert hp (t-j) using 2 <;> omega
  · obtain ⟨t,ht⟩ := hn (j-i) (by omega)
    apply ht
    convert (hp (t-i)).symm using 2 <;> omega


end
end ExtensiveAmenability.Local
