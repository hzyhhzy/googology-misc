import HardyBatch
import Mathlib.Data.Fintype.Sigma

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

variable {A : Type} {R : A → A → Prop} {N : A → ℕ} {m k : ℕ}

/-- The length parameter is the allowed number of vertices in the first graph. -/
def Caps (R : A → A → Prop) (N : A → ℕ) (m k : ℕ) :=
  ∀ l, Course R N m l → l.length ≤ k

def Clear (R : A → A → Prop) (s : List A) (x : A) := ∀ z ∈ s, ¬R z x

theorem finite_length [IsWellFounded _ (Next R)]
    (small : ∀ n, Finite {x // N x ≤ n}) (m : ℕ) : ∃ k, Caps R N m k := by
  have aux (s : List A) (i : ℕ) : ∃ k, ∀ l, Course R N i l →
      (∀ x ∈ l, Clear R s x) → l.length ≤ k := by
    induction s using (IsWellFounded.wf (r := Next R)).induction generalizing i with
    | h s ih =>
      let C := {x // N x ≤ i ∧ Clear R s x}
      letI : Finite {x // N x ≤ i} := small i
      let f : C → {x // N x ≤ i} := fun x => ⟨x.val,x.property.1⟩
      letI : Finite C := Finite.of_injective f
        (fun _ _ e => Subtype.ext (congrArg (fun y : {x // N x ≤ i} => y.val) e))
      letI : Fintype C := Fintype.ofFinite _
      choose v p using fun x : C => ih (x.val::s) ⟨x.val,rfl,x.property.2⟩ (i+1)
      refine ⟨Finset.univ.sup v + 1,?_⟩
      intro l h a
      cases l with
      | nil => exact Nat.zero_le _
      | cons x l =>
        let z : C := ⟨x,h.fits.1,a x List.mem_cons_self⟩
        obtain ⟨t,u⟩ := List.pairwise_cons.mp h.bad
        rw [List.length_cons]
        refine Nat.succ_le_succ ((p z l ⟨u,h.fits.2⟩ ?_).trans
          (Finset.le_sup (f := v) (Finset.mem_univ z)))
        intro y my w mw
        rcases List.mem_cons.mp mw with rfl|m
        · exact t _ my
        exact a _ (List.mem_cons_of_mem _ my) _ m
  obtain ⟨k,h⟩ := aux [] m
  exact ⟨k,fun l e => h l e (by simp [Clear])⟩

theorem finite_graph (n : ℕ) : Finite {x // size x ≤ n} := by
  let C := Σ i : Fin (n+1), Graph (Fin i.val)
  letI (i : Fin (n+1)) : Fintype (Graph (Fin i.val)) := Fintype.ofFinite _
  letI : Fintype C := inferInstanceAs (Fintype (Σ i : Fin (n+1), Graph (Fin i.val)))
  let f : C → {x // size x ≤ n} := fun x => ⟨⟨x.1.val,x.2⟩,Nat.le_of_lt_succ x.1.isLt⟩
  apply Finite.of_surjective f
  rintro ⟨⟨i,g⟩,m⟩
  exact ⟨⟨⟨i,Nat.lt_succ_of_le m⟩,g⟩,rfl⟩

theorem plain_multi {l : List SimpleCode} (p : Plain m l) : Multi m (l.map Subtype.val) := by
  refine ⟨List.pairwise_map.mpr p.bad,?_⟩
  have v := p.fits
  clear p
  induction l generalizing m with
  | nil => trivial
  | cons x l ih => exact ⟨v.1,ih v.2⟩

theorem attain (p : ∃ k, Caps R N m k) : ∃ l, Course R N m l ∧ l.length = Nat.find p := by
  have v : Caps R N m (Nat.find p) := Nat.find_spec p
  by_cases e : Nat.find p = 0
  · exact ⟨[],⟨by simp,trivial⟩,e.symm⟩
  by_contra h
  have b : Caps R N m (Nat.find p - 1) := by
    intro l q
    have w := v l q
    have u : l.length ≠ Nat.find p := fun k => h ⟨_,q,k⟩
    omega
  exact Nat.find_min p (Nat.sub_lt (Nat.pos_of_ne_zero e) (by decide : 0 < 1)) b

section Numbers
variable [IsWellFounded _ (Next subcubic)]

theorem multi_finite (m : ℕ) : ∃ k, Caps subcubic size m k := finite_length finite_graph m

theorem plain_finite (m : ℕ) : ∃ k, Caps simple cost m k := by
  obtain ⟨k,h⟩ := multi_finite m
  exact ⟨k,fun l v => (List.length_map (as := l) (f := Subtype.val)).symm.le.trans
    (h _ (plain_multi v))⟩

/-- Friedman's indexing starts at i = 1. -/
def scg (k : ℕ) := Nat.find (multi_finite (k+1))
def sscg (k : ℕ) := Nat.find (plain_finite (k+1))
theorem scg_max (k : ℕ) : Caps subcubic size (k+1) (scg k) := Nat.find_spec _
theorem sscg_max (k : ℕ) : Caps simple cost (k+1) (sscg k) := Nat.find_spec _
theorem scg_has (k : ℕ) : ∃ l, Multi (k+1) l ∧ l.length = scg k := attain _
theorem sscg_has (k : ℕ) : ∃ l, Plain (k+1) l ∧ l.length = sscg k := attain _

theorem simple_le (k : ℕ) : sscg k ≤ scg k := by
  obtain ⟨l,q,h⟩ := sscg_has k
  have z := scg_max _ _ (plain_multi q)
  rwa [List.length_map,h] at z

theorem multi_le (k : ℕ) : 4*scg k ≤ sscg (4*k+5) := by
  obtain ⟨l,q,h⟩ := scg_has k
  obtain ⟨t,v,_,s⟩ := simple_convert q
  rw [← h]
  exact s.trans (sscg_max _ t (v.mono (by omega)))

#print axioms scg_has
#print axioms simple_le
#print axioms multi_le
end Numbers

end
end SCG.Hardy
