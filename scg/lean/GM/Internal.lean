import GM.FirstDrop

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

def internal (a : O) : Charge := ⟨psi ⊤ a,le_psi _ _,false⟩

@[simp] theorem internal_top : internal Ω₃ = highCharge := by
  unfold internal highCharge
  congr 1
  exact psi_top_Ω₃

theorem internal_visible (c : ∀ s, Hull Λ (P.names s) a) (d : a ≤ Ω₃) :
    Visible (internal a) P :=
  fun s => (c s).psi (d.trans Ω₃_lt_Λ.le) (.base (d.trans_lt Ω₃_lt_Λ))

theorem internal_gap (d : a < b) (t : b ≤ Ω₃) :
    (internal a).start + Λ < (internal b).start := by
  have k := psi_strict (i := ⊤) (C.base (d.trans_le (t.trans Ω₃_lt_Λ.le))) d
  exact psi_principal _ _ k ((le_psi _ _).trans_lt k)

theorem internal_mono (d : a ≤ b) : (internal a).start ≤ (internal b).start :=
  psi_mono _ d

theorem Paid.next {u v : O} (h : Paid (internal u) D R) (e : u < v) (k : v ≤ Ω₃) :
    Ranked D R (internal v).start := h.below (internal_gap e k).le

theorem Paid.underTop {u : O} (h : Paid (internal u) D R) (e : u < Ω₃) :
    Ranked D R apex := by
  have v := h.next e le_rfl
  rw [internal_top] at v
  exact v

theorem Meter.after {I : Type} [Finite I] (y : Meter D R a) (d : a ≤ Ω₃)
    (p : 0 < a) (f : I → A) (e : ∀ i, D.on s (f i)) :
    ∃ b < a, Visible (internal b) (future s) ∧
      (internal b).start + Λ < (internal a).start ∧
        ∀ i, Nonempty (Meter (D.rest R s (f i)) R b) := by
  obtain ⟨b,h,z,r⟩ := y.finitely p f e
  refine ⟨b,h,internal_visible (fun t => z.mono le_rfl (P.grow t.property)) (h.le.trans d),
    internal_gap h d,fun i => ⟨?_⟩⟩
  exact ⟨(y.next (e i)).rank,fun t => ((y.next (e i)).cap t).trans (r i),
    fun t => z.mono le_rfl (P.grow t.property)⟩

#print axioms Paid.underTop
#print axioms Meter.after

end
end SCG.Upper
