import HardyComparison
import HardyEncode
import HardyName

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F Upper
open Buchholz (O val val_E candidate ψ)
variable {x y : F} {h d n p b c : ℕ} {α β : O} {l : List O} {P : ℕ → ℕ}

def cutoff (p : ℕ) := ψ 0 (budget (p+1))

theorem cutoff_lt (p : ℕ) : cutoff p < candidate := Buchholz.psi_strict budget_visible (budget_lt _)

/-- The moving size budget refers directly to standard Buchholz terms. -/
def Descent (h : ℕ) : ℕ → O → List O → Prop
  | _,_,[] => True
  | b,α,β::l => β < α ∧ Named b β ∧ Descent h (tower h b) β l

def StandardControl (P : ℕ → ℕ) : Prop :=
  ∃ h, ∀ n t, Multi (n+1) t →
    ∃ l, Descent h (tower h n) (cutoff (P n)) l ∧ t.length ≤ l.length

def StandardPoly := ∃ p, Poly p ∧ StandardControl p

theorem Local.raise {t} (r : Local h b x t) (q : x ≤ y) : Local h b y t := by
  cases t with
  | nil => trivial
  | cons z t => exact ⟨r.1.trans_le q,r.2⟩

theorem tower_bind (e : tower d b ≤ c) (h : ℕ) :
    tower d (tower h b) ≤ tower (h+d) c :=
  (tower.compose ..).le.trans (tower.rise _ ((tower.id_le ..).trans e))

theorem name_fall (u : ∀ b, quota (b+3) ≤ tower d b) (e : tower d b ≤ c)
    (x : Terms) (r : Descent h b (val x.val) l) :
    ∃ t, Local (h+d) c (encode x.val) t ∧ t.length = l.length := by
  induction l generalizing x b c with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons β l ih =>
    obtain ⟨v,q,w⟩ := r
    have a := (Buchholz.val_strict x.property.1 ot_E x.property.2).trans_eq val_E
    obtain ⟨y,rfl,s,m⟩ := q.term (v.trans a)
    have f := (Buchholz.val_lt_iff y.property.1 x.property.1).mp v
    have g := encode_lt y.property.1 y.property.2 x.property.1 x.property.2 f
    have z := encode_quota (segment_shelf y.property.1 y.property.2).1 (m.mono (Nat.le_add_right b 3))
      (by omega) (by omega)
    obtain ⟨t,i,j⟩ := ih (tower_bind e h) y w
    exact ⟨writeSegment y :: t,⟨g,z.trans ((u _).trans e),i⟩,by rw [List.length_cons,j]; rfl⟩

theorem enter_standard (u : ∀ b, quota (b+3) ≤ tower d b)
    (r : Descent h (tower h n) (cutoff p) l) :
    ∃ t, Local (h+d) (tower (h+d) n) (first (p+8)) t ∧ t.length = l.length := by
  obtain ⟨x,q,_,v⟩ := (Named.target p).term (cutoff_lt p)
  change val x.val = cutoff p at q
  rw [← q] at r
  have s := segment_shelf x.property.1 x.property.2
  have e := before_first (encode_rooted x.property.1 x.property.2) (v.written (by omega) s.1)
  obtain ⟨t,w,z⟩ := name_fall u (tower.compose d h n).le x r
  exact ⟨t,w.raise e.le,z⟩

theorem StandardControl.localControl (r : StandardControl P) :
    LocalControl (fun n => P n+8) := by
  obtain ⟨d,u⟩ := quota_elem.comp (Elementary.var.add (Elementary.const 3))
  obtain ⟨h,v⟩ := r
  refine ⟨h+d,fun n t e => ?_⟩
  obtain ⟨l,w,z⟩ := v n t e
  obtain ⟨a,k,g⟩ := enter_standard u w
  exact ⟨a,k,z.trans_eq g.symm⟩

theorem StandardControl.upper (r : StandardControl P) :
    ∃ h, ∀ n t, Multi (n+1) t → n+t.length ≤ hardy (12*P n+n+3*h+144) := by
  obtain ⟨h,v⟩ := local_certificate r.localControl
  refine ⟨h,fun n t e => ?_⟩
  have g := v n t e
  rwa [show 12*P n+n+3*h+144 = 12*(P n+8)+n+3*h+48 by omega]

theorem StandardPoly.localPoly (r : StandardPoly) : LocalPoly := by
  obtain ⟨p,q,v⟩ := r
  exact ⟨_,q.add (Poly.const 8),v.localControl⟩

#print axioms enter_standard
#print axioms StandardControl.upper
#print axioms StandardPoly.localPoly

end
end SCG.Hardy
