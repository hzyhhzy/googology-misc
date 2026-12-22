import HardyIndex
import SCGEpsilon

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F Buchholz Upper
variable {i : Idx} {a t x y : F} {p k n m : ℕ} {α β : O}

/-- An ordinal with a standard Buchholz name of at most m nodes,
whose finite subscripts are also at most m. -/
def Named (m : ℕ) (α : O) := ∃ x, OT x ∧ val x = α ∧ x.count ≤ m ∧ Indices m x

theorem add_cost (nx : OT x) (ny : OT y) (e : Indices k x) (f : Indices k y) :
    ∃ z, OT z ∧ val z = val x + val y ∧ Indices k z ∧ z.count ≤ x.count+y.count ∧
      ∀ v, Under v x → Under v y → Under v z := by
  induction x with
  | nil => exact ⟨y,ny,by simp,f,by simp,fun _ _ w => w⟩
  | node i a t _ ih =>
    cases y with
    | nil => exact ⟨_,nx,by simp,e,by simp,fun _ w _ => w⟩
    | node j b u =>
      rcases lt_or_ge (one i a) (one j b) with l|l
      · have r : node i a t < one j b := under_lt (nx.under_of_le (le_refl _)) l
        have g := val_strict nx ny.first r
        have m : val (one j b) ≤ val (node j b u) := by rw [val_one]; exact le_self_add
        exact ⟨_,ny,((val_principal j b).add_eq_right_of_le g m).symm,f,Nat.le_add_left ..,
          fun _ _ w => w⟩
      obtain ⟨z,nz,bz,w,c,v⟩ := ih nx.rest e.2.2
      have g : Under (one i a) (node j b u) := ⟨l,ny.under.mono l⟩
      refine ⟨node i a z, ⟨nx.hd,nx.args,v _ nx.under g,nz⟩,?_,⟨e.1,e.2.1,w⟩,?_,?_⟩
      · rw [val_node,bz,val_node (i := i) (t := t),add_assoc]
      · rw [count_node,count_node (i := i) (t := t)]; omega
      exact fun p m n => ⟨m.1,v p m.2 n⟩

namespace Named

theorem more (e : Named m α) (l : m ≤ n) : Named n α := by
  obtain ⟨x,r,v,c,w⟩ := e
  exact ⟨x,r,v,c.trans l,w.mono l⟩

theorem zero : Named 0 0 := ⟨nil,norm_nil,rfl,le_rfl,trivial⟩

theorem add (e : Named m α) (f : Named n β) : Named (m+n) (α+β) := by
  obtain ⟨x,nx,rfl,c,hx⟩ := e
  obtain ⟨y,ny,rfl,d,hy⟩ := f
  obtain ⟨z,nz,b,u,v,_⟩ := add_cost nx ny (hx.mono (Nat.le_add_right m n))
    (hy.mono (Nat.le_add_left n m))
  exact ⟨_,nz,b,v.trans (Nat.add_le_add c d),u⟩

theorem collapse (e : Named m α) (s : C α i α) :
    Named (m+i.untopD 0+1) (psi i α) := by
  obtain ⟨x,nx,rfl,c,hx⟩ := e
  exact ⟨one i x,norm_one.mpr ⟨(clear_iff nx).mpr s,nx⟩,val_one,
    by rw [count_one]; omega,⟨by omega,hx.mono (by omega),trivial⟩⟩

theorem lower (e : Named m α) (s : α < κo p) :
    Named (m+p+1) (ψ p α) := e.collapse (.base s)

theorem level (i : Idx) : Named (i.untopD 0+1) (Ω i) := by
  rw [← psi_zero,← Nat.zero_add (i.untopD 0)]
  exact zero.collapse (.base (Ω_pos i))

theorem unit : Named 1 1 := Ω_zero ▸ level ↑(0 : ℕ)
theorem limit : Named 1 Λ := level ⊤
theorem cardinal (p : ℕ) : Named (p+1) (κo p) := level ↑p

theorem top : Named 5 apex := by
  rw [apex,← psi_top_Ω₃]
  exact (cardinal 3).collapse (.base Ω₃_lt_Λ)

theorem index (p : ℕ) : Named (p+6) (budget p) :=
  (top.add (cardinal p)).more (by omega)

theorem target (p : ℕ) : Named (p+8) (ψ 0 (budget (p+1))) := by
  have v : Named ((p+1+6)+0+1) (ψ 0 (budget (p+1))) := (index _).collapse budget_visible
  exact v.more (by omega)

theorem term (e : Named m α) (a : α < candidate) : ∃ x : Terms,
    val x.val = α ∧ x.val.count ≤ m ∧ Indices m x.val := by
  obtain ⟨x,nx,rfl,c,hx⟩ := e
  exact ⟨⟨x,nx,(val_lt_iff nx ot_E).mp (a.trans_eq val_E.symm)⟩,rfl,c,hx⟩

end Named

#print axioms Named.add
#print axioms Named.collapse
#print axioms Named.target

end
end SCG.Hardy
