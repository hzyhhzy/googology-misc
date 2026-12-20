import BMRepeatRank
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

theorem Link.trans (e : Link a s p q r x y) (d : Link a s q v r y z)
    (hq : a ≤ q) : Link a s p v r x z := by
  rcases e with ⟨rfl,ha⟩|⟨u,hu,rfl,rfl⟩
  · rw [(d.same (Nat.le_trans ha.le hq)).1.symm]
    exact .fixed ha
  have hz := d.above hq (by omega)
  rw [Nat.add_sub_cancel_left] at hz
  exact .inr ⟨u,hu,rfl,hz⟩

theorem Slot.trans (e : Slot P Q a s p q) (d : Slot Q U a s q v) :
    Slot P U a s p v := by
  refine ⟨e.left,d.right,e.le,d.ge,e.len.trans d.len,
    fun hf => (e.fixed hf).trans (d.fixed hf),?_⟩
  intro u hu hv r hr
  have := d.size
  exact (e.tail hu (by omega) _ hr).trans (d.tail hu hv _ hr) e.right

theorem Slot.keep_pre (w : Slot P Q a h p a) : Pre (Q.take a) (P.take p) := by
  rw [← w.common]
  exact take_pre_of_le _ w.left

theorem Slot.insert_cut (d : Slot P Q a h p a) (ha : a ≤ b) (_hb : b ≤ Q.n) :
    Slot (P.take (p+(b-a))) (Q.take b) a h p a := by
  have := d.keep (b-a)
  rw [Nat.add_sub_of_le ha] at this
  exact this

theorem Slot.appended (w : Slot P Q a h p a) (b : Pre Q U) :
    ∃ V, Slot V U a h p a ∧ Pre P V ∧ V.take p = P.take p := by
  have hu : a ≤ U.n := Nat.le_trans w.ge b.le
  have hf := b.small w.ge
  have d := w.keep_pre
  rw [hf] at d
  let V := (P.take p).insert U a
  have f : (P.take p).n = p := Nat.min_eq_left w.le
  have slot : Slot V U a h p a := by
    have j := insert_slot d hu
    rw [f] at j
    exact j
  have bg : V.take p = P.take p := by
    have j := ((P.take p).insert_pre U a).take_eq
    rw [f] at j
    exact j
  have := w.size
  have := slot.size
  have := b.le
  refine ⟨V,slot,⟨by omega,?_⟩,bg⟩
  intro i hi r
  by_cases old : i ≤ p
  · exact (common_initial bg old r).symm
  by_cases hr : r = 0
  · simp [hr]
  let x := i-(p-a)
  have hp := w.left
  have hx : a < x := by unfold x;omega
  have hv : x ≤ Q.n := by unfold x;omega
  rw [show i=x+(p-a) by unfold x;omega,w.off hx hv (by omega : 0 < r),
    slot.off hx (by omega) (by omega : 0 < r),b.eq hv]

theorem Slot.prefix (w : Slot P Q a h p a) (d : Slot U V a h p a)
    (b : Pre Q V) (eq : P.take p = U.take p) : Pre P U := by
  obtain ⟨Y,s,e,h⟩ := w.appended b
  have y := s.back.unique d.back (h.trans eq) (fun _ _ => rfl)
  rw [←y]
  exact e

theorem Slot.exp_inside (w : Slot P Q a h p q) (nt : q < Q.n)
    (hl : Q.Live) (cut : q < Q.root) (k : Nat) :
    Slot (P.expand k) (Q.expand k) a h p q := by
  have hp := w.live nt hl
  rw [hp.expand,hl.expand]
  have e : Slot (P.pump k) (Q.pump k) a h p q ∧ q < (Q.pump k).root := by
    induction k with
    | zero => exact ⟨w,cut⟩
    | succ k ih =>
      have nz : q < (Q.pump k).n := Nat.lt_trans ih.2 (hl.pump k).lt
      rw [pump_succ,pump_succ,(hl.pump k).turn_root]
      exact ⟨ih.1.inner_turn nz (hl.pump k) ih.2,nz⟩
  exact e.1.drop (Nat.lt_trans e.2 (hl.pump k).lt)

theorem take_expand (e : i < P.n) (k : Nat) : (P.expand k).take i = P.take i :=
  take_same _ (by have := P.drop_le k;omega) (by omega)
    (fun _ hj => expand_old (Nat.lt_of_le_of_lt hj e) _)

end BM.Table
