import HardyCores

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

open Graph Upper.CutNode
variable {p i : ℕ} {b : Allowance} {L : Envelope} {C : Profile}
  {W Y : Family P (CutNode p)}

variable {F : Amplifier}

theorem CorePrice.fragments (h : CorePrice p (b.layer 0) (b.setup 0) F)
    (lv : 3 ≤ b.limit) (tags : reserveTags ≤ b.tags) :
    AtStage (allOf single (Fragment p)) Fragment.rel (fun _ => 0)
      b ((cutProfile F).iter 3).steps (fun x => ((cutProfile F).iter 3).gain (p+(x.size+1))) := by
  have a := RuleAt.fixed (i := 0) (L := unitPrice) (T := layers p) (R := CutNode.rel) (gap p)
    (fun _ _ _ _ _ => trivial) (h.rule lv tags) (by omega)
    (fun x => x.ok.small) (fun x => x.forget.pos)
  rw [Nat.zero_add] at a
  apply a.rename CutNode.root
  · exact fun _ _ _ => trivial
  · intro s x _
    change ((cutProfile F).iter 3).gain (p+(x.size+1))*1 ≤ _
    rw [Nat.mul_one]
  exact fun _ _ _ _ _ h => h

theorem fragment_le (x : Fragment p) : x.size ≤ x.host.n := by
  have t := mass.mono (Set.subset_univ x.side)
  rw [mass.all,Fintype.card_fin] at t
  exact t

def connCharge (F : Amplifier) (n : ℕ) := 10000*F (n+1)+5

theorem Amplifier.conn_elem (F : Amplifier) (h : Elementary F.val) : Elementary (connCharge F) :=
  ((Elementary.const 10000).mul (h.comp (Elementary.var.add (Elementary.const 1)))).add
    (Elementary.const 5)

theorem Profile.iter_elem (H : Profile) (h : Elementary H.gain.val) (i : ℕ) :
    Elementary (H.iter i).gain.val := by
  induction i with
  | zero => exact Elementary.const 1
  | succ i ih =>
    have w : Elementary (H.iter i).wrap.val :=
      (Elementary.const 2).mul (ih.mul (Elementary.const 7))
    have m : Elementary ((H.iter i).assembly H).inc.val :=
      (((Elementary.const 3).mul Elementary.var).add (h.mul w)).add (Elementary.const 9)
    exact w.mul (m.pow Elementary.var)

theorem cut_elem (F : Amplifier) (h : Elementary F.val) :
    Elementary (connCharge ((cutProfile F).iter 3).gain) :=
  Amplifier.conn_elem _ (Profile.iter_elem _ ((Elementary.const 10020).mul h) _)

theorem conn_of_fragments (tags : reserveTags ≤ b.tags)
    (h : AtStage (allOf single (Fragment p)) Fragment.rel (fun _ => 0)
      b i (fun x => F (p+(x.size+1)))) :
    AtStage (allOf single (Connected p)) connectedRel (fun _ => 0)
      b (i+7) (fun x => connCharge F (p+x.n)) := by
  have n := reserveTags_le tags
  let cost := fun x : Connected p => 10000*F (p+x.n+1)
  apply AtStage.casesOf (i := i+6) (f := cost) (Nat.zero_le _) large
  · refine AtStage.tagged (f := fun x => F (p+x.val.n+1)) (Nat.zero_le _)
      (by rw [Fintype.card_bool];decide) (by omega) (reserveTags_bool tags)
      h (fun x => (splitMap x).table) branch (fun _ _ _ _ => trivial)
      (fun _ => F.pos _) ?_ ?_
    · intro s x v i
      have t : (branch x i).size ≤ x.val.n := fragment_le _
      exact F.mono (show p+((branch x i).size+1) ≤ p+x.val.n+1 by omega)
    intro s x y _ _ k v
    obtain ⟨f,m,_⟩ := RegionMap.transfer (C := splitMap x) (D := splitMap y) k v
    exact ⟨f,⟨m⟩⟩
  have a : Fintype.card Unit ≤ b.tags := by rw [Fintype.card_unit];omega
  have t := AtStage.finite (i := i+5) (Nat.zero_le _) a (allOf single Unit) Eq (fun _ => 0)
    (fun _ => rfl)
  refine t.rename (fun _ => ()) (fun _ _ _ => trivial) ?_ ?_
  · intro s x _
    have q := F.pos (p+x.val.n+1)
    change 4 ≤ 10000*F (p+x.val.n+1)
    omega
  intro s x y _ _ _
  obtain ⟨_,f,m,_⟩ := (x.val.graph.numbered Set.univ).leaf (y.val.graph.numbered Set.univ)
    x.val.simple (not_not.mp x.property) (not_not.mp y.property) y.val.joined.some (by simp)
  exact ⟨f,⟨m⟩⟩

theorem CorePrice.conn (h : CorePrice p (b.layer 0) (b.setup 0) F)
    (lv : 3 ≤ b.limit) (tags : reserveTags ≤ b.tags) :
    AtStage (allOf single (Connected p)) connectedRel (fun _ => 0)
      b (((cutProfile F).iter 3).steps+7) (fun x => connCharge ((cutProfile F).iter 3).gain (p+x.n)) :=
  conn_of_fragments tags (h.fragments lv tags)

#print axioms CorePrice.conn

end
end SCG.Hardy
