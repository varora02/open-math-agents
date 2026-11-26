import FormalConjectures.ErdosProblems.«1171»

/-! Monotonicity by transport between ordinal copies and inclusion of finite palettes. -/

open Cardinal Ordinal

universe u v

private theorem shrinkColors {a b : Ordinal.{u}} {j k : ℕ} (hjk : j ≤ k)
    (hk : OrdinalMultiColorRamsey a b 3 k) : OrdinalMultiColorRamsey a b 3 j := by
  classical
  intro col
  let embed : Fin (j + 1) → Fin (k + 1) :=
    fun c => ⟨c.val, lt_of_lt_of_le c.isLt (Nat.succ_le_succ hjk)⟩
  rcases hk (fun e => embed (col e)) with ⟨A, mono, ord⟩ | ⟨i, A, mono, card⟩
  · refine Or.inl ⟨A, ?_, ord⟩
    intro x hx y hy hne
    exact Fin.ext (congrArg (fun c : Fin (k+1) => c.val) (mono x hx y hy hne))
  · have large : 1 < #A := by
      rw [card]
      exact_mod_cast (by decide : (1 : ℕ) < 3)
    let : Nontrivial A := Cardinal.one_lt_iff_nontrivial.mp large
    obtain ⟨x, y, hne⟩ := exists_pair_ne A
    have xy : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    have hval : (col s(x.val, y.val)).val = i.val + 1 :=
      congrArg Fin.val (mono x.val x.property y.val y.property xy)
    have inRange := (col s(x.val, y.val)).isLt
    have hi : i.val < j := by omega
    refine Or.inr ⟨⟨i.val, hi⟩, A, ?_, card⟩
    intro z hz w hw hn
    exact Fin.ext (congrArg (fun c : Fin (k+1) => c.val) (mono z hz w hw hn))

private theorem moveColors {a b : Ordinal.{u}} {c d : Ordinal.{v}} {j : ℕ}
    (ha : Ordinal.lift.{v} a = Ordinal.lift.{u} c)
    (hb : Ordinal.lift.{v} b = Ordinal.lift.{u} d)
    (h : OrdinalMultiColorRamsey a b 3 j) : OrdinalMultiColorRamsey c d 3 j := by
  classical
  obtain ⟨r⟩ : Nonempty (((· < ·) : a.ToType → _ → Prop) ≃r ((· < ·) : c.ToType → _ → Prop)) := by
    apply Ordinal.lift_type_eq.{u,v,0}.mp
    change Ordinal.lift (typeLT a.ToType) = Ordinal.lift (typeLT c.ToType)
    simpa using ha
  let e : a.ToType ≃o c.ToType := OrderIso.ofRelIsoLT r
  intro col
  rcases h (fun p => col (p.map e)) with ⟨A, mono, ord⟩ | ⟨i, A, mono, card⟩
  · refine Or.inl ⟨e '' A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact mono x hx y hy (fun eq => hne (congrArg e eq))
    · let sub : A ≃o (e '' A) :=
        { toEquiv := e.toEquiv.image A
          map_rel_iff' := by intro x y; exact e.le_iff_le }
      have eqn : Ordinal.lift.{v} (typeLT A) = Ordinal.lift.{u} (typeLT (e '' A)) :=
        sub.toRelIsoLT.ordinal_lift_type_eq
      exact Ordinal.lift_inj.mp ((eqn.symm.trans (congrArg Ordinal.lift ord)).trans hb)
  · refine Or.inr ⟨i, e '' A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact mono x hx y hy (fun eq => hne (congrArg e eq))
    · have eqn := Cardinal.mk_image_eq_lift e A e.injective
      rw [card] at eqn
      apply Cardinal.lift_inj.{v,u}.mp
      simpa using eqn

theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k hjk hk
  apply moveColors _ _ (shrinkColors hjk hk)
  · simp [pow_two]
  · simp
