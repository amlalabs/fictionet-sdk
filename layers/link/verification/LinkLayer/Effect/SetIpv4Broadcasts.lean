import FictionetLayerLink

/-! # `Link::set_ipv4_broadcasts`, the one place proofs read it

Effect relation characterizing the neighbour-clearing loop and `next_arp`
recomputation performed by `Link.set_ipv4_broadcasts`. Calls to
`Link.neighbours_len`, `Link.broadcast4`, and `Link.next_arp` appear directly
as callee premises without unfolding them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Pure inductive effect relation of the neighbour-clearing loop in
    `Link.set_ipv4_broadcasts`. -/
inductive SetIpv4BroadcastsLoopRun
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (self : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize) :
    N → Usize → N → Prop
  | done {nb : N} {at_ len : Usize} :
      Link.neighbours_len mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } = ok len →
      ¬ (at_ < len) →
      SetIpv4BroadcastsLoopRun mem self broadcasts nb at_ nb
  | clear {nb nbFinal : N} {at_ atNext len : Usize}
      {s sMut sUpd : Slice Neighbour} {back : Slice Neighbour → N} {entry : Neighbour} :
      Link.neighbours_len mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } = ok len →
      at_ < len →
      mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref nb = ok s →
      Slice.index_usize s at_ = ok entry →
      Link.broadcast4 mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } entry.address = ok true →
      mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut nb = ok (sMut, back) →
      Slice.update sMut at_ NO_NEIGHBOUR = ok sUpd →
      at_ + 1#usize = ok atNext →
      SetIpv4BroadcastsLoopRun mem self broadcasts (back sUpd) atNext nbFinal →
      SetIpv4BroadcastsLoopRun mem self broadcasts nb at_ nbFinal
  | keep {nb nbFinal : N} {at_ atNext len : Usize}
      {s : Slice Neighbour} {entry : Neighbour} :
      Link.neighbours_len mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } = ok len →
      at_ < len →
      mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref nb = ok s →
      Slice.index_usize s at_ = ok entry →
      Link.broadcast4 mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } entry.address = ok false →
      at_ + 1#usize = ok atNext →
      SetIpv4BroadcastsLoopRun mem self broadcasts nb atNext nbFinal →
      SetIpv4BroadcastsLoopRun mem self broadcasts nb at_ nbFinal

/-- Witness data produced by `Link::set_ipv4_broadcasts`. -/
structure SetIpv4BroadcastsWitness (N : Type _) where
  neighbours : N
  arpDue : U64

/-- Pure effect relation of `Link::set_ipv4_broadcasts`. -/
structure SetIpv4BroadcastsRun
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (link : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize)
    (out : Link M A N O N6 R6 Ow) (w : SetIpv4BroadcastsWitness N) : Prop where
  loopRun : SetIpv4BroadcastsLoopRun mem link broadcasts link.neighbours 0#usize w.neighbours
  nextArpCall : Link.next_arp mem { link with ipv4_broadcasts := broadcasts, neighbours := w.neighbours } =
    ok w.arpDue
  outEq : out = { link with ipv4_broadcasts := broadcasts, neighbours := w.neighbours, arp_due := w.arpDue }

private theorem loop_of_run
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (self : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize)
    {nb nbFinal : N} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun mem self broadcasts nb at_ nbFinal) :
    Link.set_ipv4_broadcasts_loop mem self.medium self.address self.addresses
      self.addresses_len broadcasts nb self.keep_ms self.nd self.owed self.owed_start
      self.owed_len self.owed_up self.owed_up_start self.owed_up_len self.now self.due
      self.unheld_since self.arp_due at_ = ok nbFinal := by
  induction r with
  | done hlen hge =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop]
    cases self
    simp only [hlen, Std.bind_ok, hge, ↓reduceIte]
  | clear hlen hlt href hidx hbcast hmut hupd hadd _ ih =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop]
    cases self
    simp only [hlen, Std.bind_ok, hlt, ↓reduceIte, href, hidx, hbcast, hmut, hupd, hadd,
      Std.uncurry_apply_pair]
    exact ih
  | keep hlen hlt href hidx hbcast hadd _ ih =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop]
    cases self
    simp only [hlen, Std.bind_ok, hlt, ↓reduceIte, href, hidx, hbcast, Bool.false_eq_true, hadd]
    exact ih

private theorem loop_to_run_aux
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (self : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize) :
    ∀ (fuel : Nat) (nb nbFinal : N) (at_ : Usize),
      Usize.max - at_.val ≤ fuel →
      Link.set_ipv4_broadcasts_loop mem self.medium self.address self.addresses
        self.addresses_len broadcasts nb self.keep_ms self.nd self.owed self.owed_start
        self.owed_len self.owed_up self.owed_up_start self.owed_up_len self.now self.due
        self.unheld_since self.arp_due at_ = ok nbFinal →
      SetIpv4BroadcastsLoopRun mem self broadcasts nb at_ nbFinal := by
  intro fuel
  induction fuel with
  | zero =>
    intro nb nbFinal at_ hfuel h
    conv_lhs at h => rw [Link.set_ipv4_broadcasts_loop]
    obtain ⟨len, hlen, h⟩ := bind_ok_elim h
    have hlen' : Link.neighbours_len mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } = ok len := by
      cases self; exact hlen
    have hnot : ¬ (at_ < len) := by
      intro hlt
      have h1 : at_.val < len.val := hlt
      have h2 : len.val ≤ Usize.max := by scalar_tac
      omega
    simp only [hnot, ↓reduceIte, ok.injEq] at h
    subst h
    exact .done hlen' hnot
  | succ k ih =>
    intro nb nbFinal at_ hfuel h
    conv_lhs at h => rw [Link.set_ipv4_broadcasts_loop]
    obtain ⟨len, hlen, h⟩ := bind_ok_elim h
    have hlen' : Link.neighbours_len mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } = ok len := by
      cases self; exact hlen
    by_cases hlt : at_ < len
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨s, href, h⟩ := bind_ok_elim h
      obtain ⟨entry, hidx, h⟩ := bind_ok_elim h
      obtain ⟨b, hbcast, h⟩ := bind_ok_elim h
      have hbcast' : Link.broadcast4 mem { self with ipv4_broadcasts := broadcasts, neighbours := nb } entry.address = ok b := by
        cases self; exact hbcast
      have hfit : at_.val + 1 ≤ Usize.max := by
        have h1 : at_.val < len.val := hlt
        have h2 : len.val ≤ Usize.max := by scalar_tac
        omega
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨sMut, back⟩, hmut, h⟩ := bind_ok_elim h
        obtain ⟨sUpd, hupd, h⟩ := bind_ok_elim h
        obtain ⟨atNext, hadd, h⟩ := bind_ok_elim h
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hadd
        subst hadd
        have h1 : (1#usize : Usize).val = 1 := rfl
        exact .clear hlen' hlt href hidx hbcast' hmut hupd hv
          (ih (back sUpd) nbFinal v (by omega) h)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨atNext, hadd, h⟩ := bind_ok_elim h
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hadd
        subst hadd
        have h1 : (1#usize : Usize).val = 1 := rfl
        exact .keep hlen' hlt href hidx hbcast' hv
          (ih nb nbFinal v (by omega) h)
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact .done hlen' hlt

theorem set_ipv4_broadcasts_to_run
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (self : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize)
    (out : Link M A N O N6 R6 Ow)
    (h : Link.set_ipv4_broadcasts mem self broadcasts = ok out) :
    ∃ w, SetIpv4BroadcastsRun mem self broadcasts out w := by
  unfold Link.set_ipv4_broadcasts at h
  obtain ⟨nb, hloop, h⟩ := bind_ok_elim h
  obtain ⟨arpDue, harp, h⟩ := bind_ok_elim h
  obtain rfl := Result.ok_injective h
  exact ⟨{ neighbours := nb, arpDue := arpDue }, {
    loopRun := loop_to_run_aux mem self broadcasts Usize.max self.neighbours nb 0#usize (by omega) hloop
    nextArpCall := harp
    outEq := rfl
  }⟩

theorem set_ipv4_broadcasts_of_run
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (self : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize)
    (out : Link M A N O N6 R6 Ow) {w : SetIpv4BroadcastsWitness N}
    (r : SetIpv4BroadcastsRun mem self broadcasts out w) :
    Link.set_ipv4_broadcasts mem self broadcasts = ok out := by
  unfold Link.set_ipv4_broadcasts
  rw [loop_of_run mem self broadcasts r.loopRun, Std.bind_ok, r.nextArpCall, Std.bind_ok, r.outEq]

/-- Characterization of `Link::set_ipv4_broadcasts` in terms of `SetIpv4BroadcastsRun`. -/
theorem set_ipv4_broadcasts_effect
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (self : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize)
    (out : Link M A N O N6 R6 Ow) :
    Link.set_ipv4_broadcasts mem self broadcasts = ok out ↔
      ∃ w, SetIpv4BroadcastsRun mem self broadcasts out w :=
  ⟨set_ipv4_broadcasts_to_run mem self broadcasts out,
   fun ⟨_, r⟩ => set_ipv4_broadcasts_of_run mem self broadcasts out r⟩

/-- Helper corollary: if every neighbour slot in `s` returns `broadcast4 = ok false`,
    `set_ipv4_broadcasts` keeps `self.neighbours` unchanged and updates only
    `ipv4_broadcasts` and `arp_due`. -/
theorem set_ipv4_broadcasts_keep_all
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (self : Link M A N O N6 R6 Ow) (broadcasts : Std.Array U32 5#usize)
    (nbSlice : Slice Neighbour) (arpDue : U64)
    (href : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref self.neighbours = ok nbSlice)
    (hlen : Link.neighbours_len mem { self with ipv4_broadcasts := broadcasts } = ok (Slice.len nbSlice))
    (hkeep : ∀ (i : Usize) (entry : Neighbour),
      i < Slice.len nbSlice → Slice.index_usize nbSlice i = ok entry →
      Link.broadcast4 mem { self with ipv4_broadcasts := broadcasts } entry.address = ok false)
    (harp : Link.next_arp mem { self with ipv4_broadcasts := broadcasts } = ok arpDue) :
    Link.set_ipv4_broadcasts mem self broadcasts =
      ok { self with ipv4_broadcasts := broadcasts, arp_due := arpDue } := by
  have hnbEq : { self with ipv4_broadcasts := broadcasts, neighbours := self.neighbours } =
      { self with ipv4_broadcasts := broadcasts } := by
    cases self; rfl
  have hloop : ∀ (rem : Nat) (at_ : Usize),
      (Slice.len nbSlice).val - at_.val ≤ rem →
      SetIpv4BroadcastsLoopRun mem self broadcasts self.neighbours at_ self.neighbours := by
    intro rem
    induction rem with
    | zero =>
      intro at_ hle
      have hnot : ¬ (at_ < Slice.len nbSlice) := by scalar_tac
      exact .done (by rw [hnbEq]; exact hlen) hnot
    | succ k ih =>
      intro at_ hle
      by_cases hlt : at_ < Slice.len nbSlice
      · have hltVal : at_.val < nbSlice.length := hlt
        obtain ⟨entry, hidx, _⟩ := ok_of_spec (Slice.index_usize_spec nbSlice at_ hltVal)
        obtain ⟨atNext, hadd, haddVal⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by
          have h1 : at_.val < (Slice.len nbSlice).val := hlt
          have h2 : (Slice.len nbSlice).val ≤ Usize.max := by scalar_tac
          scalar_tac))
        have h1 : (1#usize : Usize).val = 1 := rfl
        exact .keep (by rw [hnbEq]; exact hlen) hlt href hidx
          (by rw [hnbEq]; exact hkeep at_ entry hlt hidx) hadd
          (ih atNext (by omega))
      · exact .done (by rw [hnbEq]; exact hlen) hlt
  have hrun : SetIpv4BroadcastsRun mem self broadcasts
      { self with ipv4_broadcasts := broadcasts, arp_due := arpDue }
      { neighbours := self.neighbours, arpDue := arpDue } := {
    loopRun := hloop (Slice.len nbSlice).val 0#usize (by omega)
    nextArpCall := by rw [hnbEq]; exact harp
    outEq := by cases self; rfl
  }
  exact set_ipv4_broadcasts_of_run mem self broadcasts _ hrun

end LinkEffect
