import FictionetLayerLink
import Library
import LinkLayer.Lemmas.StationSend

/-! # `Link::set_ipv4_broadcasts`, the one place proofs read it

Effect relation characterizing the broadcast-copy loop, neighbour-clearing loop,
and `next_arp` recomputation performed by `Link.set_ipv4_broadcasts`. Calls to
`Link.neighbours_len`, `Link.broadcast4`, and `Link.next_arp` appear directly
as callee premises without unfolding them. Also includes capacity and
shortening-tail theorems for `Link.set_ipv4_broadcasts`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Copy-loop postcondition for `Link.set_ipv4_broadcasts_loop0`. -/
theorem set_ipv4_broadcasts_loop0_spec (cap : Usize) (broadcasts places : Slice U32) (at_ : Usize) :
    ∃ places1 finalAt,
      Link.set_ipv4_broadcasts_loop0 cap broadcasts places at_ = ok (places1, finalAt) ∧
      places1.val.length = places.val.length ∧
      finalAt.val = max at_.val (min broadcasts.val.length (min cap.val places.val.length)) ∧
      (∀ j, j < at_.val → places1.val[j]? = places.val[j]?) ∧
      (∀ j, at_.val ≤ j → j < finalAt.val → places1.val[j]? = broadcasts.val[j]?) ∧
      (∀ j, finalAt.val ≤ j → places1.val[j]? = places.val[j]?) := by
  have hbl := Slice.len_val broadcasts
  have hpl := Slice.len_val places
  generalize hf : min broadcasts.val.length (min cap.val places.val.length) - at_.val = fuel
  induction fuel generalizing places at_ with
  | zero =>
    rw [Link.set_ipv4_broadcasts_loop0.eq_1]
    have hge : ¬ (((at_ < Slice.len broadcasts) && (at_ < cap)) && (at_ < Slice.len places)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨⟨h1, h2⟩, h3⟩
      have : at_.val < broadcasts.val.length := by simpa [hbl] using (h1 : at_.val < (Slice.len broadcasts).val)
      have : at_.val < cap.val := h2
      have : at_.val < places.val.length := by simpa [hpl] using (h3 : at_.val < (Slice.len places).val)
      omega
    rw [ite_eq_right hge]
    refine ⟨places, at_, rfl, rfl, by omega, fun _ _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | succ fuel ih =>
    rw [Link.set_ipv4_broadcasts_loop0.eq_1]
    have hlt1 : at_.val < broadcasts.val.length := by omega
    have hlt2 : at_.val < cap.val := by omega
    have hlt3 : at_.val < places.val.length := by omega
    have hcond : (((at_ < Slice.len broadcasts) && (at_ < cap)) && (at_ < Slice.len places)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by simpa [hbl] using hlt1, hlt2⟩, by simpa [hpl] using hlt3⟩
    simp only [hcond, ↓reduceIte]
    obtain ⟨v, hv, hvEq⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec broadcasts at_ hlt1)
    obtain ⟨s1, hs1, hs1Eq⟩ := LinkStationSend.ok_of_spec (Slice.update_spec places at_ v hlt3)
    obtain ⟨at1, hat1, hat1Val⟩ := LinkStationSend.ok_of_spec
      (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have hs1Val : s1.val = places.val.set at_.val v := by rw [hs1Eq]; simp [Slice.set, Slice.setAtNat]
    have hs1Len : s1.val.length = places.val.length := by rw [hs1Val, List.length_set]
    have hpl1 : (Slice.len s1).val = s1.val.length := Slice.len_val s1
    have htail : min broadcasts.val.length (min cap.val s1.val.length) - at1.val = fuel := by
      rw [hs1Len]; scalar_tac
    obtain ⟨places1, finalAt, hrec, hlen, hfin, hpre, hmid, hpost⟩ := ih s1 at1 hpl1 htail
    rw [hv, Std.bind_ok, hs1, Std.bind_ok, hat1, Std.bind_ok, hrec]
    refine ⟨places1, finalAt, rfl, hlen.trans hs1Len, ?_, ?_, ?_, ?_⟩
    · rw [hfin, hs1Len]; scalar_tac
    · intro j hj
      rw [hpre j (by scalar_tac), hs1Val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      by_cases heq : j = at_.val
      · subst heq
        rw [hpre at_.val (by scalar_tac), hs1Val, List.getElem?_set_self hlt3,
          List.getElem?_eq_getElem hlt1, hvEq]
      · exact hmid j (by scalar_tac) hj2
    · intro j hj
      rw [hpost j hj, hs1Val, List.getElem?_set_ne (by
        have : at_.val < finalAt.val := by rw [hfin, hs1Len]; scalar_tac
        omega)]

/-- Pure inductive effect relation of the neighbour-clearing loop in
    `Link.set_ipv4_broadcasts`. -/
inductive SetIpv4BroadcastsLoopRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (bcastArena : A) (bcastLen : Usize) :
    N → Usize → N → Prop
  | done {nb : N} {at_ len : Usize} :
      Link.neighbours_len mem
        { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb } =
        ok len →
      ¬ (at_ < len) →
      SetIpv4BroadcastsLoopRun mem self bcastArena bcastLen nb at_ nb
  | clear {nb nbFinal : N} {at_ atNext len : Usize}
      {s sMut sUpd : Slice Neighbour} {back : Slice Neighbour → N} {entry : Neighbour} :
      Link.neighbours_len mem
        { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb } =
        ok len →
      at_ < len →
      mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref nb = ok s →
      Slice.index_usize s at_ = ok entry →
      Link.broadcast4 mem
        { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb }
        entry.address = ok true →
      mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut nb = ok (sMut, back) →
      Slice.update sMut at_ NO_NEIGHBOUR = ok sUpd →
      at_ + 1#usize = ok atNext →
      SetIpv4BroadcastsLoopRun mem self bcastArena bcastLen (back sUpd) atNext nbFinal →
      SetIpv4BroadcastsLoopRun mem self bcastArena bcastLen nb at_ nbFinal
  | keep {nb nbFinal : N} {at_ atNext len : Usize}
      {s : Slice Neighbour} {entry : Neighbour} :
      Link.neighbours_len mem
        { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb } =
        ok len →
      at_ < len →
      mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref nb = ok s →
      Slice.index_usize s at_ = ok entry →
      Link.broadcast4 mem
        { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb }
        entry.address = ok false →
      at_ + 1#usize = ok atNext →
      SetIpv4BroadcastsLoopRun mem self bcastArena bcastLen nb atNext nbFinal →
      SetIpv4BroadcastsLoopRun mem self bcastArena bcastLen nb at_ nbFinal

/-- Witness data produced by `Link::set_ipv4_broadcasts`. -/
structure SetIpv4BroadcastsWitness (A N : Type _) where
  places : Slice U32
  placesBack : Slice U32 → A
  places1 : Slice U32
  broadcastsLen : Usize
  neighbours : N
  arpDue : U64

/-- Pure effect relation of `Link::set_ipv4_broadcasts`. -/
structure SetIpv4BroadcastsRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (link : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU) (w : SetIpv4BroadcastsWitness A N) : Prop where
  bcastMut : mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut link.ipv4_broadcasts =
    ok (w.places, w.placesBack)
  copyRun : Link.set_ipv4_broadcasts_loop0 link.broadcasts_capacity broadcasts w.places 0#usize =
    ok (w.places1, w.broadcastsLen)
  loopRun : SetIpv4BroadcastsLoopRun mem link (w.placesBack w.places1) w.broadcastsLen
    link.neighbours 0#usize w.neighbours
  nextArpCall : Link.next_arp mem
    { link with
      ipv4_broadcasts := w.placesBack w.places1,
      broadcasts_len := w.broadcastsLen,
      neighbours := w.neighbours } = ok w.arpDue
  outEq : out =
    { link with
      ipv4_broadcasts := w.placesBack w.places1,
      broadcasts_len := w.broadcastsLen,
      neighbours := w.neighbours,
      arp_due := w.arpDue }

private theorem loop1_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (bcastArena : A) (bcastLen : Usize)
    {nb nbFinal : N} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun mem self bcastArena bcastLen nb at_ nbFinal) :
    Link.set_ipv4_broadcasts_loop1 mem self.medium self.receive_limit self.address self.addresses
      self.addresses_len bcastArena self.broadcasts_capacity bcastLen nb self.keep_ms
      self.unreachable_ms self.nd self.owed self.owed_start self.owed_len self.owed_up
      self.owed_up_start self.owed_up_len self.upward_notices self.now self.due self.arp_due at_ =
      ok nbFinal := by
  induction r with
  | done hlen hge =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    cases self
    simp only [hlen, Std.bind_ok, hge, ↓reduceIte]
  | clear hlen hlt href hidx hbcast hmut hupd hadd _ ih =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    cases self
    simp only [hlen, Std.bind_ok, hlt, ↓reduceIte, href, hidx, hbcast, hmut, hupd, hadd,
      Std.uncurry_apply_pair]
    exact ih
  | keep hlen hlt href hidx hbcast hadd _ ih =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    cases self
    simp only [hlen, Std.bind_ok, hlt, ↓reduceIte, href, hidx, hbcast, Bool.false_eq_true, hadd]
    exact ih

private theorem loop1_to_run_aux
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (bcastArena : A) (bcastLen : Usize) :
    ∀ (fuel : Nat) (nb nbFinal : N) (at_ : Usize),
      Usize.max - at_.val ≤ fuel →
      Link.set_ipv4_broadcasts_loop1 mem self.medium self.receive_limit self.address self.addresses
        self.addresses_len bcastArena self.broadcasts_capacity bcastLen nb self.keep_ms
        self.unreachable_ms self.nd self.owed self.owed_start self.owed_len self.owed_up
        self.owed_up_start self.owed_up_len self.upward_notices self.now self.due self.arp_due at_ =
        ok nbFinal →
      SetIpv4BroadcastsLoopRun mem self bcastArena bcastLen nb at_ nbFinal := by
  intro fuel
  induction fuel with
  | zero =>
    intro nb nbFinal at_ hfuel h
    conv_lhs at h => rw [Link.set_ipv4_broadcasts_loop1]
    obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
    have hlen' : Link.neighbours_len mem
        { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb } =
        ok len := by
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
    conv_lhs at h => rw [Link.set_ipv4_broadcasts_loop1]
    obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
    have hlen' : Link.neighbours_len mem
        { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb } =
        ok len := by
      cases self; exact hlen
    by_cases hlt : at_ < len
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨s, href, h⟩ := Library.bind_ok_inv h
      obtain ⟨entry, hidx, h⟩ := Library.bind_ok_inv h
      obtain ⟨b, hbcast, h⟩ := Library.bind_ok_inv h
      have hbcast' : Link.broadcast4 mem
          { self with ipv4_broadcasts := bcastArena, broadcasts_len := bcastLen, neighbours := nb }
          entry.address = ok b := by
        cases self; exact hbcast
      have hfit : at_.val + 1 ≤ Usize.max := by
        have h1 : at_.val < len.val := hlt
        have h2 : len.val ≤ Usize.max := by scalar_tac
        omega
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨sMut, back⟩, hmut, h⟩ := Library.bind_ok_inv h
        obtain ⟨sUpd, hupd, h⟩ := Library.bind_ok_inv h
        obtain ⟨atNext, hadd, h⟩ := Library.bind_ok_inv h
        obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hadd
        subst hadd
        have h1 : (1#usize : Usize).val = 1 := rfl
        exact .clear hlen' hlt href hidx hbcast' hmut hupd hv
          (ih (back sUpd) nbFinal v (by omega) h)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨atNext, hadd, h⟩ := Library.bind_ok_inv h
        obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hadd
        subst hadd
        have h1 : (1#usize : Usize).val = 1 := rfl
        exact .keep hlen' hlt href hidx hbcast' hv
          (ih nb nbFinal v (by omega) h)
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact .done hlen' hlt

theorem set_ipv4_broadcasts_to_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.set_ipv4_broadcasts mem self broadcasts = ok out) :
    ∃ w, SetIpv4BroadcastsRun mem self broadcasts out w := by
  unfold Link.set_ipv4_broadcasts at h
  obtain ⟨⟨places, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨places1, len⟩, hcopy, h⟩ := Library.bind_ok_inv h
  obtain ⟨nb, hloop, h⟩ := Library.bind_ok_inv h
  obtain ⟨arpDue, harp, h⟩ := Library.bind_ok_inv h
  obtain rfl := Result.ok_injective h
  exact ⟨{ places := places, placesBack := back, places1 := places1, broadcastsLen := len,
           neighbours := nb, arpDue := arpDue }, {
    bcastMut := hmut
    copyRun := hcopy
    loopRun := loop1_to_run_aux mem self (back places1) len Usize.max self.neighbours nb 0#usize
      (by omega) hloop
    nextArpCall := harp
    outEq := rfl
  }⟩

theorem set_ipv4_broadcasts_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU) {w : SetIpv4BroadcastsWitness A N}
    (r : SetIpv4BroadcastsRun mem self broadcasts out w) :
    Link.set_ipv4_broadcasts mem self broadcasts = ok out := by
  unfold Link.set_ipv4_broadcasts
  rw [r.bcastMut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [r.copyRun, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [loop1_of_run mem self (w.placesBack w.places1) w.broadcastsLen r.loopRun, Std.bind_ok,
    r.nextArpCall, Std.bind_ok, r.outEq]

/-- Characterization of `Link::set_ipv4_broadcasts` in terms of `SetIpv4BroadcastsRun`. -/
theorem set_ipv4_broadcasts_effect
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU) :
    Link.set_ipv4_broadcasts mem self broadcasts = ok out ↔
      ∃ w, SetIpv4BroadcastsRun mem self broadcasts out w :=
  ⟨set_ipv4_broadcasts_to_run mem self broadcasts out,
   fun ⟨_, r⟩ => set_ipv4_broadcasts_of_run mem self broadcasts out r⟩

/-- After `Link.set_ipv4_broadcasts`, the active prefix read back from the
broadcast arena equals the first `min broadcasts.length (min capacity arenaLen)`
entries of `broadcasts`, while any stale value remaining in the physical tail
past `out.broadcasts_len` is ignored by `Link.broadcast4` (and `u32::MAX`
remains recognized). -/
theorem set_ipv4_broadcasts_prefix_and_tail
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self out : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (hrun : Link.set_ipv4_broadcasts mem self broadcasts = ok out)
    (readback : ∀ (a : A) (s s' : Slice U32) (back : Slice U32 → A),
      mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut a = ok (s, back) →
      s'.val.length = s.val.length →
      mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref (back s') = ok s') :
    ∃ places places1 : Slice U32,
      mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref out.ipv4_broadcasts = ok places1 ∧
      places1.val.length = places.val.length ∧
      out.broadcasts_len.val =
        min broadcasts.val.length (min self.broadcasts_capacity.val places.val.length) ∧
      places1.val.take out.broadcasts_len.val = broadcasts.val.take out.broadcasts_len.val ∧
      (∀ j, out.broadcasts_len.val ≤ j → places1.val[j]? = places.val[j]?) ∧
      (∀ stale : U32, stale ≠ core.num.U32.MAX →
        stale ∉ broadcasts.val.take out.broadcasts_len.val →
        Link.broadcast4 mem out stale = ok false) ∧
      Link.broadcast4 mem out core.num.U32.MAX = ok true := by
  obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run mem self broadcasts out hrun
  obtain ⟨p1, len1, hcopy, hlen1, hfin1, _, hmid1, hpost1⟩ :=
    set_ipv4_broadcasts_loop0_spec self.broadcasts_capacity broadcasts w.places 0#usize
  have hpair : (p1, len1) = (w.places1, w.broadcastsLen) := by
    have := hw.copyRun
    rw [hcopy, ok.injEq] at this
    exact this
  have hp1 : w.places1 = p1 := (Prod.mk.inj hpair).1.symm
  have hlenEq : w.broadcastsLen = len1 := (Prod.mk.inj hpair).2.symm
  have houtBcast : out.ipv4_broadcasts = w.placesBack p1 := by rw [hw.outEq, hp1]
  have houtLen : out.broadcasts_len = len1 := by rw [hw.outEq, hlenEq]
  have href : mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref out.ipv4_broadcasts = ok p1 := by
    rw [houtBcast]
    exact readback self.ipv4_broadcasts w.places p1 w.placesBack hw.bcastMut hlen1
  have hfin : len1.val = min broadcasts.val.length (min self.broadcasts_capacity.val w.places.val.length) := by
    simpa using hfin1
  have htake : p1.val.take len1.val = broadcasts.val.take len1.val := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < len1.val
    · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj]
      exact hmid1 j (Nat.zero_le _) hj
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  refine ⟨w.places, p1, href, hlen1, by rw [houtLen, hfin], by rw [houtLen, htake],
    by rw [houtLen]; exact hpost1, ?_, ?_⟩
  · intro stale hnotMax hnotLive
    rw [houtLen] at hnotLive
    exact LinkStationSend.broadcast4_ignores_physical_tail mem out p1 href stale hnotMax
      (by rw [houtLen, htake]; exact hnotLive)
  · obtain ⟨r, er, hr⟩ :=
      LinkStationSend.ok_of_spec (LinkStationSend.broadcast4_spec mem out p1 href core.num.U32.MAX)
    have ht : r = true := hr.mpr (Or.inl rfl)
    rw [er, ht]

end LinkEffect
