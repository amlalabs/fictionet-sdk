import StackProofs.Top.Glue.PollEntryRoutesSpec
import LinkLayer.Effect.Address4
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.Advance
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Inv.State.Ring

/-! # Pure native Link address4 and IPv4 broadcast laws (Lane 10-Native)

Characterizes `Link.address4` and `Link.set_ipv4_broadcasts` at the unchanged
native Link clock (`s'.now = s.now`):
1. Exact field frames (`LinkRecord.Keeps`) and FIFO pending-report preservation
   (`linkPendingReports`).
2. Exact live broadcast-list and pointwise neighbour-table transition across
   `Link.set_ipv4_broadcasts` (including live ARP cache `neighbours_used > 0`),
   plus unconditional termination (`link_set_ipv4_broadcasts_returns`).
3. First concrete native-changing broadcast witness (`native_broadcast_change_witness`,
   matching `driven_bridges.rs` `set_ipv4_broadcasts_changes_what_the_link_sends`)
   showing a strict `false -> true` broadcast flip, live neighbour clearing + trim,
   and unchanged pending report order at unchanged clock. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-- Pending Link-to-IP upward reports in FIFO order from the 32-slot `owed_up` ring. -/
def linkPendingReports (s : StackDriven.LinkState) : List OwedUp :=
  ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32

/-- Active IPv4 directed broadcast prefix currently configured on `s`. -/
def linkLiveBroadcasts (s : StackDriven.LinkState) : List U32 :=
  s.ipv4_broadcasts.val.take s.broadcasts_len.val

/-- Advancing a native `LinkState` at its own current clock `s.now` is an exact no-op. -/
theorem link_advance_self_eq (s : StackDriven.LinkState) :
    Link.advance StackEffect.Tx.linkMem s s.now = ok s := by
  rw [advance_eq]
  have hnow : advancedNow s.now s.now = s.now := by
    apply UScalar.eq_of_val_eq
    rw [advancedNow_val, ← Machines.callNow_val]
    have hle : (Machines.callNow s.now).val ≤ s.now.val := by
      rw [Machines.callNow_val]; exact Nat.min_le_left _ _
    omega
  unfold advancedLink
  rw [hnow]

private theorem array_bcast_readback (a : Array U32 4#usize) (s s' : Slice U32)
    (back : Slice U32 → Array U32 4#usize)
    (hmut : StackEffect.Tx.linkMem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut a = ok (s, back))
    (hlen : s'.val.length = s.val.length) :
    StackEffect.Tx.linkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref (back s') = ok s' := by
  change ok (a.to_slice, arrayMutBack a) = ok (s, back) at hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hmut)
  have hs' : s'.val.length = 4 := by rw [hlen]; simp [Array.val_to_slice, a.property]
  change ok (arrayMutBack a s').to_slice = ok s'
  congr 1; apply Slice.ext; simp [Array.val_to_slice, hs']

private theorem slice_index_lt_8 {arr : Array Neighbour 8#usize} {i : Usize} {e : Neighbour}
    (hidx : Slice.index_usize arr.to_slice i = ok e) : i.val < 8 := by
  by_contra hge
  have hnone : arr.val[i.val]? = none := List.getElem?_eq_none (by rw [arr.property]; scalar_tac)
  unfold Slice.index_usize at hidx
  simp [Array.val_to_slice, hnone] at hidx

section Address4Frame

/-- Exact native field frame and unchanged-clock `Link.call` correspondence for
`Link.address4`: touches only `addresses`, `addresses_len`, and `arp_due`,
preserving `now`, broadcasts, neighbours, ND state, pending frames, and pending
Link-to-IP reports in exact FIFO order. -/
theorem link_address4_native_frame
    {s s' : StackDriven.LinkState} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 StackEffect.Tx.linkMem s rq = ok s') :
    LinkRecord.Keeps [.addresses, .addressesLen, .arpDue] s s' ∧
    s'.now = s.now ∧
    linkLiveBroadcasts s' = linkLiveBroadcasts s ∧
    linkPendingReports s' = linkPendingReports s ∧
    Link.call StackEffect.Tx.linkMem s s.now (.Address4 rq) = ok (.Done, s') := by
  have hk := address4_keeps_parts StackEffect.Tx.linkMem run
  have hnow : s'.now = s.now := hk .now (by decide)
  have hbc : s'.ipv4_broadcasts = s.ipv4_broadcasts := hk .ipv4Broadcasts (by decide)
  have hbl : s'.broadcasts_len = s.broadcasts_len := hk .broadcastsLen (by decide)
  have hou : s'.owed_up = s.owed_up := hk .owedUp (by decide)
  have hos : s'.owed_up_start = s.owed_up_start := hk .owedUpStart (by decide)
  have hol : s'.owed_up_len = s.owed_up_len := hk .owedUpLen (by decide)
  have hcall : Link.call StackEffect.Tx.linkMem s s.now (.Address4 rq) = ok (.Done, s') :=
    (link_address4_matches_link_call_when_clock_le (now := s.now) (by
      rw [Machines.callNow_val]; exact Nat.min_le_left _ _)).mpr run
  exact ⟨hk, hnow, by simp [linkLiveBroadcasts, hbc, hbl],
    by simp [linkPendingReports, hou, hos, hol], hcall⟩

end Address4Frame

section SetIpv4BroadcastsNative

private theorem loopRun_keeps_parts
    {cur final : StackDriven.LinkState} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun StackEffect.Tx.linkMem cur at_ final) :
    LinkRecord.Keeps [.neighbours, .neighbourHint] cur final := by
  induction r with
  | done _ => exact LinkRecord.Keeps.refl _ _
  | @clear cur mid final at_ _ _ _ sUpd back _ _ _ _ _ hforget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    have hstep : LinkRecord.Keeps [.neighbours, .neighbourHint] cur
        { forgottenHintLink cur at_ with neighbours := back sUpd } := by
      intro p hp
      cases p <;> simp at hp ⊢ <;> rfl
    intro p hp
    exact LinkRecord.Part.Same.trans (hstep p hp) (ih p hp)
  | keep _ _ _ _ _ _ ih => exact ih

private theorem trim_keeps_parts
    {cur final : StackDriven.LinkState}
    (htrim : Link.trim_neighbours StackEffect.Tx.linkMem cur = ok final) :
    LinkRecord.Keeps [.neighboursUsed] cur final := by
  cases (trim_neighbours_effect StackEffect.Tx.linkMem cur final).mp htrim with
  | ok _ _ =>
    intro p hp
    cases p <;> simp at hp ⊢ <;> rfl

/-- Exact native field frame of `Link.set_ipv4_broadcasts`: touches only
`ipv4_broadcasts`, `broadcasts_len`, `neighbours`, `neighbours_used`,
`neighbour_hint`, and `arp_due`, leaving `now`, addresses, ND state, pending
frames, and pending Link-to-IP reports literally unchanged. -/
theorem link_set_ipv4_broadcasts_keeps_parts
    {s s' : StackDriven.LinkState} {bs : Slice U32}
    (run : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s') :
    LinkRecord.Keeps
      [.ipv4Broadcasts, .broadcastsLen, .neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s' ∧
    s'.now = s.now ∧
    linkPendingReports s' = linkPendingReports s := by
  obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run StackEffect.Tx.linkMem s bs s' run
  let sMid : StackDriven.LinkState :=
    { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen }
  have h1 : LinkRecord.Keeps [.ipv4Broadcasts, .broadcastsLen] s sMid := by
    intro p hp; cases p <;> simp at hp ⊢ <;> rfl
  have h2 := loopRun_keeps_parts hw.loopRun
  have h3 := trim_keeps_parts hw.trimCall
  have h4 : LinkRecord.Keeps [.arpDue] w.afterTrim s' := by
    rw [hw.outEq]; intro p hp; cases p <;> simp at hp ⊢ <;> rfl
  have hAll : LinkRecord.Keeps
      [.ipv4Broadcasts, .broadcastsLen, .neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s' := by
    intro p hp
    have h1p : p ∉ ([.ipv4Broadcasts, .broadcastsLen] : List LinkRecord.Part) := by
      intro hm; exact hp (by simp at hm ⊢; tauto)
    have h2p : p ∉ ([.neighbours, .neighbourHint] : List LinkRecord.Part) := by
      intro hm; exact hp (by simp at hm ⊢; tauto)
    have h3p : p ∉ ([.neighboursUsed] : List LinkRecord.Part) := by
      intro hm; exact hp (by simp at hm ⊢; tauto)
    have h4p : p ∉ ([.arpDue] : List LinkRecord.Part) := by
      intro hm; exact hp (by simp at hm ⊢; tauto)
    exact LinkRecord.Part.Same.trans (h1 p h1p)
      (LinkRecord.Part.Same.trans (h2 p h2p) (LinkRecord.Part.Same.trans (h3 p h3p) (h4 p h4p)))
  have hnow : s'.now = s.now := hAll .now (by decide)
  have hou : s'.owed_up = s.owed_up := hAll .owedUp (by decide)
  have hos : s'.owed_up_start = s.owed_up_start := hAll .owedUpStart (by decide)
  have hol : s'.owed_up_len = s.owed_up_len := hAll .owedUpLen (by decide)
  exact ⟨hAll, hnow, by simp [linkPendingReports, hou, hos, hol]⟩

private theorem broadcast4_depends_only_on_bcasts
    {a b : StackDriven.LinkState} {addr : U32}
    (hb : a.ipv4_broadcasts = b.ipv4_broadcasts)
    (hl : a.broadcasts_len = b.broadcasts_len) :
    Link.broadcast4 StackEffect.Tx.linkMem a addr = Link.broadcast4 StackEffect.Tx.linkMem b addr := by
  unfold Link.broadcast4
  rw [hb, hl]

private theorem loopRun_neighbours_exact
    {cur final : StackDriven.LinkState} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun StackEffect.Tx.linkMem cur at_ final) :
    final.neighbours_used = cur.neighbours_used ∧
    final.ipv4_broadcasts = cur.ipv4_broadcasts ∧
    final.broadcasts_len = cur.broadcasts_len ∧
    ∀ j (hj : j < 8),
      (j < at_.val →
        final.neighbours.val[j]'(by rw [final.neighbours.property]; exact hj) =
        cur.neighbours.val[j]'(by rw [cur.neighbours.property]; exact hj)) ∧
      (at_.val ≤ j → j < cur.neighbours_used.val →
        (Link.broadcast4 StackEffect.Tx.linkMem cur
          (cur.neighbours.val[j]'(by rw [cur.neighbours.property]; exact hj)).address = ok true →
          final.neighbours.val[j]'(by rw [final.neighbours.property]; exact hj) = NO_NEIGHBOUR) ∧
        (Link.broadcast4 StackEffect.Tx.linkMem cur
          (cur.neighbours.val[j]'(by rw [cur.neighbours.property]; exact hj)).address = ok false →
          final.neighbours.val[j]'(by rw [final.neighbours.property]; exact hj) =
          cur.neighbours.val[j]'(by rw [cur.neighbours.property]; exact hj))) ∧
      (cur.neighbours_used.val ≤ j →
        final.neighbours.val[j]'(by rw [final.neighbours.property]; exact hj) =
        cur.neighbours.val[j]'(by rw [cur.neighbours.property]; exact hj)) := by
  induction r with
  | @done cur at_ hge =>
    refine ⟨rfl, rfl, rfl, fun j hj => ⟨fun _ => rfl, fun h1 h2 => ?_, fun _ => rfl⟩⟩
    have : ¬ (at_.val < cur.neighbours_used.val) := hge
    omega
  | @clear cur mid final at_ atNext s sMut sUpd back entry hlt href hidx hbcast hforget hmut hupd hadd rest ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    obtain ⟨hused, hbc, hbl, hpts⟩ := ih
    have hatVal : atNext.val = at_.val + 1 := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (hv.symm.trans hadd); scalar_tac
    have hrefEq : s = cur.neighbours.to_slice := by
      change ok cur.neighbours.to_slice = ok s at href; exact (Library.ok_inj href).symm
    subst hrefEq
    have hmutEq : sMut = cur.neighbours.to_slice ∧ back = arrayMutBack cur.neighbours := by
      change ok (cur.neighbours.to_slice, arrayMutBack cur.neighbours) = ok (sMut, back) at hmut
      exact Prod.mk.inj (Library.ok_inj hmut).symm
    obtain ⟨rfl, rfl⟩ := hmutEq
    have hat8 : at_.val < 8 := slice_index_lt_8 hidx
    have hentryEq : entry = cur.neighbours.val[at_.val]'(by rw [cur.neighbours.property]; exact hat8) := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Slice.index_usize_spec cur.neighbours.to_slice at_ (by simp [Array.val_to_slice, cur.neighbours.property]; exact hat8))
      cases Library.ok_inj (hv.symm.trans hidx)
      simpa [Array.val_to_slice] using hvv
    have hupdVal : sUpd.val = cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Slice.update_spec cur.neighbours.to_slice at_ NO_NEIGHBOUR (by simp [Array.val_to_slice, cur.neighbours.property]; exact hat8))
      cases Library.ok_inj (hv.symm.trans hupd)
      rw [hvv]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    have hnextArr : (arrayMutBack cur.neighbours sUpd).val = cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      have hlen : sUpd.val.length = (8#usize : Usize).val := by
        rw [hupdVal, List.length_set, cur.neighbours.property]
      rw [arrayMutBack_val cur.neighbours sUpd hlen, hupdVal]
    refine ⟨hused, hbc, hbl, fun j hj => ?_⟩
    obtain ⟨hpre, hmid, hpost⟩ := hpts j hj
    refine ⟨fun hjlt => ?_, fun hlo hhi => ?_, fun hge => ?_⟩
    · rw [hpre (by omega)]
      simp only [hnextArr, List.getElem_set_ne (by omega : at_.val ≠ j)]
    · by_cases hjeq : j = at_.val
      · subst hjeq
        have hAt : final.neighbours.val[at_.val]'(by rw [final.neighbours.property]; exact hj) = NO_NEIGHBOUR := by
          rw [hpre (by omega)]
          simp only [hnextArr, List.getElem_set_self]
        refine ⟨fun _ => hAt, fun hfalse => ?_⟩
        rw [← hentryEq, hbcast] at hfalse; cases Library.ok_inj hfalse
      · have hNe : at_.val ≠ j := Ne.symm hjeq
        have hStepEq : (arrayMutBack cur.neighbours sUpd).val[j]'(by rw [hnextArr, List.length_set, cur.neighbours.property]; exact hj) =
            cur.neighbours.val[j]'(by rw [cur.neighbours.property]; exact hj) := by
          simp only [hnextArr, List.getElem_set_ne hNe]
        have hBcastStep : ∀ addr,
            Link.broadcast4 StackEffect.Tx.linkMem
              { forgottenHintLink cur at_ with neighbours := arrayMutBack cur.neighbours sUpd } addr =
            Link.broadcast4 StackEffect.Tx.linkMem cur addr :=
          fun _ => broadcast4_depends_only_on_bcasts rfl rfl
        obtain ⟨htr, hfa⟩ := hmid (by omega) hhi
        refine ⟨fun h1 => htr (by rw [hBcastStep, hStepEq]; exact h1),
                fun h1 => (hfa (by rw [hBcastStep, hStepEq]; exact h1)).trans hStepEq⟩
    · rw [hpost hge]
      have hne : at_.val ≠ j := by have : at_.val < cur.neighbours_used.val := hlt; omega
      simp only [hnextArr, List.getElem_set_ne hne]
  | @keep cur final at_ atNext s entry hlt href hidx hbcast hadd rest ih =>
    obtain ⟨hused, hbc, hbl, hpts⟩ := ih
    have hatVal : atNext.val = at_.val + 1 := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (hv.symm.trans hadd); scalar_tac
    have hrefEq : s = cur.neighbours.to_slice := by
      change ok cur.neighbours.to_slice = ok s at href; exact (Library.ok_inj href).symm
    subst hrefEq
    have hat8 : at_.val < 8 := slice_index_lt_8 hidx
    have hentryEq : entry = cur.neighbours.val[at_.val]'(by rw [cur.neighbours.property]; exact hat8) := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Slice.index_usize_spec cur.neighbours.to_slice at_ (by simp [Array.val_to_slice, cur.neighbours.property]; exact hat8))
      cases Library.ok_inj (hv.symm.trans hidx)
      simpa [Array.val_to_slice] using hvv
    refine ⟨hused, hbc, hbl, fun j hj => ?_⟩
    obtain ⟨hpre, hmid, hpost⟩ := hpts j hj
    refine ⟨fun hjlt => hpre (by omega), fun hlo hhi => ?_, hpost⟩
    by_cases hjeq : j = at_.val
    · subst hjeq
      refine ⟨fun htrue => ?_, fun _ => hpre (by omega)⟩
      rw [← hentryEq, hbcast] at htrue; cases Library.ok_inj htrue
    · exact hmid (by omega) hhi

private theorem trimLoop_bounds {rows : Slice Neighbour} {i iFinal : Usize}
    (r : TrimNeighboursLoopRun rows i iFinal) :
    iFinal.val ≤ i.val ∧
    ∀ j (hj : j < rows.val.length), iFinal.val ≤ j → j < i.val →
      (rows.val[j]'hj).kept = .Empty ∧ (rows.val[j]'hj).«until» = 0#u64 := by
  induction r with
  | zero => exact ⟨Nat.le_refl _, fun _ _ h1 h2 => by omega⟩
  | stopNonEmpty _ _ _ _ => exact ⟨Nat.le_refl _, fun _ _ h1 h2 => by omega⟩
  | stopCooldown _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ _ h1 h2 => by omega⟩
  | @step i iPrev iFinal last nz sub read empty untilZero rest ih =>
    have hPrevVal : iPrev.val + 1 = i.val := by
      have hpos : 0 < i.val := by
        cases hi : i.val with
        | zero => exact (nz (UScalar.eq_of_val_eq hi)).elim
        | succ _ => omega
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (hv.symm.trans sub); scalar_tac
    refine ⟨by omega, fun j hj hlo hhi => ?_⟩
    by_cases hlt : j < iPrev.val
    · exact ih.2 j hj hlo hlt
    · have hjEq : j = iPrev.val := by omega
      subst hjEq
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Slice.index_usize_spec rows iPrev (by simpa [Slice.length] using hj))
      cases Library.ok_inj (hv.symm.trans read)
      rw [← hvv]; exact ⟨empty, untilZero⟩

/-- Config-free native characterization of `Link.set_ipv4_broadcasts` on an
arbitrary `LinkState` (including live ARP cache `neighbours_used > 0`). -/
theorem link_set_ipv4_broadcasts_live_native
    {s s' : StackDriven.LinkState} {bs : Slice U32}
    (run : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s') :
    s'.broadcasts_len.val = min bs.val.length (min s.broadcasts_capacity.val 4) ∧
    linkLiveBroadcasts s' = bs.val.take s'.broadcasts_len.val ∧
    s'.neighbours_used.val ≤ s.neighbours_used.val ∧
    (∀ j (hj : j < 8),
      (j < s.neighbours_used.val →
        (Link.broadcast4 StackEffect.Tx.linkMem s'
          (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address = ok true →
          s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) = NO_NEIGHBOUR) ∧
        (Link.broadcast4 StackEffect.Tx.linkMem s'
          (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address = ok false →
          s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) =
          s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj))) ∧
      (s.neighbours_used.val ≤ j →
        s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) =
        s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj))) ∧
    (∀ j (hj : j < 8), j < s'.neighbours_used.val →
      (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).kept ≠ .Empty →
      Link.broadcast4 StackEffect.Tx.linkMem s'
        (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).address = ok false) ∧
    (∀ j (hj : j < 8), s'.neighbours_used.val ≤ j → j < s.neighbours_used.val →
      (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).kept = .Empty ∧
      (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).«until» = 0#u64) := by
  obtain ⟨places, places1, href, hlen, hblen, htake, _, _, _⟩ :=
    set_ipv4_broadcasts_prefix_and_tail StackEffect.Tx.linkMem s s' bs run array_bcast_readback
  have hp1Eq : s'.ipv4_broadcasts.to_slice = places1 := Result.ok_injective href
  have hplaces4 : places.val.length = 4 := by
    have : places1.val.length = 4 := by rw [← hp1Eq]; simp [Array.val_to_slice, s'.ipv4_broadcasts.property]
    omega
  have hLive : linkLiveBroadcasts s' = bs.val.take s'.broadcasts_len.val := by
    simpa [linkLiveBroadcasts, ← hp1Eq, Array.val_to_slice] using htake
  obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run StackEffect.Tx.linkMem s bs s' run
  obtain ⟨hLoopUsed, hLoopBc, hLoopBl, hLoopPts⟩ := loopRun_neighbours_exact hw.loopRun
  have htr := (trim_neighbours_effect StackEffect.Tx.linkMem w.afterLoop w.afterTrim).mp hw.trimCall
  have hwOut := hw.outEq
  generalize w.afterTrim = afterTrim at htr hwOut
  cases htr with
  | @ok rows used' hRowsRef hTrimLoop =>
    obtain ⟨hTrimLe, hTrimEmpty⟩ := trimLoop_bounds hTrimLoop
    have hRowsEq : rows = w.afterLoop.neighbours.to_slice := by
      change ok w.afterLoop.neighbours.to_slice = ok rows at hRowsRef
      exact (Library.ok_inj hRowsRef).symm
    subst hRowsEq
    have hOutNb : s'.neighbours = w.afterLoop.neighbours := by rw [hwOut]
    have hOutUsed : s'.neighbours_used = used' := by rw [hwOut]
    have hOutBc : s'.ipv4_broadcasts = w.placesBack w.places1 := by rw [hwOut]; exact hLoopBc
    have hOutBl : s'.broadcasts_len = w.broadcastsLen := by rw [hwOut]; exact hLoopBl
    have hBcastEq (addr : U32) :
        Link.broadcast4 StackEffect.Tx.linkMem s' addr =
        Link.broadcast4 StackEffect.Tx.linkMem
          { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } addr :=
      broadcast4_depends_only_on_bcasts hOutBc hOutBl
    have hPt : ∀ j (hj : j < 8),
        (j < s.neighbours_used.val →
          (Link.broadcast4 StackEffect.Tx.linkMem s'
            (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address = ok true →
            s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) = NO_NEIGHBOUR) ∧
          (Link.broadcast4 StackEffect.Tx.linkMem s'
            (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address = ok false →
            s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) =
            s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj))) ∧
        (s.neighbours_used.val ≤ j →
          s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) =
          s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)) := by
      intro j hj
      obtain ⟨_, hmid, hpost⟩ := hLoopPts j hj
      refine ⟨fun hjlt => ?_, fun hge => ?_⟩
      · obtain ⟨htr', hfa'⟩ := hmid (Nat.zero_le _) hjlt
        refine ⟨fun h1 => ?_, fun h1 => ?_⟩
        · have := htr' (by rw [← hBcastEq]; exact h1)
          simpa only [hOutNb] using this
        · have := hfa' (by rw [← hBcastEq]; exact h1)
          simpa only [hOutNb] using this
      · simpa only [hOutNb] using hpost hge
    have hLoopUsedVal : w.afterLoop.neighbours_used.val = s.neighbours_used.val :=
      congrArg UScalar.val hLoopUsed
    refine ⟨by rw [hblen, hplaces4], hLive, by rw [hOutUsed]; exact hTrimLe.trans (le_of_eq hLoopUsedVal),
      hPt, ?_, ?_⟩
    · intro j hj hlt hne
      have hltOld : j < s.neighbours_used.val :=
        Nat.lt_of_lt_of_le hlt (by rw [hOutUsed]; exact hTrimLe.trans (le_of_eq hLoopUsedVal))
      obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s' s'.ipv4_broadcasts.to_slice rfl
          (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address)
      cases r with
      | true =>
        have hClr := (hPt j hj).1 hltOld |>.1 hr
        rw [hClr] at hne; exact (hne (by unfold NO_NEIGHBOUR; rfl)).elim
      | false =>
        have hKept := (hPt j hj).1 hltOld |>.2 hr
        rw [hKept]; exact hr
    · intro j hj hlo hhi
      have hlen8 : w.afterLoop.neighbours.to_slice.val.length = 8 := by
        simp [Array.val_to_slice, w.afterLoop.neighbours.property]
      have h := hTrimEmpty j (by rw [hlen8]; exact hj) (by rw [← hOutUsed]; exact hlo) (by rw [hLoopUsedVal]; exact hhi)
      simpa only [hOutNb, Array.val_to_slice] using h

/-- Complete native characterization of `Link.set_ipv4_broadcasts` including
`ArpBroadcastsAgree` against the updated station config. -/
theorem link_set_ipv4_broadcasts_live_exact
    {s s' : StackDriven.LinkState} {bs : Slice U32}
    (cfg : _root_.Link.Station.Config)
    (run : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s') :
    s'.broadcasts_len.val = min bs.val.length (min s.broadcasts_capacity.val 4) ∧
    linkLiveBroadcasts s' = bs.val.take s'.broadcasts_len.val ∧
    ArpBroadcastsAgree s'
      { cfg with ipv4Broadcasts := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4 } ∧
    s'.neighbours_used.val ≤ s.neighbours_used.val ∧
    (∀ j (hj : j < 8),
      (j < s.neighbours_used.val →
        (Link.broadcast4 StackEffect.Tx.linkMem s'
          (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address = ok true →
          s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) = NO_NEIGHBOUR) ∧
        (Link.broadcast4 StackEffect.Tx.linkMem s'
          (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address = ok false →
          s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) =
          s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj))) ∧
      (s.neighbours_used.val ≤ j →
        s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) =
        s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj))) ∧
    (∀ j (hj : j < 8), j < s'.neighbours_used.val →
      (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).kept ≠ .Empty →
      Link.broadcast4 StackEffect.Tx.linkMem s'
        (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).address = ok false) ∧
    (∀ j (hj : j < 8), s'.neighbours_used.val ≤ j → j < s.neighbours_used.val →
      (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).kept = .Empty ∧
      (s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj)).«until» = 0#u64) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := link_set_ipv4_broadcasts_live_native run
  exact ⟨h1, h2, LinkLayerReceive.set_ipv4_broadcasts_agrees s s' cfg bs run, h3, h4, h5, h6⟩

private theorem loop1_returns_aux :
    ∀ (fuel : Nat) (cur : StackDriven.LinkState) (at_ : Usize),
      cur.neighbours_used.val ≤ 8 →
      cur.neighbours_used.val - at_.val ≤ fuel →
      ∃ final, SetIpv4BroadcastsLoopRun StackEffect.Tx.linkMem cur at_ final := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur at_ _ hfuel
    have hge : ¬ (at_ < cur.neighbours_used) := by intro h; have : at_.val < cur.neighbours_used.val := h; omega
    exact ⟨cur, .done hge⟩
  | succ k ih =>
    intro cur at_ hle8 hfuel
    by_cases hlt : at_ < cur.neighbours_used
    · have hltv : at_.val < cur.neighbours_used.val := hlt
      have hat8 : at_.val < 8 := by omega
      obtain ⟨entry, hidx, _⟩ := Library.ok_of_spec
        (Slice.index_usize_spec cur.neighbours.to_slice at_ (by simp [Array.val_to_slice, cur.neighbours.property]; exact hat8))
      obtain ⟨b, hb, _⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem cur cur.ipv4_broadcasts.to_slice rfl entry.address)
      obtain ⟨atNext, hadd, haddv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hNextVal : atNext.val = at_.val + 1 := by scalar_tac
      have hrem : cur.neighbours_used.val - atNext.val ≤ k := by omega
      cases b with
      | true =>
        let mid := forgottenHintLink cur at_
        obtain ⟨sUpd, hupd, _⟩ := Library.ok_of_spec
          (Slice.update_spec mid.neighbours.to_slice at_ NO_NEIGHBOUR
            (by simp [mid, forgottenHintLink, Array.val_to_slice, cur.neighbours.property]; exact hat8))
        have hnextLe : ({ mid with neighbours := arrayMutBack mid.neighbours sUpd } : StackDriven.LinkState).neighbours_used.val ≤ 8 := hle8
        obtain ⟨final, hrest⟩ := ih { mid with neighbours := arrayMutBack mid.neighbours sUpd } atNext hnextLe hrem
        exact ⟨final, .clear hlt rfl hidx hb (forget_neighbour_hint_eq StackEffect.Tx.linkMem cur at_) rfl hupd hadd hrest⟩
      | false =>
        obtain ⟨final, hrest⟩ := ih cur atNext hle8 hrem
        exact ⟨final, .keep hlt rfl hidx hb hadd hrest⟩
    · exact ⟨cur, .done hlt⟩

private theorem trim_loop_returns (rows : Slice Neighbour) (hlen : rows.val.length = 8) :
    ∀ (fuel : Nat) (i : Usize), i.val ≤ 8 → i.val ≤ fuel →
      ∃ iFinal, TrimNeighboursLoopRun rows i iFinal := by
  intro fuel
  induction fuel with
  | zero =>
    intro i _ hfuel
    have hi : i = 0#usize := UScalar.eq_of_val_eq (by change i.val = 0; omega)
    subst hi; exact ⟨0#usize, .zero⟩
  | succ k ih =>
    intro i hle8 hfuel
    by_cases hz : i = 0#usize
    · subst hz; exact ⟨0#usize, .zero⟩
    · have hpos : 0 < i.val := by
        cases h : i.val with
        | zero => exact (hz (UScalar.eq_of_val_eq h)).elim
        | succ _ => omega
      obtain ⟨iPrev, hsub, hsubv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      obtain ⟨last, hread, _⟩ := Library.ok_of_spec
        (Slice.index_usize_spec rows iPrev (by rw [Slice.length, hlen]; scalar_tac))
      cases hk : last.kept with
      | Empty =>
        by_cases hu : last.«until» = 0#u64
        · obtain ⟨iFinal, hrest⟩ := ih iPrev (by scalar_tac) (by scalar_tac)
          exact ⟨iFinal, .step hz hsub hread hk hu hrest⟩
        · exact ⟨i, .stopCooldown hz hsub hread hk hu⟩
      | Unresolved => exact ⟨i, .stopNonEmpty hz hsub hread (by rw [hk]; intro h; cases h)⟩
      | Resolved => exact ⟨i, .stopNonEmpty hz hsub hread (by rw [hk]; intro h; cases h)⟩

/-- `Link.set_ipv4_broadcasts` always succeeds on any `LinkState` with
`s.neighbours_used ≤ 8`. -/
theorem link_set_ipv4_broadcasts_returns
    (s : StackDriven.LinkState) (bs : Slice U32) (hle : s.neighbours_used.val ≤ 8) :
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' := by
  obtain ⟨places1, len, hcopy, _, _, _, _, _⟩ :=
    set_ipv4_broadcasts_loop0_spec s.broadcasts_capacity bs s.ipv4_broadcasts.to_slice 0#usize
  let sMid : StackDriven.LinkState :=
    { s with ipv4_broadcasts := arrayMutBack s.ipv4_broadcasts places1, broadcasts_len := len }
  obtain ⟨afterLoop, hloop⟩ := loop1_returns_aux 8 sMid 0#usize hle (by scalar_tac)
  have hLoopUsed := (loopRun_neighbours_exact hloop).1
  obtain ⟨used', htrimLoop⟩ :=
    trim_loop_returns afterLoop.neighbours.to_slice
      (by simp [Array.val_to_slice, afterLoop.neighbours.property])
      8 afterLoop.neighbours_used (by rw [hLoopUsed]; exact hle) (by rw [hLoopUsed]; exact hle)
  let afterTrim : StackDriven.LinkState := { afterLoop with neighbours_used := used' }
  have htrimCall : Link.trim_neighbours StackEffect.Tx.linkMem afterLoop = ok afterTrim :=
    (trim_neighbours_effect StackEffect.Tx.linkMem afterLoop afterTrim).mpr (.ok rfl htrimLoop)
  obtain ⟨due, hdue, _, _⟩ := LinkLayerArp.next_arp_spec afterTrim
  let w : SetIpv4BroadcastsWitness :=
    { places := s.ipv4_broadcasts.to_slice
      placesBack := arrayMutBack s.ipv4_broadcasts
      places1 := places1
      broadcastsLen := len
      afterLoop := afterLoop
      afterTrim := afterTrim
      arpDue := due }
  exact ⟨{ afterTrim with arp_due := due },
    set_ipv4_broadcasts_of_run StackEffect.Tx.linkMem s bs { afterTrim with arp_due := due } (w := w)
      ⟨rfl, hcopy, hloop, htrimCall, hdue, rfl⟩⟩

end SetIpv4BroadcastsNative

section ConcreteBroadcastChange

/-- Concrete directed IPv4 broadcast address (`10.0.0.255`): non-`U32.MAX`, low
two bits `= 3` (`0x0a0000ff &&& 3 = 3`). -/
def concreteDirectedBroadcast : U32 := 0x0a0000ff#u32

/-- First native-changing broadcast witness (matching `driven_bridges.rs`
`set_ipv4_broadcasts_changes_what_the_link_sends`): on any `LinkState` with
`broadcasts_capacity = 4`, `broadcasts_len = 0`, and `neighbours_used ≤ 8`,
`Link.set_ipv4_broadcasts` with `[10.0.0.255]` flips `broadcast4` strictly from
`false` to `true` at unchanged `now`, preserves `linkPendingReports` verbatim,
and clears + trims any live cached neighbour at `10.0.0.255`. -/
theorem native_broadcast_change_witness
    (s : StackDriven.LinkState)
    (hCap : s.broadcasts_capacity = 4#usize) (hLen0 : s.broadcasts_len = 0#usize)
    (hNbLe : s.neighbours_used.val ≤ 8) :
    let dir : U32 := concreteDirectedBroadcast
    let bs : Slice U32 := (Array.make 1#usize [dir] rfl).to_slice
    Link.broadcast4 StackEffect.Tx.linkMem s dir = ok false ∧
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧
      s'.now = s.now ∧
      s'.broadcasts_len = 1#usize ∧
      linkLiveBroadcasts s' = [dir] ∧
      Link.broadcast4 StackEffect.Tx.linkMem s' dir = ok true ∧
      linkPendingReports s' = linkPendingReports s ∧
      (s.neighbours_used = 1#usize →
        (s.neighbours.val[0]'(by rw [s.neighbours.property]; decide)).address = dir →
        s'.neighbours.val[0]'(by rw [s'.neighbours.property]; decide) = NO_NEIGHBOUR ∧
        s'.neighbours_used = 0#usize) := by
  intro dir bs
  have hNotMax : dir ≠ core.num.U32.MAX := by decide
  have hLow3 : (dir &&& 3#u32) = 3#u32 := by decide
  have hBefore : Link.broadcast4 StackEffect.Tx.linkMem s dir = ok false := by
    have h0 := LinkStationSend.broadcast4_zero_capacity StackEffect.Tx.linkMem s s.ipv4_broadcasts.to_slice rfl
      (Or.inl (by rw [hLen0]; rfl)) dir
    simpa [hNotMax] using h0
  obtain ⟨s', hrun⟩ := link_set_ipv4_broadcasts_returns s bs hNbLe
  obtain ⟨_, hnow, hrep⟩ := link_set_ipv4_broadcasts_keeps_parts hrun
  obtain ⟨hblen, hlive, _, hPts, _, _⟩ := link_set_ipv4_broadcasts_live_native hrun
  have hLen1 : s'.broadcasts_len = 1#usize := by
    apply UScalar.eq_of_val_eq
    have hbsLen : bs.val.length = 1 := by simp [bs, Array.val_to_slice, Array.make]
    rw [hblen, hbsLen, hCap]; rfl
  have hLive1 : linkLiveBroadcasts s' = [dir] := by
    rw [hlive, hLen1]; simp [bs, Array.val_to_slice, Array.make]
  have hAfter : Link.broadcast4 StackEffect.Tx.linkMem s' dir = ok true := by
    obtain ⟨r, hr, hiff⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s' s'.ipv4_broadcasts.to_slice rfl dir)
    have hmem : dir ∈ s'.ipv4_broadcasts.to_slice.val.take s'.broadcasts_len.val := by
      have : s'.ipv4_broadcasts.to_slice.val.take s'.broadcasts_len.val = [dir] := by
        simpa [linkLiveBroadcasts, Array.val_to_slice] using hLive1
      rw [this]; exact List.mem_singleton_self _
    have ht : r = true := hiff.mpr (Or.inr ⟨hLow3, hmem⟩)
    rw [hr, ht]
  refine ⟨hBefore, s', hrun, hnow, hLen1, hLive1, hAfter, hrep, ?_⟩
  intro hUsed1 hAddr0
  have hClr0 : s'.neighbours.val[0]'(by rw [s'.neighbours.property]; decide) = NO_NEIGHBOUR := by
    have h0 := (hPts 0 (by decide)).1 (by rw [hUsed1]; decide) |>.1
    rw [hAddr0] at h0
    exact h0 hAfter
  refine ⟨hClr0, ?_⟩
  obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run StackEffect.Tx.linkMem s bs s' hrun
  have hLoopUsed := (loopRun_neighbours_exact hw.loopRun).1
  have htr := (trim_neighbours_effect StackEffect.Tx.linkMem w.afterLoop w.afterTrim).mp hw.trimCall
  have hwOut := hw.outEq
  generalize w.afterTrim = afterTrim at htr hwOut
  cases htr with
  | @ok rows used' hRowsRef hTrimLoop =>
    have hRowsEq : rows = w.afterLoop.neighbours.to_slice := by
      change ok w.afterLoop.neighbours.to_slice = ok rows at hRowsRef
      exact (Library.ok_inj hRowsRef).symm
    subst hRowsEq
    have hOutNb : s'.neighbours = w.afterLoop.neighbours := by rw [hwOut]
    have hOutUsed : s'.neighbours_used = used' := by rw [hwOut]
    have hLoop1 : w.afterLoop.neighbours_used = 1#usize := hLoopUsed.trans hUsed1
    rw [hLoop1] at hTrimLoop
    cases hTrimLoop with
    | @stopNonEmpty _ iPrev last _ sub read nonEmpty =>
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
      have h0 : iPrev = 0#usize := UScalar.eq_of_val_eq (by cases Library.ok_inj (hv.symm.trans sub); exact hvv.1)
      subst h0
      have hLast : last = NO_NEIGHBOUR := by
        obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
          (Slice.index_usize_spec w.afterLoop.neighbours.to_slice 0#usize
            (by simp [Array.val_to_slice, w.afterLoop.neighbours.property]))
        cases Library.ok_inj (hv.symm.trans read)
        rw [hvv]; simpa [Array.val_to_slice, ← hOutNb] using hClr0
      rw [hLast] at nonEmpty; exact (nonEmpty (by unfold NO_NEIGHBOUR; rfl)).elim
    | @stopCooldown _ iPrev last _ sub read _ untilNz =>
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
      have h0 : iPrev = 0#usize := UScalar.eq_of_val_eq (by cases Library.ok_inj (hv.symm.trans sub); exact hvv.1)
      subst h0
      have hLast : last = NO_NEIGHBOUR := by
        obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
          (Slice.index_usize_spec w.afterLoop.neighbours.to_slice 0#usize
            (by simp [Array.val_to_slice, w.afterLoop.neighbours.property]))
        cases Library.ok_inj (hv.symm.trans read)
        rw [hvv]; simpa [Array.val_to_slice, ← hOutNb] using hClr0
      rw [hLast] at untilNz; exact (untilNz (by unfold NO_NEIGHBOUR; rfl)).elim
    | @step _ iPrev _ _ _ sub _ _ _ rest =>
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
      have h0 : iPrev = 0#usize := UScalar.eq_of_val_eq (by cases Library.ok_inj (hv.symm.trans sub); exact hvv.1)
      subst h0
      cases rest with
      | zero => exact hOutUsed
      | stopNonEmpty nz => exact (nz rfl).elim
      | stopCooldown nz => exact (nz rfl).elim
      | step nz => exact (nz rfl).elim

end ConcreteBroadcastChange

#print axioms link_advance_self_eq
#print axioms link_address4_native_frame
#print axioms link_set_ipv4_broadcasts_keeps_parts
#print axioms link_set_ipv4_broadcasts_live_native
#print axioms link_set_ipv4_broadcasts_live_exact
#print axioms link_set_ipv4_broadcasts_returns
#print axioms native_broadcast_change_witness

end StackGlue.Poll
