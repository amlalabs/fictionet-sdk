import RouterProofs.Effect.Interface.PlacesAsks
import RouterProofs.Top.BridgePlacesNdReady
import RouterProofs.Top.GluePlacesNdEmit
import LinkLayer.Effect.AskGoes

/-! # Router `RouterLink` `prepare` and `emit` combined totality, invariant, and clock

Discharges `Link::prepare` and `Link::emit` totality, `PlacesLinkInv`, and
clock bounds on `RouterLink` arenas. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

variable {x : PLink} {out : Slice U8}

private theorem places_write_request_ok (hinv : PlacesLinkInv x) (h42 : 42 ≤ out.length) :
    ∃ wrote l2 out', Link.write_request Effect.Places.placesMem x out = ok (wrote, l2, out') ∧
      PlacesLinkInv l2 ∧ l2.now = x.now := by
  unfold Link.write_request
  obtain ⟨w, hw⟩ := Effect.Interface.places_wanted_ok x x.now
  rw [hw, Std.bind_ok, Effect.Interface.places_neighbours_len_eq, Std.bind_ok]
  by_cases hnone : w = 8#usize
  · exact ⟨false, x, out, by simp [hnone], hinv, rfl⟩
  · obtain ⟨hwlt, -, nw, hnwget, asks⟩ := (Effect.Interface.places_wanted hw).resolve_left fun none_ => hnone none_.1
    have hsent3 := ((LinkEffect.asksNow_eq_true nw _).mp asks).2.2.1
    have h8n : x.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, x.neighbours.property]
    have h4a : x.addresses.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice, x.addresses.property]
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.neighbours.to_slice w (by omega))
    obtain ⟨⟨n1, put⟩, hmut, hn1v, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec x.neighbours.to_slice w (by omega))
    have hn1_eq : n1 = nw := by
      have hg : x.neighbours.val[w.val]? = some n1 := by
        rw [List.getElem?_eq_getElem (by rw [x.neighbours.property]; scalar_tac)]
        simpa [Array.val_to_slice] using congrArg some hn1v.symm
      exact Option.some.inj (hg.symm.trans hnwget)
    obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec
      (U8.add_spec (x := n1.sent) (y := 1#u8) (by rw [hn1_eq]; scalar_tac))
    obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.addresses.to_slice 0#usize (by scalar_tac))
    let t := LinkLayerState.arrayMutBack x.neighbours (put { n1 with kept := Kept.Unresolved, sent := i1, asked := .At x.now })
    obtain ⟨out1, hout1⟩ := places_write_arp_ok { x with neighbours := t }
      { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := i2 } out h42
    obtain ⟨due, hdue⟩ := Effect.Interface.places_rearm_arp_ok { x with neighbours := t }
    simp only [hnone, ↓reduceIte]
    change ∃ wrote l2 out', (do
      let s ← Array.Insts.CoreConvertAsRefSlice.as_ref x.neighbours
      let n ← Slice.index_usize s w
      let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut x.neighbours
      let (n1, put) ← Slice.index_mut_usize s1 w
      let i1 ← n1.sent + 1#u8
      let s2 ← Array.Insts.CoreConvertAsRefSlice.as_ref x.addresses
      let i2 ← Slice.index_usize s2 0#usize
      let t := back (put { n1 with kept := Kept.Unresolved, sent := i1, asked := .At x.now })
      let out1 ← Link.write_arp Effect.Places.placesMem { x with neighbours := t }
        { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := i2 } out
      let self1 ← Link.rearm_arp Effect.Places.placesMem { x with neighbours := t }
      ok (true, self1, out1)) = ok (wrote, l2, out') ∧ _
    dsimp only [t] at hout1 hdue
    exact ⟨true, { x with neighbours := t, arp_due := due }, out1,
      by simp only [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_mut_eq, hn, hmut, hi1,
        hi2, hout1, hdue, Std.bind_ok, Std.uncurry_apply_pair]; rfl,
      placesLinkInv_copy hinv, rfl⟩

/-- The frame owed first is read, and its length is that of an ARP frame or of a message of Neighbor Discovery. -/
private theorem places_owed_head_ok (hinv : PlacesLinkInv x) : ∃ item len,
    Slice.index_usize x.owed.to_slice x.owed_start = ok item ∧ Link.owed_len_of Effect.Places.placesMem item = ok len := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  obtain ⟨item, read, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.owed.to_slice x.owed_start
    (by simpa [Slice.length, Array.val_to_slice, x.owed.property] using hinv.owed_start_lt))
  cases item with
  | Arp _ => exact ⟨_, _, read, rfl⟩
  | Nd message =>
    obtain ⟨packet, measured⟩ := LinkLayerNdWire.ndwire_packet_len_spec message
    obtain ⟨len, sum, _⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := packet) (by have := measured.len_le; scalar_tac))
    exact ⟨_, len, read, by unfold Link.owed_len_of; dsimp only; rw [measured.run, Std.bind_ok, sum]⟩

/-- The frame owed first goes on a buffer of its length. -/
private theorem places_owed_ok (hinv : PlacesLinkInv x) (nd : LinkEffect.NdIdle Effect.Places.placesMem x out)
    (arp : LinkEffect.ArpIdle Effect.Places.placesMem x out) (some_ : x.owed_len ≠ 0#usize) {item : Owed} {len : Usize}
    (read : Slice.index_usize x.owed.to_slice x.owed_start = ok item)
    (measured : Link.owed_len_of Effect.Places.placesMem item = ok len) (size : out.length = len.val) :
    ∃ l2 out', LinkEffect.EmitSteps Effect.Places.placesMem x out l2 out' ∧ PlacesLinkInv l2 ∧ l2.now = x.now := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
  have pos : 0 < x.owed_len.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
  obtain ⟨first, l2, pop, -, -, frame⟩ := places_pop_owed_ok x 0#usize hinv.owed_start_lt hinv.owed_len_le pos
  obtain rfl : first = item := by
    cases (LinkEffect.pop_owed_effect Effect.Places.placesMem x 0#usize first l2).mp pop with
    | first _ asRef ringAt read' _ _ =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref x.owed = ok _ at asRef
      rw [LinkLayerState.array_as_ref_eq] at asRef
      obtain rfl := Library.ok_inj asRef
      have eight : Slice.len x.owed.to_slice = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, x.owed.property])
      rw [eight] at ringAt
      obtain ⟨place, at_, value⟩ := LinkLayerState.ring_at_spec x.owed_start 0#usize 8#usize hinv.owed_start_lt (by decide)
      obtain rfl := Library.ok_inj (at_.symm.trans ringAt)
      rw [show place = x.owed_start from UScalar.eq_of_val_eq
        (by rw [value]; simp [Nat.mod_eq_of_lt hinv.owed_start_lt])] at read'
      exact Library.ok_inj (read'.symm.trans read)
    | later other => exact absurd rfl other
  have goes {out'} (written : LinkEffect.OwedWritten Effect.Places.placesMem l2 out first out') :=
    LinkEffect.EmitSteps.owed nd arp some_ pop written
  suffices ∃ out', LinkEffect.OwedWritten Effect.Places.placesMem l2 out first out' from
    this.elim fun out' written => ⟨l2, out', goes written, (places_pop_owed_inv hinv pop).1, by rw [frame]⟩
  cases first with
  | Arp reply =>
    obtain rfl := Library.ok_inj measured
    exact places_write_arp_ok l2 reply out (by omega)
  | Nd message =>
    obtain ⟨packet, packed, sum⟩ := Library.bind_ok_inv measured
    have total := Library.add_val sum
    obtain ⟨headed, header, -, same⟩ := LinkLayerNdWire.write_header_spec out message.to l2.address IPV6 (by omega)
    obtain ⟨⟨body, back⟩, part, -, rest, -⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } headed (by dsimp only; omega))
    obtain ⟨written, write⟩ := places_ndwire_write_ok message l2.address body packed (by rw [rest]; dsimp only; omega)
    exact ⟨back written, headed, body, back, written, header, part, write, rfl⟩

/-- `emit` returns on a buffer that fits what goes. -/
private theorem places_emit_ok {ms : U64} (hinv : PlacesLinkInv x) (still : LinkEffect.advancedLink x ms = x)
    {len : Usize} (size : out.length = len.val)
    (nd : x.now ≥ x.due → ∃ ready, discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok ready ∧
      (ready ≠ 0#usize → len = ready))
    (rest : LinkEffect.NdIdle Effect.Places.placesMem x out → 42 ≤ len.val ∧
      (LinkEffect.ArpIdle Effect.Places.placesMem x out → x.owed_len ≠ 0#usize → ∃ item,
        Slice.index_usize x.owed.to_slice x.owed_start = ok item ∧ Link.owed_len_of Effect.Places.placesMem item = ok len)) :
    ∃ l2 out', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Effect.Places.placesMem x ms out =
      ok (l2, out') ∧ PlacesLinkInv l2 ∧ l2.now = x.now := by
  suffices ∃ l2 out', LinkEffect.EmitSteps Effect.Places.placesMem x out l2 out' ∧ PlacesLinkInv l2 ∧ l2.now = x.now by
    obtain ⟨l2, out', steps, kept⟩ := this
    exact ⟨l2, out', LinkEffect.emit_of_steps _ (by rw [still]; exact steps), kept⟩
  have arpFrom (idle : LinkEffect.NdIdle Effect.Places.placesMem x out) :
      ∃ l2 out', LinkEffect.EmitSteps Effect.Places.placesMem x out l2 out' ∧ PlacesLinkInv l2 ∧ l2.now = x.now := by
    obtain ⟨fits, head⟩ := rest idle
    have owedFrom (arp : LinkEffect.ArpIdle Effect.Places.placesMem x out) :
        ∃ l2 out', LinkEffect.EmitSteps Effect.Places.placesMem x out l2 out' ∧ PlacesLinkInv l2 ∧ l2.now = x.now := by
      by_cases none_ : x.owed_len = 0#usize
      · exact ⟨x, out, .nothing idle arp none_, hinv, rfl⟩
      · obtain ⟨_, read, measured⟩ := head arp none_
        exact places_owed_ok hinv idle arp none_ read measured size
    by_cases due : x.now ≥ x.arp_due
    · obtain ⟨wrote, l2, out', run, kept⟩ := places_write_request_ok hinv (size ▸ fits)
      obtain ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ := LinkEffect.write_request_framed run
      · exact ⟨l2, out', .arp idle due run, kept⟩
      · exact owedFrom fun _ => run
    · exact owedFrom fun now_ => absurd now_ due
  by_cases due : x.now ≥ x.due
  · obtain ⟨ready, asked, same⟩ := nd due
    obtain ⟨wrote, l2, out', run, kept⟩ := places_write_nd_ready_ok hinv asked fun some_ => same some_ ▸ size
    obtain ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ := LinkEffect.write_nd_ready_discovery run
    · exact ⟨l2, out', .nd due run, kept⟩
    · exact arpFrom fun _ => run
  · exact arpFrom fun now_ => absurd now_ due

private theorem places_prepare_arp_ok (hinv : PlacesLinkInv x) : ∃ header t,
    LinkEffect.PrepareArp Effect.Places.placesMem x.now x header t ∧ PlacesLinkInv t := by
  by_cases early : x.now < x.arp_due
  · exact ⟨none, x, .quiet early, hinv⟩
  · obtain ⟨header, t, run, kept, -⟩ := places_request_header_ok_inv_now x hinv
    exact ⟨header, t, .request early run, kept⟩

private theorem places_prepare_ask_ok (hinv : PlacesLinkInv x) : ∃ header t,
    LinkEffect.PrepareAsk Effect.Places.placesMem x header t ∧ PlacesLinkInv t := by
  by_cases due : x.now ≥ x.due
  · obtain ⟨len, ready⟩ := places_nd_ready_len_ok x x.now hinv
    by_cases some_ : len > 0#usize
    · exact ⟨_, x, .nd due ready some_, hinv⟩
    · obtain ⟨next, runs⟩ := places_next_due_ok x hinv.own_len_le
      obtain ⟨header, t, arp, kept⟩ := places_prepare_arp_ok (x := { x with due := next }) (placesLinkInv_copy hinv)
      exact ⟨header, t, .due due ready some_ runs arp, kept⟩
  · obtain ⟨header, t, arp, kept⟩ := places_prepare_arp_ok hinv
    exact ⟨header, t, .idle due arp, kept⟩

private theorem places_prepare_held_ok (hinv : PlacesLinkInv x) : ∃ t,
    LinkEffect.PrepareHeld Effect.Places.placesMem x t ∧ PlacesLinkInv t := by
  by_cases due : x.now ≥ x.due
  · obtain ⟨len, ready⟩ := places_nd_ready_len_ok x x.now hinv
    by_cases some_ : len > 0#usize
    · exact ⟨x, .nd due ready some_, hinv⟩
    · obtain ⟨next, runs⟩ := places_next_due_ok x hinv.own_len_le
      exact ⟨_, .due due ready some_ runs, placesLinkInv_copy hinv⟩
  · exact ⟨x, .idle due, hinv⟩

private theorem places_prepare_settle_ok (l : PLink) (ms : U64) (hinv : PlacesLinkInv l) : ∃ s1 s2 s3,
    LinkEffect.PrepareSettle Effect.Places.placesMem l ms s1 s2 s3 ∧ PlacesLinkInv s3 ∧
      s3.now = LinkEffect.advancedNow l.now ms := by
  have h1 : PlacesLinkInv (LinkEffect.advancedLink l ms) := placesLinkInv_copy hinv
  obtain ⟨s2, timers, h2, now2⟩ : ∃ s2, LinkEffect.PrepareTimers Effect.Places.placesMem (LinkEffect.advancedLink l ms) s2 ∧
      PlacesLinkInv s2 ∧ s2.now = LinkEffect.advancedNow l.now ms := by
    by_cases due : (LinkEffect.advancedLink l ms).now ≥ (LinkEffect.advancedLink l ms).due
    · obtain ⟨s2, run, kept⟩ := places_timers_ok_inv_now _ (LinkEffect.advancedLink l ms).now h1
      exact ⟨s2, .due due run, kept⟩
    · exact ⟨_, .early due, h1, rfl⟩
  by_cases owed : s2.owed_len > 0#usize
  · obtain ⟨s3, run, h3, now3⟩ := places_prune_owed_ok_inv_now s2 (LinkEffect.advancedLink l ms).now h2
    exact ⟨_, s2, s3, ⟨LinkEffect.advance_eq .., timers, .owed owed run⟩, h3, now3.trans now2⟩
  · exact ⟨_, s2, s2, ⟨LinkEffect.advance_eq .., timers, .empty owed⟩, h2, now2⟩

/-- `Link::prepare` returns and keeps `PlacesLinkInv`. -/
private theorem places_prepare_ok (l : PLink) (ms : U64) (hinv : PlacesLinkInv l) : ∃ o l',
    LinkEffect.PrepareRun Effect.Places.placesMem l ms o l' ∧ PlacesLinkInv l' ∧
      l'.now = LinkEffect.advancedNow l.now ms := by
  obtain ⟨s1, s2, s3, settle, h3, now3⟩ := places_prepare_settle_ok l ms hinv
  cases held : LinkEffect.deferredAt s3.deferred s3.now with
  | true =>
    obtain ⟨t, is, kept⟩ := places_prepare_held_ok h3
    exact ⟨none, t, .held settle held is, kept, by rw [is.with_due]; exact now3⟩
  | false =>
    obtain ⟨header, t, ask, kept⟩ := places_prepare_ask_ok h3
    have clock : t.now = LinkEffect.advancedNow l.now ms := by rw [ask.frame]; exact now3
    cases header with
    | some => exact ⟨_, t, .asks settle held ask, kept, clock⟩
    | none =>
      by_cases none_ : t.owed_len = 0#usize
      · exact ⟨none, t, .rest settle held ask none_, kept, clock⟩
      · obtain ⟨_, _, read, measured⟩ := places_owed_head_ok kept
        exact ⟨_, t, .owed settle held ask none_ (LinkLayerState.array_as_ref_eq _) read measured, kept, clock⟩

/-- What Neighbor Discovery has ready after `prepare_ask` is what it asked with. -/
theorem places_ask_ready {s : PLink} {header}
    (ask : LinkEffect.PrepareAsk Effect.Places.placesMem s header x) (due : x.now ≥ x.due) :
    ∃ ready, discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok ready ∧
      (ready ≠ 0#usize → ∃ own, header = some own ∧ own.len = ready) := by
  have frame := ask.frame
  have same {len} (run : discovery.Link.nd_ready_len Effect.Places.placesMem s s.now = ok len) :
      discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len := by
    rw [show x.now = s.now by rw [frame]]; exact nd_ready_len_same (by rw [frame]) run
  cases ask with
  | nd _ ready => exact ⟨_, ready, fun _ => ⟨_, rfl, rfl⟩⟩
  | due _ ready none_ => exact ⟨_, same ready, fun some_ => absurd (Nat.pos_of_ne_zero fun zero =>
      some_ (UScalar.eq_of_val_eq zero)) none_⟩
  | idle early arp => rw [arp.frame] at due; exact absurd due early

/-- `Link::prepare` followed by `Link::emit` (on a buffer of length `own.len`) is total,
preserves `PlacesLinkInv`, and respects the clock bound `≤ max l.now ms`. -/
theorem places_prepare_emit_ok_inv_now (l : PLink) (ms : U64) (hinv : PlacesLinkInv l) :
    ∃ o l',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Effect.Places.placesMem l ms = ok (o, l') ∧
      PlacesLinkInv l' ∧ l'.now.val ≤ max l.now.val ms.val ∧
      ∀ own, o = some own → ∀ (s : Slice U8), s.length = own.len.val →
        ∃ l2 s',
          Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            Effect.Places.placesMem l' ms s = ok (l2, s') ∧
          PlacesLinkInv l2 ∧ l2.now.val ≤ max l'.now.val ms.val := by
  obtain ⟨o, l', run, kept, clock⟩ := places_prepare_ok l ms hinv
  have still : LinkEffect.advancedLink l' ms = l' := by
    unfold LinkEffect.advancedLink
    rw [clock, LinkEffect.advancedNow_twice, ← clock]
  refine ⟨o, l', LinkEffect.prepare_of_run _ _ _ _ _ run, kept, clock ▸ places_advancedNow_le l.now ms,
    fun own is out size => ?_⟩
  subst is
  suffices ∃ l2 out', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Effect.Places.placesMem l' ms out =
      ok (l2, out') ∧ PlacesLinkInv l2 ∧ l2.now = l'.now by
    obtain ⟨l2, out', runs, kept', now_⟩ := this
    exact ⟨l2, out', runs, kept', now_ ▸ Nat.le_max_left _ _⟩
  cases run with
  | asks _ _ ask =>
    refine places_emit_ok kept still size (fun due => ?_) fun nd => ⟨?_, fun arp => absurd arp (ask.goes nd)⟩
    · obtain ⟨ready, asked, own_⟩ := places_ask_ready ask due
      exact ⟨ready, asked, fun some_ => by obtain ⟨_, ⟨⟩, same⟩ := own_ some_; exact same⟩
    · have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
      rw [ask.arp_len nd]; omega
  | @owed _ _ _ _ len _ item _ _ ask some_ whole read measured =>
    obtain rfl := Library.ok_inj ((LinkLayerState.array_as_ref_eq _).symm.trans whole)
    refine places_emit_ok kept still size (fun due => ?_) fun _ => ⟨?_, fun _ _ => ⟨item, read, measured⟩⟩
    · obtain ⟨ready, asked, own_⟩ := places_ask_ready ask due
      exact ⟨ready, asked, fun some_ => by obtain ⟨_, ⟨⟩, _⟩ := own_ some_⟩
    · have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
      have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
      cases item with
      | Arp _ => obtain rfl := Library.ok_inj measured; dsimp only; omega
      | Nd message =>
        obtain ⟨packet, packed, sum⟩ := Library.bind_ok_inv measured
        obtain ⟨_, long⟩ := LinkLayerNdWire.ndwire_packet_len_spec message
        obtain rfl := Library.ok_inj (packed.symm.trans long.run)
        have := long.len_ge
        have := Library.add_val sum
        dsimp only
        omega

end RouterProofs.Top
