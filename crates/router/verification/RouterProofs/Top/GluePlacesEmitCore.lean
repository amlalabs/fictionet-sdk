import RouterProofs.Top.GluePlacesWant
import LinkLayer.Effect.WhenIs
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Nd.Wire.Write

/-! # Router `RouterLink` `prepare` and `emit` totality, invariant, and clock proofs

Proves totality of `ndwire::write`, `Link::write_arp`, `Link::wanted`,
`discovery::Link::{ready_dad,ready_ns,ready_rs,nd_ready_len}`,
`Link::request_header`, `Link::prepare`, and `Link::emit` (under `prepare`'s
exact header length), together with `PlacesLinkInv` and clock preservation. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `ndwire::write` and `Link::write_arp` totality -/

/-- `ndwire::write` always returns when `p.length` equals `ndwire.packet_len out`. -/
theorem places_ndwire_write_ok (out : ndwire.NdOut) (data : Std.Array U8 6#usize)
    (p : Slice U8) {pl : Usize}
    (hpl : ndwire.packet_len out = ok pl) (hlen : p.length = pl.val) :
    ∃ p', ndwire.write out data p = ok p' := by
  obtain ⟨pl', pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec out
  obtain rfl := Library.ok_inj (hpl.symm.trans pl_post.run)
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
  have hp48 : 48 ≤ p.length := by rw [hlen]; exact pl_post.len_ge
  have hp88 : p.length ≤ 88 := by rw [hlen]; exact pl_post.len_le
  obtain ⟨arr, len, sl, opt_post⟩ := LinkLayerNdWire.option_slice_spec out data
  let env : fictionet_proto_link.ndp.Envelope :=
    { source := out.source, destination := out.destination,
      hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
      extension_length := 0#usize, security_overhead := 0#usize,
      checksum_destination := none }
  let ip : _root_.Link.Nd.IpFields :=
    ⟨LinkLayerState.ip6Of out.source, LinkLayerState.ip6Of out.destination, 255, [], 0, none⟩
  obtain ⟨r, hr, hrspec⟩ := LinkRfc.nd_put_message_rfc env out.header sl ip
    rfl rfl (by simp [ip, env, LinkWire.hop_limit_eq]) rfl rfl
  unfold ndwire.write ndwire.sent_envelope
  rw [opt_post.run, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, Std.bind_ok]
  rw [opt_post.sliced, Std.bind_ok]
  have hr' : fictionet_proto_link.ndp.PutMessage.new
      { source := out.source, destination := out.destination,
        hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
        extension_length := 0#usize, security_overhead := 0#usize,
        checksum_destination := none } out.header sl = ok r := hr
  rw [hr', Std.bind_ok]
  cases r with
  | Err _ =>
    obtain ⟨p', hp', _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec core.clone.CloneU8 p 0#u8 (by simp [liftFun1]))
    exact ⟨p', hp'⟩
  | Ok pm =>
    obtain ⟨W, _, ⟨R, hR0, hRstep⟩, -⟩ := hrspec
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := Slice.len p) (y := ndwire.IPV6_HEADER) (by rw [Slice.len_val, h40]; omega))
    obtain ⟨⟨s1, b1⟩, hidx1, _, hs1len, hb1⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := 0#usize, «end» := 4#usize } p (by decide) (by dsimp only; scalar_tac))
    obtain ⟨s3, hc1, _⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s1
      (core.num.U32.to_be_bytes 1610612736#u32).to_slice
      (by rw [hs1len]; simp only [Slice.length, Array.val_to_slice, (core.num.U32.to_be_bytes 1610612736#u32).property]; decide)
    let p1 := b1 s3
    have hp1len : p1.length = p.length := by
      have := hb1 s3; simp only [p1, this, Slice.length, Slice.setSlice!_val, List.length_setSlice!]
    obtain ⟨⟨s4, b2⟩, hidx2, _, hs4len, hb2⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := 4#usize, «end» := 6#usize } p1 (by decide) (by dsimp only; scalar_tac))
    let payload : U16 := UScalar.cast .U16 i1
    obtain ⟨s6, hc2, _⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s4
      (core.num.U16.to_be_bytes payload).to_slice
      (by rw [hs4len]; simp only [Slice.length, Array.val_to_slice, (core.num.U16.to_be_bytes payload).property]; decide)
    let p2 := b2 s6
    have hp2len : p2.length = p.length := by
      have := hb2 s6; simp only [p2, this, Slice.length, Slice.setSlice!_val, List.length_setSlice!]; exact hp1len
    obtain ⟨p3, hp3, hp3v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec p2 6#usize ndwire.ICMP6 (by scalar_tac))
    have hp3len : p3.length = p.length := by
      rw [hp3v]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hp2len
    obtain ⟨p4, hp4, hp4v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec p3 7#usize fictionet_proto_link.ndp.HOP_LIMIT (by scalar_tac))
    have hp4len : p4.length = p.length := by
      rw [hp4v]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hp3len
    obtain ⟨⟨s7, b3⟩, hidx3, _, hs7len, hb3⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := 8#usize, «end» := 24#usize } p4 (by decide) (by dsimp only; scalar_tac))
    obtain ⟨s9, hc3, _⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s7
      (core.num.U128.to_be_bytes out.source).to_slice
      (by rw [hs7len]; simp only [Slice.length, Array.val_to_slice, (core.num.U128.to_be_bytes out.source).property]; decide)
    let p5 := b3 s9
    have hp5len : p5.length = p.length := by
      have := hb3 s9; simp only [p5, this, Slice.length, Slice.setSlice!_val, List.length_setSlice!]; exact hp4len
    obtain ⟨⟨s10, b4⟩, hidx4, _, hs10len, hb4⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := 24#usize, «end» := 40#usize } p5 (by decide) (by dsimp only; scalar_tac))
    obtain ⟨s12, hc4, _⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s10
      (core.num.U128.to_be_bytes out.destination).to_slice
      (by rw [hs10len]; simp only [Slice.length, Array.val_to_slice, (core.num.U128.to_be_bytes out.destination).property]; decide)
    let p6 := b4 s12
    have hp6len : p6.length = p.length := by
      have := hb4 s12; simp only [p6, this, Slice.length, Slice.setSlice!_val, List.length_setSlice!]; exact hp5len
    obtain ⟨⟨s13, b5⟩, hidx5, _, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := ndwire.IPV6_HEADER } p6 (by dsimp only; rw [h40]; omega))
    obtain ⟨_, _, _, s14, hemit, -⟩ := hRstep pm W hR0 s13
    dsimp only [p1] at hidx2
    dsimp only [payload] at hc2
    dsimp only [p2] at hp3
    dsimp only [p5] at hidx4
    dsimp only [p6] at hidx5
    change fictionet_proto_link.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm s13 = _ at hemit
    exact ⟨b5 s14, by simp only [hi1, lift, core.slice.index.Slice.index_mut, hidx1, hc1, hidx2, hc2,
      hp3, hp4, hidx3, hc3, hidx4, hc4, hidx5, hemit, Std.bind_ok, Std.uncurry_apply_pair]⟩

/-- `Link::write_arp` always returns whenever `42 ≤ out.length`. -/
theorem places_write_arp_ok (s : PLink) (arp : ArpOut) (out : Slice U8) (h42 : 42 ≤ out.length) :
    ∃ out', Link.write_arp Effect.Places.placesMem s arp out = ok out' := by
  unfold Link.write_arp
  let toArr : Std.Array U8 6#usize := if arp.operation = 1#u16 then BROADCAST else arp.target_link
  have hto : (if arp.operation = 1#u16 then ok BROADCAST else ok arp.target_link) = ok toArr := by
    dsimp only [toArr]; split <;> rfl
  obtain ⟨out1, hw, _, hwlen⟩ := LinkLayerNdWire.write_header_spec out toArr s.address ARP (by omega)
  let spa := core.num.U32.to_be_bytes arp.sender
  let tpa := core.num.U32.to_be_bytes arp.target
  let req : fictionet_proto_link.arp.Request :=
    { hardware := 1#u16, protocol := IPV4, operation := arp.operation,
      sender_hardware := s.address.to_slice, sender_protocol := spa.to_slice,
      target_hardware := arp.target_link.to_slice, target_protocol := tpa.to_slice }
  obtain ⟨encOut, henc, henc_spec⟩ := LinkRfc.arp_encode_rfc req
  obtain ⟨i42, hi42, hi42v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := HEADER) (y := ARP_LEN) (by simp [LinkEffect.header_eq, ARP_LEN]; scalar_tac))
  have h42v : i42.val = 42 := by simp [LinkEffect.header_eq, ARP_LEN] at hi42v; exact hi42v
  have h14v : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  rw [hto, Std.bind_ok, hw, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  rw [henc, Std.bind_ok]
  cases encOut with
  | none =>
    rw [Std.bind_ok, hi42, Std.bind_ok]
    obtain ⟨⟨s4, back2⟩, hidx2, _, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := i42 } out1 (by dsimp only; omega))
    obtain ⟨s5, hfill, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8 (by simp [liftFun1]))
    exact ⟨back2 s5, by simp only [core.slice.index.Slice.index_mut, hidx2, hfill,
      Std.bind_ok, Std.uncurry_apply_pair]⟩
  | some emitter =>
    obtain ⟨_, _, R, hR0, hRstep⟩ := henc_spec
    obtain ⟨⟨s5, back1⟩, hidx1, _, _, hback1⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := HEADER, «end» := i42 } out1 (by dsimp only; scalar_tac) (by dsimp only; omega))
    obtain ⟨_, _, _, s6, hemit, -⟩ := hRstep emitter _ hR0 s5
    change fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
        (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
        (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
          fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
            fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit)))
        emitter s5 = _ at hemit
    have hblen : (back1 s6).length = out1.length := by
      have := hback1 s6; simp only [this, Slice.length, Slice.setSlice!_val, List.length_setSlice!]
    obtain ⟨⟨s4, back2⟩, hidx2, _, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := i42 } (back1 s6) (by dsimp only; omega))
    obtain ⟨s5', hfill, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8 (by simp [liftFun1]))
    exact ⟨back2 s5', by simp only [hi42, core.slice.index.Slice.index_mut, hidx1, hemit,
      hidx2, hfill, Std.bind_ok, Std.uncurry_apply_pair]⟩

/-! ## 2. `wanted`, `ready_{dad,ns,rs}`, `nd_ready_len`, `request_header` totality -/

theorem places_wanted_ok (s : PLink) (now : U64) :
    ∃ idx, Link.wanted Effect.Places.placesMem s now = ok idx ∧ idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.sent.val < 3) := by
  have h8 : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  have hloop : ∀ (m : Nat) (at_ : Usize), 8 - at_.val = m → at_.val ≤ 8 →
      ∃ idx, Link.wanted_loop Effect.Places.placesMem s.neighbours now 8#usize at_ = ok idx ∧ idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.sent.val < 3) := by
    intro m; induction m with
    | zero =>
      intro at_ hm hle
      exact ⟨8#usize, by rw [Link.wanted_loop.eq_1, ite_eq_right (by scalar_tac)], by decide,
        fun h => absurd h (by decide)⟩
    | succ m ih =>
      intro at_ hm hle
      have hlt : at_ < 8#usize := by scalar_tac
      obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
      obtain ⟨bp, hbp⟩ : ∃ bp, pending n.kept = ok bp := by unfold pending; cases n.kept <;> exact ⟨_, rfl⟩
      obtain ⟨bw, hbw⟩ : ∃ bw, (match n.want with | .No => ok false | .Yes => ok true) = ok bw := by
        cases n.want <;> exact ⟨_, rfl⟩
      obtain ⟨sp, hsp⟩ : ∃ sp, spaced n.asked now = ok sp :=
        ⟨_, LinkLayerArp.spaced_spec n.asked now⟩
      rw [Link.wanted_loop.eq_1, ite_eq_left hlt]
      change ∃ idx, (do
        let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
        let n ← Slice.index_usize sl at_
        let b ← pending n.kept
        let b1 ← match n.want with | .No => ok false | .Yes => ok true
        let b2 ← spaced n.asked now
        if ((b && b1) && (n.sent < ARP_ATTEMPTS)) && b2 then ok at_
        else do let at1 ← at_ + 1#usize; Link.wanted_loop Effect.Places.placesMem s.neighbours now 8#usize at1) = ok idx ∧ _
      simp only [LinkLayerState.array_as_ref_eq, hn, hbp, hbw, hsp, Std.bind_ok]
      by_cases hcond : ((bp && bw) && (n.sent < ARP_ATTEMPTS)) && sp
      · have hsent : n.sent.val < 3 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have := hcond.1.2; unfold ARP_ATTEMPTS at this; scalar_tac
        have hget : s.neighbours.val[at_.val]? = some n := by
          rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; scalar_tac)]
          simpa [Array.val_to_slice] using congrArg some hnv.symm
        exact ⟨at_, by rw [ite_eq_left hcond], hle, fun _ => ⟨n, hget, hsent⟩⟩
      · obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [ite_eq_right hcond, hat1, Std.bind_ok]
        exact ih at1 (by scalar_tac) (by scalar_tac)
  unfold Link.wanted
  rw [Effect.Interface.places_neighbours_len_eq, Std.bind_ok]
  by_cases h0 : s.addresses_len = 0#usize
  · exact ⟨8#usize, by simp [h0], by decide, fun h => absurd h (by decide)⟩
  · simp only [h0, ↓reduceIte]; exact hloop 8 0#usize rfl (by decide)

theorem places_ready_dad_ok (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ idx, discovery.Link.ready_dad Effect.Places.placesMem s now = ok idx ∧
      idx.val ≤ s.nd.own_len.val ∧
      (idx.val < s.nd.own_len.val → ∃ own, s.nd.own.val[idx.val]? = some own ∧
        own.dad.sent.val < (core.convert.num.FromU32U8.from s.nd.dad_transmits).val) := by
  obtain ⟨owned, howned, hlen⟩ := places_nd_owned_ok s.nd hinv.own_len_le
  have hloop : ∀ (m : Nat) (at_ : Usize), owned.length - at_.val = m → at_.val ≤ owned.length →
      ∃ idx, discovery.Link.ready_dad_loop now (core.convert.num.FromU32U8.from s.nd.dad_transmits)
        s.nd.retrans_ms owned at_ = ok idx ∧ idx.val ≤ owned.length ∧
        (idx.val < owned.length → ∃ own, owned.val[idx.val]? = some own ∧
          own.dad.sent.val < (core.convert.num.FromU32U8.from s.nd.dad_transmits).val) := by
    intro m; induction m with
    | zero =>
      intro at_ hm hle
      exact ⟨Slice.len owned, by rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)],
        by simp, fun h => by rw [Slice.len_val] at h; omega⟩
    | succ m ih =>
      intro at_ hm hle
      have hlt : at_ < Slice.len owned := by scalar_tac
      obtain ⟨own, hown, hownv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
      obtain ⟨be, hbe⟩ : ∃ be, elapsed now own.last s.nd.retrans_ms = ok be :=
        ⟨_, LinkLayerState.elapsed_spec now own.last s.nd.retrans_ms⟩
      obtain ⟨bw, hbw⟩ : ∃ bw, when_elapsed own.refused now s.nd.retrans_ms = ok bw :=
        ⟨_, LinkLayerState.when_elapsed_spec own.refused now s.nd.retrans_ms⟩
      rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left hlt, hown, Std.bind_ok, hbe, Std.bind_ok,
        hbw, Std.bind_ok]
      cases own.state with
      | Assigned | Duplicate =>
        obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by scalar_tac) (by scalar_tac)
      | Tentative =>
        simp only [Std.bind_ok, Bool.true_and]
        by_cases hcond : (decide (own.dad.sent < core.convert.num.FromU32U8.from s.nd.dad_transmits) &&
            ((decide (own.dad.sent = 0#u32) || be) && bw)) = true
        · have hsent : own.dad.sent.val < (core.convert.num.FromU32U8.from s.nd.dad_transmits).val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
          have hget : owned.val[at_.val]? = some own := by
            rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some hownv.symm
          exact ⟨at_, by rw [ite_eq_left hcond], hle, fun _ => ⟨own, hget, hsent⟩⟩
        · obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
          rw [ite_eq_right hcond, hat1, Std.bind_ok]
          exact ih at1 (by scalar_tac) (by scalar_tac)
  unfold discovery.Link.ready_dad
  obtain ⟨idx, hidx, hidxle, hidxprop⟩ := hloop owned.length 0#usize (by scalar_tac) (by scalar_tac)
  refine ⟨idx, by simp only [lift, howned, hidx, Std.bind_ok], by omega, fun hlt => ?_⟩
  obtain ⟨own, hget, hsent⟩ := hidxprop (by omega)
  have hval : owned.val = s.nd.own.val.take s.nd.own_len.val := by
    unfold nd.Nd.owned at howned
    have hle8 : s.nd.own_len.val ≤ s.nd.own.to_slice.length := by
      simp only [Slice.length, Array.val_to_slice, s.nd.own.property]
      have := hinv.own_len_le; scalar_tac
    change (do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sl
        { «end» := s.nd.own_len }) = ok owned at howned
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, hle8, ↓reduceIte, ok.injEq] at howned
    rw [← howned]; simp [Slice.from_val, List.slice, Array.val_to_slice]
  rw [hval, List.getElem?_take_of_lt hlt] at hget
  exact ⟨own, hget, hsent⟩

theorem places_ready_ns_ok (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ idx, discovery.Link.ready_ns Effect.Places.placesMem s now = ok idx ∧ idx.val ≤ 8 := by
  have h8 : s.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  have hloop : ∀ (m : Nat) (pl : Usize), 8 - pl.val = m → pl.val ≤ 8 →
      ∃ idx, discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
        s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
        s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len
        s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces
        s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at
        s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
        s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred
        s.last_deferral s.prior_deferral now 8#usize s.nd.cache.to_slice pl = ok idx ∧ idx.val ≤ 8 := by
    intro m; induction m with
    | zero =>
      intro pl hm hle
      exact ⟨8#usize, by rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)], by decide⟩
    | succ m ih =>
      intro pl hm hle
      have hlt : pl < 8#usize := by scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice pl (by omega))
      obtain ⟨b1, hb1⟩ : ∃ b1, when_elapsed n.ns_spaced_from now s.nd.retrans_ms = ok b1 :=
        ⟨_, LinkLayerState.when_elapsed_spec n.ns_spaced_from now s.nd.retrans_ms⟩
      rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
      cases n.want_ns with
      | Nothing =>
        dsimp only [discovery.Link.ns_ready]
        obtain ⟨pl1, hpl1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (by scalar_tac))
        have hneg : decide (¬ True) = false := by decide
        simp only [Std.bind_ok, hb1, hneg, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpl1]
        exact ih pl1 (by scalar_tac) (by scalar_tac)
      | Multicast | Unicast =>
        dsimp only [discovery.Link.ns_ready]
        have hpos : decide (¬ (false = true)) = true := by decide
        simp only [Std.bind_ok, hb1, hpos, Bool.and_true]
        by_cases hcond : ((n.address != 0#u128) && b1) = true
        · exact ⟨pl, by rw [ite_eq_left hcond], hle⟩
        · obtain ⟨pl1, hpl1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (by scalar_tac))
          rw [ite_eq_right hcond, hpl1, Std.bind_ok]
          exact ih pl1 (by scalar_tac) (by scalar_tac)
  unfold discovery.Link.ready_ns
  obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s.nd hinv.own_len_le
  change ∃ idx, (do
    let count ← nd.Nd.cache_len Effect.Places.placesMem s.nd
    let i ← nd.Nd.assigned_source Effect.Places.placesMem s.nd
    if i = 0#u128 then ok count
    else do
      let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
      discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
        s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
        s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len
        s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces
        s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at
        s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
        s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred
        s.last_deferral s.prior_deferral now count cache 0#usize) = ok idx ∧ idx.val ≤ 8
  simp only [Effect.Interface.places_cache_len_eq, hsrc, Std.bind_ok]
  by_cases h0 : src = 0#u128
  · exact ⟨8#usize, by simp [h0], by decide⟩
  · simp only [h0, ↓reduceIte, LinkLayerState.array_as_ref_eq, Std.bind_ok]
    exact hloop 8 0#usize rfl (by decide)

theorem places_ready_rs_ok (s : PLink) (now : U64) :
    ∃ b, discovery.Link.ready_rs Effect.Places.placesMem s now = ok b ∧
      (b = true → s.nd.solicitations.val < 3) := by
  unfold discovery.Link.ready_rs
  by_cases hstop : (s.nd.solicit_at = core.num.U64.MAX) || (s.nd.solicitations >= nd.MAX_RTR_SOLICITATIONS)
  · exact ⟨false, by rw [ite_eq_left hstop], by simp⟩
  · have hlt3 : s.nd.solicitations.val < 3 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hstop
      have := hstop.2; unfold nd.MAX_RTR_SOLICITATIONS at this; scalar_tac
    rw [ite_eq_right hstop]
    by_cases h0 : s.nd.solicitations = 0#u8
    · obtain ⟨b, hb⟩ : ∃ b, elapsed now s.nd.enabled_at s.nd.rs_delay = ok b :=
        ⟨_, LinkLayerState.elapsed_spec now s.nd.enabled_at s.nd.rs_delay⟩
      exact ⟨b, by rw [ite_eq_left h0, hb], fun _ => hlt3⟩
    · obtain ⟨b, hb⟩ : ∃ b, when_elapsed s.nd.last_rs now nd.RTR_SOLICITATION_INTERVAL_MS = ok b :=
        ⟨_, LinkLayerState.when_elapsed_spec s.nd.last_rs now nd.RTR_SOLICITATION_INTERVAL_MS⟩
      exact ⟨b, by rw [ite_eq_right h0, hb], fun _ => hlt3⟩

theorem places_nd_ready_len_ok (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ len, discovery.Link.nd_ready_len Effect.Places.placesMem s now = ok len := by
  unfold discovery.Link.nd_ready_len
  obtain ⟨dad, hdad, hdadle, _⟩ := places_ready_dad_ok s now hinv
  rw [hdad, Std.bind_ok]
  by_cases hd : dad < s.nd.own_len
  · have hlt8 : dad.val < 8 := by have := hinv.own_len_le; scalar_tac
    have h8 : s.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.own.property]
    obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.own.to_slice dad (by omega))
    obtain ⟨g, g_post⟩ := LinkLayerNdWire.solicited_node_spec o.address
    obtain ⟨m, hm, _⟩ := LinkLayerNdWire.group_link_spec g
    let probeOut : ndwire.NdOut :=
      { header := fictionet_proto_link.ndp.Header.NeighborSolicitation o.address,
        source := 0#u128, destination := g, «to» := m,
        option := if (o.nonce != 0#u64) = true then ndwire.LinkOption.Nonce else ndwire.LinkOption.Nothing,
        anycast_at := When.Never }
    have hprobe : discovery.dad_probe o = ok probeOut := LinkLayerNdWire.dad_probe_eq o g m g_post.run hm
    obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec probeOut
    obtain ⟨tot, htot, _⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by have := pl_post.len_le; simp [LinkEffect.header_eq]; scalar_tac))
    rw [ite_eq_left hd]
    have hasref :
        Effect.Places.placesMem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref s.nd.own =
          ok s.nd.own.to_slice :=
      LinkLayerState.array_as_ref_eq s.nd.own
    exact ⟨tot, by rw [hasref, Std.bind_ok, ho, Std.bind_ok, hprobe, Std.bind_ok, pl_post.run, Std.bind_ok, htot]⟩
  · simp only [hd, ↓reduceIte]
    obtain ⟨ns, hns, _⟩ := places_ready_ns_ok s now hinv
    rw [hns, Std.bind_ok, Effect.Interface.places_cache_len_eq, Std.bind_ok]
    by_cases hnslt : ns < 8#usize
    · have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
      have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
      obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
      obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i2) (y := 24#usize) (by scalar_tac))
      obtain ⟨i4, hi4, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i3) (y := 8#usize) (by scalar_tac))
      exact ⟨i4, by simp only [hnslt, ↓reduceIte, hi2, hi3, hi4, Std.bind_ok]⟩
    · simp only [hnslt, ↓reduceIte]
      obtain ⟨brs, hbrs, _⟩ := places_ready_rs_ok s now
      rw [hbrs, Std.bind_ok]
      cases brs with
      | false => exact ⟨0#usize, rfl⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s.nd hinv.own_len_le
        rw [hsrc, Std.bind_ok]
        have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
        have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
        obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
        obtain ⟨i4, hi4, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i3) (y := 8#usize) (by scalar_tac))
        by_cases h0 : src = 0#u128
        · obtain ⟨i5, hi5, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i4) (y := 0#usize) (by scalar_tac))
          exact ⟨i5, by simp only [h0, ↓reduceIte, hi3, hi4, hi5, Std.bind_ok]⟩
        · obtain ⟨i5, hi5, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i4) (y := 8#usize) (by scalar_tac))
          exact ⟨i5, by simp only [h0, ↓reduceIte, hi3, hi4, hi5, Std.bind_ok]⟩

theorem places_request_header_ok_inv_now (s : PLink) (hinv : PlacesLinkInv s) :
    ∃ o s', Link.request_header Effect.Places.placesMem s = ok (o, s') ∧
      PlacesLinkInv s' ∧ s'.now = s.now ∧
      (∀ own, o = some own → own.len = MIN_FRAME) := by
  unfold Link.request_header
  by_cases hlt : s.now < s.arp_due
  · exact ⟨none, s, by simp [hlt], hinv, rfl, fun _ h => nomatch h⟩
  · simp only [hlt, ↓reduceIte]
    obtain ⟨s1, hf, h1inv, h1now⟩ := places_fail_due_arp_ok_inv_now s s.now hinv
    obtain ⟨w, hw, _, _⟩ := places_wanted_ok s1 s.now
    rw [hf, Std.bind_ok, hw, Std.bind_ok, Effect.Interface.places_neighbours_len_eq, Std.bind_ok]
    by_cases hnone : w = 8#usize
    · obtain ⟨due, hdue⟩ := Effect.Interface.places_next_arp_ok s1
      obtain ⟨m1, hm1, _⟩ := LinkStationSend.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64)
          (by rw [show core.num.U64.MAX.val = 18446744073709551615 by simp [core.num.U64.MAX, U64.rMax]]; scalar_tac))
      obtain ⟨fp, hfp, _⟩ := places_free_place_ok s1 s.now
      simp only [hnone, ↓reduceIte, hdue, hm1, hfp, Std.bind_ok]
      split <;> exact ⟨none, _, rfl, placesLinkInv_copy h1inv, h1now, fun _ h => nomatch h⟩
    · exact ⟨some { len := MIN_FRAME, requested := (), least := 0#usize }, s1,
        by simp [hnone], h1inv, h1now, fun own h => by cases h; rfl⟩

end RouterProofs.Top
