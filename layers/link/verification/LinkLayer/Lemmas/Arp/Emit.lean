import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Receive.Read
import LinkLayer.Lemmas.StationSend

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `arp_header_bytes`, `write_arp_spec`, `eth_encodes_arp_frame`, `arp_reply_step`, `ArpPreservesNdAt`, `arp_failure_scan_runs`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-! ## Part 5: ARP wire emission (`write_arp`, owed reply, `request_header`, `write_request`) -/

theorem arp_header_bytes (dst src : _root_.Link.Eth.Mac) (d : _root_.Link.Bytes) :
    _root_.Link.Eth.header ⟨dst, src, none, .typed _root_.Link.Eth.etherTypeArp d⟩ =
      dst.toList ++ src.toList ++ (core.num.U16.to_be_bytes ARP).val.map _root_.Link.ofWire := by
  have e : (ARP : U16).val = _root_.Link.Eth.etherTypeArp := by simp [ARP, _root_.Link.Eth.etherTypeArp]
  simp only [_root_.Link.Eth.header, _root_.Link.Eth.Client.lengthType, List.append_nil,
    _root_.Link.u16, LinkStationSend.to_be16, e]

theorem write_arp_spec (s : ArrayLink) (arp : ArpOut) (out : Slice U8)
    (hlen : out.val.length = 60) :
    let pkt : _root_.Link.Arp.Packet :=
      ⟨1, 0x0800, arp.operation.val, s.address.val.map _root_.Link.ofWire,
        bytes4 arp.sender, arp.target_link.val.map _root_.Link.ofWire, bytes4 arp.target⟩
    let toArr : Std.Array U8 6#usize := if arp.operation = 1#u16 then BROADCAST else arp.target_link
    ∃ out', fictionet_layer_link.Link.write_arp Mem s arp out = ok out' ∧
      out'.val.length = 60 ∧
      out'.val.map _root_.Link.ofWire =
        _root_.Link.Eth.header ⟨macOf toArr, macOf s.address, none,
          .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes pkt)⟩ ++
        _root_.Link.Arp.bytes pkt ++ List.replicate 18 0 := by
  intro pkt toArr
  unfold fictionet_layer_link.Link.write_arp
  have hto_eq : (if arp.operation = 1#u16 then ok BROADCAST else ok arp.target_link) = ok toArr := by
    by_cases h : arp.operation = 1#u16 <;> simp [toArr, h]
  rw [hto_eq, Std.bind_ok]
  obtain ⟨out1, hout1, hout1v⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec out toArr s.address ARP (by simp [Slice.length, hlen]))
  rw [hout1, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  let spa := core.num.U32.to_be_bytes arp.sender
  let tpa := core.num.U32.to_be_bytes arp.target
  let req : fictionet_proto_link.arp.Request :=
    { hardware := 1#u16, protocol := IPV4, operation := arp.operation,
      sender_hardware := s.address.to_slice, sender_protocol := spa.to_slice,
      target_hardware := arp.target_link.to_slice, target_protocol := tpa.to_slice }
  have hpkt_eq : (⟨req.hardware.val, req.protocol.val, req.operation.val,
      req.sender_hardware.val.map _root_.Link.ofWire,
      req.sender_protocol.val.map _root_.Link.ofWire,
      req.target_hardware.val.map _root_.Link.ofWire,
      req.target_protocol.val.map _root_.Link.ofWire⟩ : _root_.Link.Arp.Packet) = pkt := by
    simp only [req, pkt, IPV4, Array.val_to_slice, spa, tpa, to_be_bytes4_eq]; rfl
  have hwf : _root_.Link.Arp.WellFormed pkt := by
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], ?_⟩
    · simp [pkt, s.address.property, arp.target_link.property]
    · simp [pkt, bytes4_length]
    · simp [pkt, s.address.property]
    · simp [pkt, bytes4_length]
    · have := arp.operation.hBounds; simp [UScalarTy.numBits] at this; exact this
  obtain ⟨encOut, henc, henc_spec⟩ := LinkRfc.arp_encode_rfc req
  rw [hpkt_eq] at henc_spec
  rw [henc, Std.bind_ok]
  cases encOut with
  | none =>
    exact absurd ⟨hwf, rfl⟩ (henc_spec (_root_.Link.Arp.bytes pkt))
  | some emitter =>
    obtain ⟨b, ⟨-, rfl⟩, R, hR0, hRstep⟩ := henc_spec
    obtain ⟨i42, hha, hi42v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := ARP_LEN) (by simp [HEADER, ARP_LEN]; scalar_tac))
    have hi42 : i42.val = 42 := by simp [HEADER, ARP_LEN] at hi42v; exact hi42v
    have hout1_len : out1.val.length = 60 := by
      rw [hout1v]; simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property, hlen]
    obtain ⟨⟨s5, back1⟩, hidx1, hs5v, hs5_len_eq, hback1⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := HEADER, «end» := i42 } out1
        (by simp [HEADER]; omega) (by simp [Slice.length, hout1_len]; omega))
    obtain ⟨n, done, e2, s6, hemit, hn, hs6v, -, -⟩ := hRstep emitter _ hR0 s5
    have hbs_len : (_root_.Link.Arp.bytes pkt).length = 28 := by
      simp [_root_.Link.Arp.bytes, pkt, s.address.property, arp.target_link.property, bytes4_length, _root_.Link.u16]
    have hs5_len : s5.val.length = 28 := by
      have : s5.length = 28 := by simp [HEADER, hi42] at hs5_len_eq; exact hs5_len_eq
      simpa [Slice.length] using this
    have hn28 : n.val = 28 := by rw [hn, hs5_len, List.length_map, hbs_len]; decide
    have hs6_eq : s6.val = (_root_.Link.Arp.bytes pkt).map _root_.Link.toWire := by
      rw [hs6v, hn28, List.take_of_length_le (by simp [hbs_len]),
          List.drop_of_length_le (by omega), List.append_nil]
    have hback1_val : (back1 s6).val = out1.val.take 14 ++ s6.val ++ out1.val.drop 42 := by
      rw [hback1 s6]
      have hss : (out1.setSlice! HEADER.val s6).val = out1.val.setSlice! HEADER.val s6.val := by
        simp [Slice.setSlice!]
      rw [hss, LinkStationSend.setSlice_eq out1.val s6.val HEADER.val (by simp [HEADER, hs6_eq, hbs_len, hout1_len])]
      simp [HEADER, hs6_eq, hbs_len, hout1_len]
    have hout2_len : (back1 s6).val.length = 60 := by
      rw [hback1_val, hs6_eq]; simp [hout1_len, hbs_len]
    obtain ⟨⟨s4, back2⟩, hidx2, hs4v, hs4_len_eq, hback2⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := i42 } (back1 s6) (by simp [Slice.length, hout2_len, hi42]))
    obtain ⟨s5', hfill, hs5'_len, hs5'v⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8
        (by simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone, WP.spec_ok]))
    have hs4_len : s4.val.length = 18 := by rw [hs4v, List.length_drop, hout2_len, hi42]
    have hback2_val : (back2 s5').val = (back1 s6).val.take 42 ++ List.replicate 18 0#u8 := by
      rw [hback2 s5', hs5'v]
      have hs4l : s4.length = 18 := by simpa [Slice.length] using hs4_len
      rw [hs4l, hi42, LinkStationSend.setSlice_eq (back1 s6).val (List.replicate 18 0#u8) 42 (by simp [hout2_len])]
      simp [hout2_len]
    have hidx1' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        out1 { start := HEADER, «end» := i42 } = ok (s5, back1) := hidx1
    have hidx2' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (back1 s6) { start := i42 } = ok (s4, back2) := hidx2
    have hemit' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
        (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
        (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
          fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
            fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5 =
        ok ((n, done), e2, s6) := hemit
    have hpart1 :
        (do let i ← HEADER + ARP_LEN
            let (s5', index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i }
            let (_, _, s6') ← fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
              (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5'
            ok (index_mut_back s6')) = ok (back1 s6) := by
      rw [hha, Std.bind_ok, hidx1', Std.bind_ok]
      change (do
        let (_, _, s6') ← fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
          (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
            fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5
        ok (back1 s6')) = ok (back1 s6)
      rw [hemit', Std.bind_ok]; rfl
    have hrun : (do
      let out2 ←
        (do let i ← HEADER + ARP_LEN
            let (s5', index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i }
            let (_, _, s6') ← fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
              (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5'
            ok (index_mut_back s6'))
      let i ← HEADER + ARP_LEN
      let (s4', index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out2 { start := i }
      let s5'' ← core.slice.Slice.fill core.clone.CloneU8 s4' 0#u8
      ok (index_mut_back s5'')) = ok (back2 s5') := by
      rw [hpart1, Std.bind_ok, hha, Std.bind_ok, hidx2', Std.bind_ok]
      change (do let s5'' ← core.slice.Slice.fill core.clone.CloneU8 s4 0#u8; ok (back2 s5'')) = ok (back2 s5')
      rw [hfill, Std.bind_ok]
    refine ⟨back2 s5', hrun, by rw [hback2_val]; simp [hout2_len], ?_⟩
    have htake14 : out1.val.take 14 = toArr.val ++ s.address.val ++ (core.num.U16.to_be_bytes ARP).val := by
      rw [hout1v, List.take_append_of_le_length (by simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property])]
      rw [List.take_of_length_le (by simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property])]
    have htake42 : (back1 s6).val.take 42 = out1.val.take 14 ++ s6.val := by
      rw [hback1_val, List.take_append_of_le_length (by simp [hout1_len, hs6_eq, hbs_len])]
      rw [List.take_of_length_le (by simp [hout1_len, hs6_eq, hbs_len])]
    rw [hback2_val, htake42, htake14, hs6_eq, arp_header_bytes, macOf_toList, macOf_toList]
    have hrt : (_root_.Link.Arp.bytes pkt).map (_root_.Link.ofWire ∘ _root_.Link.toWire) = _root_.Link.Arp.bytes pkt := by
      have hid : (_root_.Link.ofWire ∘ _root_.Link.toWire) = id := by funext x; cases x; rfl
      simp [hid]
    simp [List.map_append, List.map_map, hrt, List.map_replicate, _root_.Link.ofWire]

theorem eth_encodes_arp_frame (dst src : _root_.Link.Eth.Mac) (hsrc : _root_.Link.Eth.isGroup src = false)
    (pkt : _root_.Link.Arp.Packet) (hwf : _root_.Link.Arp.WellFormed pkt)
    (hlen28 : (_root_.Link.Arp.bytes pkt).length = 28) :
    let r : _root_.Link.Eth.Request := ⟨dst, src, none, .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes pkt)⟩
    let w := _root_.Link.Eth.header r ++ _root_.Link.Arp.bytes pkt ++ List.replicate 18 0
    _root_.Link.Eth.Encodes r w := by
  intro r w
  refine ⟨hsrc, ?_, ?_, ?_, ?_, ?_, ⟨List.replicate 18 0, ?_, rfl⟩⟩
  · simp [r, _root_.Link.Eth.header, _root_.Link.Eth.Client.data, _root_.Link.Eth.Client.lengthType,
      _root_.Link.Eth.FrameLimit.withoutFcs, _root_.Link.u16, hlen28]
  · intro d h; cases h
  · intro et d h
    simp only [r, _root_.Link.Eth.Client.typed.injEq] at h
    obtain ⟨rfl, -⟩ := h; decide
  · intro _ d h
    simp only [r, _root_.Link.Eth.Client.typed.injEq] at h
    exact absurd h.1 (by decide)
  · intro t h; cases h
  · simp [r, _root_.Link.Eth.padLengthOk, _root_.Link.Eth.minFrameNoFcs, _root_.Link.Eth.Client.data, hlen28]

/-- What `arp_reply_step` gives about `out'`, `r`. -/
structure ArpReplyStepPost (s : ArrayLink) (arp : ArpOut) (o : _root_.Link.Station.Owed) (out : Slice U8) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (r : _root_.Link.Eth.Request) : Prop where
  run : fictionet_layer_link.Link.write_arp Mem s arp out = ok out'
  out_len : out'.val.length = 60
  encodes : _root_.Link.Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r
      (out'.val.map _root_.Link.ofWire)

theorem arp_reply_step {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (arp : ArpOut) (o : _root_.Link.Station.Owed)
    (hrel : ArpOwedRel (s.address.val.map _root_.Link.ofWire) arp o)
    (out : Slice U8) (hout_len : out.val.length = 60) :
    ∃ out' r, ArpReplyStepPost s arp o out out' r := by
  obtain ⟨hop2, hrd1, hst_hw, hto_hw, hrp_pkt, hwf_req, hrecv⟩ := hrel
  obtain ⟨out', hw, hlen', hbytes⟩ := write_arp_spec s arp out hout_len
  have hnot1 : arp.operation ≠ 1#u16 := by rw [hop2]; decide
  simp only [hnot1, ↓reduceIte] at hbytes
  let pkt : _root_.Link.Arp.Packet :=
    ⟨1, 0x0800, 2, s.address.val.map _root_.Link.ofWire,
      bytes4 arp.sender, arp.target_link.val.map _root_.Link.ofWire, bytes4 arp.target⟩
  have hpkt_eq : o.reply.packet = pkt := hrp_pkt
  have hwf_rp : _root_.Link.Arp.WellFormed o.reply.packet := by
    rw [hpkt_eq]
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], by simp [pkt]⟩ <;>
      simp [pkt, s.address.property, arp.target_link.property, bytes4_length]
  have hlen28 : (_root_.Link.Arp.bytes o.reply.packet).length = 28 := by
    rw [hpkt_eq]
    simp [_root_.Link.Arp.bytes, pkt, s.address.property, arp.target_link.property, bytes4_length, _root_.Link.u16]
  let r : _root_.Link.Eth.Request :=
    ⟨macOf arp.target_link, macOf s.address, none,
      .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes o.reply.packet)⟩
  have hsrc_ind : _root_.Link.Eth.isGroup (macOf s.address) = false := by
    rw [← inv.station_mac]; exact c.station.recog.station_individual
  have hbytes' : out'.val.map _root_.Link.ofWire =
      _root_.Link.Eth.header r ++ _root_.Link.Arp.bytes o.reply.packet ++ List.replicate 18 0 := by
    simpa [r, hpkt_eq, pkt, hop2] using hbytes
  refine ⟨out', r, { run := hw, out_len := hlen', encodes := ?_ }⟩
  refine ⟨hrd1, hwf_req, hrecv, hwf_rp, ?_, ?_⟩
  · refine ⟨by rw [macOf_toList, hst_hw], rfl, by rw [macOf_toList, hto_hw], rfl⟩
  · rw [hbytes']
    exact eth_encodes_arp_frame (macOf arp.target_link) (macOf s.address) hsrc_ind o.reply.packet hwf_rp hlen28

abbrev ExhaustedArpRow (s : ArrayLink) : Prop :=
  ∃ n ∈ s.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes ∧ 3 ≤ n.sent.val

def requestHeaderAfterScan (s : ArrayLink) :
    Result (Option (fictionet_core.layer.Header fictionet_interface_frames.Device) × ArrayLink) := do
  let index ← fictionet_layer_link.Link.wanted Mem s s.now
  let count ← fictionet_layer_link.Link.neighbours_len Mem s
  if index = count then
    let due ← fictionet_layer_link.Link.next_arp Mem s
    let live ← fictionet_layer_link.Link.unheld_live Mem s s.now
    let next ← if (s.addresses_len = 0#usize) && live then
      let unheld ← when_ready_at s.unheld_since s.keep_ms
      let ready ← if unheld = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unheld
      if ready < due then ok ready else ok due
    else ok due
    let last ← core.num.U64.MAX - 1#u64
    let place ← fictionet_layer_link.Link.free_place Mem s s.now
    let capacity ← fictionet_layer_link.Link.neighbours_len Mem s
    if ((next = core.num.U64.MAX) && (s.now >= last)) && (place = capacity)
    then ok (none, { s with arp_due := last })
    else ok (none, { s with arp_due := next })
  else ok (some ⟨MIN_FRAME, (), 0#usize⟩, s)

abbrev ArpSilentAt (c : _root_.Link.Calls.Config) (now : U64)
    (es : List _root_.Link.Calls.Ev) : Prop :=
  ∀ e ∈ es, (_root_.Link.Calls.rfc c).below e = [] ∧
    (_root_.Link.Calls.rfc c).above e = [] ∧
    (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
    ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now.val)

/-- A silent ARP scan may append upper notices while preserving current IPv6 work. -/
def ArpPreservesNdAt (c : _root_.Link.Calls.Config) (now : U64)
    (before after : _root_.Link.Calls.State) : Prop :=
  before.nd.missedDeadline = false → ¬ before.nd.Overdue c now.val →
    after.nd = { before.nd with owedUp := after.nd.owedUp }

/-- What `arp_failure_scan_runs` gives about `es`, `q'`. -/
structure ArpFailureScanRunsPost (c : _root_.Link.Calls.Config) (now : U64) (before : ArrayLink) (after : ArrayLink) (q : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : ArpSilentAt c now es
  inv : StateInv c after q'
  frame : after = { before with
      neighbours := after.neighbours
      owed_up := after.owed_up
      owed_up_len := after.owed_up_len }
  nd_stable : ArpPreservesNdAt c now q q'

/-- Relate the native ordered failure scan to silent station events and queued notices. -/
theorem arp_failure_scan_runs {c : _root_.Link.Calls.Config} {now : U64}
    {index : Nat} {before after : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now index before after failed) :
    ∀ {q : _root_.Link.Calls.State}, StateInv c before q → before.now = now →
      ∃ es q', ArpFailureScanRunsPost c now before after q es q' := by
  induction scan with
  | done s =>
    intro q inv clock
    exact ⟨[], q, { runs := .nil rfl,
                    silent := by simp [ArpSilentAt],
                    inv := inv,
                    frame := rfl,
                    nd_stable := fun _ _ => rfl }⟩
  | skip _ _ _ ih =>
    intro q inv clock
    exact ih inv clock
  | @expire i s updated final row tail update _ ih =>
    intro q inv clock
    have member := List.mem_of_getElem? update.entry
    have three : row.sent.val = 3 := by rw [update.due.2.1]; unfold ARP_ATTEMPTS; rfl
    have attempted : 0 < row.sent.val := by omega
    obtain ⟨flush, q0, flushRun, quietFlush, _, inv0, fresh, ndFlush⟩ := inv.flush_expired_with_nd
    have absent : ¬ ∃ ea ∈ q0.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧ ea.1.spa = bytes4 row.address := by
      rintro ⟨entry, found, _, same⟩
      have stale := (inv0.nb_arp_waiting row member update.due.1).2 attempted entry found same
      have live := fresh entry found
      rw [inv0.clock_eq, inv0.station_timeout] at live
      omega
    obtain ⟨wanted, history⟩ := (inv0.nb_arp_attempts row member update.due.1).2 attempted
    obtain ⟨step, inv1, _, _⟩ := arpFailureUpdate_step inv0 update clock wanted history absent
    have clock' : updated.now = now := by rw [update.fields]; exact clock
    let failedState : _root_.Link.Calls.State :=
      { q0 with
        failed4 := (bytes4 row.address, min (2 ^ 64 - 1) (q0.arp.clock + 3000)) ::
          q0.failed4.filter (fun entry => entry.1 != bytes4 row.address)
        nd := { q0.nd with owedUp := q0.nd.owedUp ++ [.unreachable (bytes4 row.address)] } }
    have failedInv : StateInv c updated failedState := inv1
    obtain ⟨rest, q', restRun, quietRest, inv', frame, ndRest⟩ := ih failedInv clock'
    let ev : _root_.Link.Calls.Ev := .arpResolutionFailed (bytes4 row.address)
    have prefixRun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (flush ++ [ev]) _ :=
      .snoc flushRun step
    refine ⟨(flush ++ [ev]) ++ rest, q', { runs := runs_append prefixRun restRun,
                                           silent := ?_,
                                           inv := inv',
                                           frame := ?_,
                                           nd_stable := ?_ }⟩
    · intro event found
      rcases List.mem_append.mp found with first | suffix
      · rcases List.mem_append.mp first with earlier | current
        · obtain ⟨below, above, up, down, time⟩ := quietFlush event earlier
          exact ⟨below, above, up, down, Or.inr (by rw [time, inv.clock_eq, clock])⟩
        · simp only [List.mem_singleton] at current
          subst event
          exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      · exact quietRest event suffix
    · calc
        final = { updated with
          neighbours := final.neighbours
          owed_up := final.owed_up
          owed_up_len := final.owed_up_len } := frame
        _ = _ := by rw [update.fields]

    · intro missed overdue
      have ndSame : q0.nd = q.nd := ndFlush missed (by rwa [inv.clock_eq, clock])
      have failedFrame : failedState.nd = { q.nd with owedUp := failedState.nd.owedUp } := by
        have beforeFlush : failedState.nd = { q0.nd with owedUp := failedState.nd.owedUp } := rfl
        rw [beforeFlush]
        conv_rhs => rw [← ndSame]
      have missed' : failedState.nd.missedDeadline = false := by rw [failedFrame]; exact missed
      have overdue' : ¬ failedState.nd.Overdue c now.val := by rw [failedFrame]; exact overdue
      rw [ndRest missed' overdue', failedFrame]

theorem arp_failure_scan_finished {now : U64} {index : Nat}
    {before after : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now index before after failed) :
    before.owed_up_len.val ≤ after.owed_up_len.val ∧
      (∀ j < index, after.neighbours.val[j]? = before.neighbours.val[j]?) ∧
      (after.owed_up_len.val < 32 → ∀ j ≥ index, ∀ row,
        after.neighbours.val[j]? = some row → ¬ ArpFailureDue row now) := by
  induction scan with
  | done s =>
    refine ⟨Nat.le_refl _, fun _ _ => rfl, fun _ j outside row read => ?_⟩
    have within := (List.getElem?_eq_some_iff.mp read).1
    rw [nb_len_8] at within
    omega
  | @skip i s final row skipped found blocked _ ih =>
    refine ⟨ih.1, fun j before => ih.2.1 j (by omega), ?_⟩
    intro room j visited r read
    by_cases same : j = i
    · subst j
      have old := ih.2.1 i (by omega)
      rw [old, found] at read
      obtain rfl := Option.some.inj read
      rcases blocked with full | stillWaiting
      · have length := ih.1
        omega
      · exact stillWaiting
    · exact ih.2.2 room j (by omega) r read
  | @expire i s updated final row failed update _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · have count := update.length
      have later := ih.1
      omega
    · intro j before
      rw [ih.2.1 j (by omega), update.neighbours, List.getElem?_set_ne (by omega : i ≠ j)]
    · intro room j visited r read
      by_cases same : j = i
      · subst j
        have old := ih.2.1 i (by omega)
        have within := (List.getElem?_eq_some_iff.mp update.entry).1
        rw [old, update.neighbours, List.getElem?_set_self within] at read
        obtain rfl := Option.some.inj read
        intro stillDue
        cases stillDue.1
      · exact ih.2.2 room j (by omega) r read

theorem request_spacing_append (l : List Nat) (t : Nat)
    (hpre : _root_.Link.Arp.RequestSpacing l) (h : ∀ x ∈ l, x + 1000 ≤ t) :
    _root_.Link.Arp.RequestSpacing (l ++ [t]) := by
  unfold _root_.Link.Arp.RequestSpacing at hpre ⊢
  rw [List.pairwise_append]
  refine ⟨hpre, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  simp only [List.mem_singleton] at hy
  subst hy
  exact h x hx

/-! ## Part 6: ARP request emission, `learn`, and `arp` reception -/

theorem bytes4_ne_broadcast {a : U32} (h : a ≠ core.num.U32.MAX) :
    bytes4 a ≠ [255, 255, 255, 255] := by
  intro heq
  apply h
  apply bytes4_inj
  rw [heq]
  decide

theorem bytes4_not_multicast {a : U32} (h : a.val / 2 ^ 28 ≠ 14) :
    ¬ ∃ x y z w : UInt8, bytes4 a = [x, y, z, w] ∧ x.toNat / 16 = 14 := by
  rintro ⟨x, y, z, w, heq, h14⟩
  have h0 : (bytes4 a)[0]? = some x := by rw [heq]; rfl
  have hval : (bytes4 a)[0]? = some (_root_.Link.ofWire (Wire.byte (a.val / 256 ^ 3))) := by
    simp [bytes4, Wire.beBytes]
  rw [hval] at h0
  have hx : x = _root_.Link.ofWire (Wire.byte (a.val / 256 ^ 3)) := (Option.some.inj h0).symm
  have ha : a.val < 2 ^ 32 := by have := a.hBounds; simp [UScalarTy.numBits] at this; exact this
  have hdiv : a.val / 256 ^ 3 < 256 := by omega
  have hxnat : x.toNat = a.val / 256 ^ 3 := by
    rw [hx]
    change (Wire.byte (a.val / 256 ^ 3)).val = _
    rw [Wire.byte_val, Nat.mod_eq_of_lt hdiv]
  rw [hxnat] at h14
  apply h
  omega

theorem bytes4_from_be_bytes (b : Std.Array U8 4#usize) :
    bytes4 (core.num.U32.from_be_bytes b) = b.val.map _root_.Link.ofWire := by
  have hlen : b.val.length = 4 := b.property
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3 : U8, b.val = [b0, b1, b2, b3] := by
    cases h : b.val with
    | nil => simp [h] at hlen
    | cons x0 r0 => cases r0 with
      | nil => simp [h] at hlen
      | cons x1 r1 => cases r1 with
        | nil => simp [h] at hlen
        | cons x2 r2 => cases r2 with
          | nil => simp [h] at hlen
          | cons x3 r3 => cases r3 with
            | nil => exact ⟨x0, x1, x2, x3, rfl⟩
            | cons _ _ => simp [h] at hlen
  have hbe : (core.num.U32.from_be_bytes b).val =
      b0.val * 256 ^ 3 + b1.val * 256 ^ 2 + b2.val * 256 + b3.val := by
    have hstep : ∀ (w : Nat) (x : BitVec 8) (y : BitVec w),
        (BitVec.setWidth (8 + w) x ||| (BitVec.setWidth (8 + w) y <<< 8)).toNat =
        y.toNat * 256 + x.toNat := by
      intro w x y
      have hx : x.toNat < 2 ^ 8 := x.isLt
      have hy : y.toNat < 2 ^ w := y.isLt
      have h1 : (BitVec.setWidth (8 + w) x).toNat = x.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ 8 + w)))]
      have h2 : (BitVec.setWidth (8 + w) y <<< 8).toNat = y.toNat * 2 ^ 8 := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : w ≤ 8 + w))),
          Nat.shiftLeft_eq]
        have hlt : y.toNat * 2 ^ 8 < 2 ^ (8 + w) := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ 8)]; exact Nat.mul_lt_mul_of_pos_right hy (by decide)
        rw [Nat.mod_eq_of_lt hlt]
      rw [BitVec.toNat_or, h1, h2, Nat.or_comm, nat_mul_pow_or_add 8 y.toNat x.toNat hx]; rfl
    have hbv : (core.num.U32.from_be_bytes b).bv =
        (BitVec.fromBEBytes (b.val.map U8.bv)).cast (by simp) := rfl
    have hval := congrArg BitVec.toNat hbv
    change (core.num.U32.from_be_bytes b).val = (BitVec.fromBEBytes (b.val.map U8.bv)).toNat at hval
    rw [hval, hb]
    simp only [BitVec.fromBEBytes, BitVec.toNat_cast, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have hle4 : (BitVec.fromLEBytes [b3.bv, b2.bv, b1.bv, b0.bv]).toNat =
        b0.bv.toNat * 256 ^ 3 + b1.bv.toNat * 256 ^ 2 + b2.bv.toNat * 256 + b3.bv.toNat := by
      have h0 : (BitVec.fromLEBytes ([] : List (BitVec 8))).toNat = 0 := rfl
      have h1 : (BitVec.fromLEBytes [b0.bv]).toNat = b0.bv.toNat := by
        unfold BitVec.fromLEBytes
        have h := hstep 0 b0.bv (BitVec.fromLEBytes [])
        rw [h0] at h; exact h.trans (by omega)
      have h2 : (BitVec.fromLEBytes [b1.bv, b0.bv]).toNat = b0.bv.toNat * 256 + b1.bv.toNat := by
        unfold BitVec.fromLEBytes
        have h := hstep 8 b1.bv (BitVec.fromLEBytes [b0.bv])
        rw [h1] at h; exact h
      have h3 : (BitVec.fromLEBytes [b2.bv, b1.bv, b0.bv]).toNat =
          b0.bv.toNat * 256 ^ 2 + b1.bv.toNat * 256 + b2.bv.toNat := by
        unfold BitVec.fromLEBytes
        have h := hstep 16 b2.bv (BitVec.fromLEBytes [b1.bv, b0.bv])
        rw [h2] at h; exact h.trans (by omega)
      unfold BitVec.fromLEBytes
      have h := hstep 24 b3.bv (BitVec.fromLEBytes [b2.bv, b1.bv, b0.bv])
      rw [h3] at h; exact h.trans (by omega)
    exact hle4
  have hbn : Wire.beNat [b0, b1, b2, b3] = (core.num.U32.from_be_bytes b).val := by
    simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, hbe]
    omega
  unfold bytes4
  rw [hb, ← hbn]
  have hbb := Wire.beBytes_beNat [b0, b1, b2, b3]
  simp only [List.length_cons, List.length_nil] at hbb
  rw [hbb]

theorem arp_decode_spans (sl : Slice U8) (decoded : fictionet_proto_link.arp.Decoded)
    (hdec : fictionet_proto_link.arp.decode sl = ok (.Ok decoded)) :
    let pkt : _root_.Link.Arp.Packet :=
      { hrd := (core.num.U16.from_be_bytes decoded.header.hardware).val
        pro := (core.num.U16.from_be_bytes decoded.header.protocol).val
        op := (core.num.U16.from_be_bytes decoded.header.operation).val
        sha := ((sl.val.drop decoded.sender_hardware.start.val).take
          (decoded.sender_hardware.end.val - decoded.sender_hardware.start.val)).map _root_.Link.ofWire
        spa := ((sl.val.drop decoded.sender_protocol.start.val).take
          (decoded.sender_protocol.end.val - decoded.sender_protocol.start.val)).map _root_.Link.ofWire
        tha := ((sl.val.drop decoded.target_hardware.start.val).take
          (decoded.target_hardware.end.val - decoded.target_hardware.start.val)).map _root_.Link.ofWire
        tpa := ((sl.val.drop decoded.target_protocol.start.val).take
          (decoded.target_protocol.end.val - decoded.target_protocol.start.val)).map _root_.Link.ofWire }
    _root_.Link.Arp.decode (sl.val.map _root_.Link.ofWire) = .ok pkt ∧
    _root_.Link.Arp.WellFormed pkt ∧
    pkt.sha.length = decoded.header.hardware_len.val ∧
    pkt.spa.length = decoded.header.protocol_len.val ∧
    decoded.sender_hardware.start.val + decoded.header.hardware_len.val ≤ sl.val.length ∧
    decoded.sender_hardware.end.val - decoded.sender_hardware.start.val = decoded.header.hardware_len.val ∧
    decoded.sender_protocol.start.val + decoded.header.protocol_len.val ≤ sl.val.length ∧
    decoded.sender_protocol.end.val - decoded.sender_protocol.start.val = decoded.header.protocol_len.val ∧
    decoded.target_protocol.start.val + decoded.header.protocol_len.val ≤ sl.val.length ∧
    decoded.target_protocol.end.val - decoded.target_protocol.start.val = decoded.header.protocol_len.val := by
  intro pkt
  have hrf := LinkRfc.arp_decode_rfc sl
  obtain ⟨out, hout, heq⟩ := hrf
  rw [hdec, ok.injEq] at hout; subst hout
  have hok : _root_.Link.Arp.decode (sl.val.map _root_.Link.ofWire) = .ok pkt := heq.symm
  -- Also extract exact span positions from `LinkArpDecode.header_spec` and `decode_after_header`
  by_cases h8 : sl.val.length < 8
  · simp [_root_.Link.Arp.decode, h8] at hok
  · have hh : fictionet_proto_link.arp.header sl = ok (.Ok (LinkArpHeader.headerValue sl.val)) := by
      simpa [h8] using LinkArpDecode.header_spec sl
    let h := LinkArpHeader.headerValue sl.val
    let hw := UScalar.cast .Usize h.hardware_len
    let pr := UScalar.cast .Usize h.protocol_len
    have hhw : h.hardware_len.val ≤ 255 := by scalar_tac
    have hpr : h.protocol_len.val ≤ 255 := by scalar_tac
    have hm : 1028 ≤ Usize.max := by scalar_tac
    obtain ⟨sp, hsp, hspv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := 8#usize) (y := hw) (by scalar_tac))
    obtain ⟨th, hth, hthv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := sp) (y := pr) (by scalar_tac))
    obtain ⟨tp, htp, htpv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := th) (y := hw) (by scalar_tac))
    obtain ⟨fin, hfin, hfinv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := tp) (y := pr) (by scalar_tac))
    have hdec2 := hdec
    unfold fictionet_proto_link.arp.decode at hdec2
    simp only [hh, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at hdec2
    change (do
      let sp' ← 8#usize + hw
      let th' ← sp' + pr
      let tp' ← th' + hw
      let fin' ← tp' + pr
      if sl.len < fin' then ok (core.result.Result.Err fictionet_proto_link.arp.Error.Truncated)
      else ok (core.result.Result.Ok ⟨h, ⟨8#usize, sp'⟩, ⟨sp', th'⟩, ⟨th', tp'⟩, ⟨tp', fin'⟩⟩)) = ok (core.result.Result.Ok decoded) at hdec2
    rw [hsp, Std.bind_ok, hth, Std.bind_ok, htp, Std.bind_ok, hfin, Std.bind_ok] at hdec2
    have hge : ¬ (sl.len < fin) := by
      intro hc; rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ok.injEq] at hdec2; cases hdec2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq, core.result.Result.Ok.injEq] at hdec2
    subst hdec2
    have hhwv : hw.val = h.hardware_len.val := by scalar_tac
    have hprv : pr.val = h.protocol_len.val := by scalar_tac
    have h8v : (8#usize).val = 8 := rfl
    have hsl_ge : fin.val ≤ sl.val.length := by
      have h1 : ¬ (sl.len.val < fin.val) := fun hc => hge (by scalar_tac)
      have h2 : sl.len.val = sl.val.length := rfl
      omega
    have hwf : _root_.Link.Arp.WellFormed pkt := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [pkt]; omega
      · simp [pkt]; omega
      · simp [pkt]; omega
      · simp [pkt]; omega
      · have := (core.num.U16.from_be_bytes h.hardware).hBounds; simp [pkt, UScalarTy.numBits] at *; exact this
      · have := (core.num.U16.from_be_bytes h.protocol).hBounds; simp [pkt, UScalarTy.numBits] at *; exact this
      · have := (core.num.U16.from_be_bytes h.operation).hBounds; simp [pkt, UScalarTy.numBits] at *; exact this
    refine ⟨hok, hwf, ?_, ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · simp [pkt]; omega
    · simp [pkt]; omega

theorem stamp_false (p : _root_.Link.Arp.Packet) (t : Nat) (old : List (_root_.Link.Arp.Entry × Nat)) :
    _root_.Link.Station.stamp False p t old (old.map (·.1)) = old := by
  unfold _root_.Link.Station.stamp
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_mapIdx, List.getElem_map, false_and, ↓reduceIte, List.getElem?_eq_getElem h2,
      Option.map_some, Option.getD_some]

/-- Combined I/O projections for an ARP step surrounded by silent runs. -/
structure ArpRunsSidesPost (c : _root_.Link.Calls.Config) (es1 es2 : List _root_.Link.Calls.Ev)
    (ev : _root_.Link.Calls.Ev) (now : Nat) (b : _root_.Link.Bytes) : Prop where
  below_eq : ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).below) = [.frame b]
  above_nil : ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).above) = []
  up_nil : ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).up) = []
  down_nil : ((es1 ++ [ev] ++ es2).flatMap (_root_.Link.Calls.rfc c).down) = []
  time_ok : ∀ e ∈ es1 ++ [ev] ++ es2,
    (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now

/-- What the events of an ARP reception show at the sides: the flushes
before it, the reception itself, and the hold-back after it. -/
theorem arp_runs_sides {c : _root_.Link.Calls.Config} {es1 es2 : List _root_.Link.Calls.Ev}
    {ev : _root_.Link.Calls.Ev} {now : Nat} {b : _root_.Link.Bytes}
    (h1 : ∀ e ∈ es1,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = some now)
    (h2 : ∀ e ∈ es2,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = none)
    (hb : (_root_.Link.Calls.rfc c).below ev = [.frame b]) (ha : (_root_.Link.Calls.rfc c).above ev = [])
    (hu : (_root_.Link.Calls.rfc c).up ev = []) (hd : (_root_.Link.Calls.rfc c).down ev = [])
    (ht : (_root_.Link.Calls.rfc c).time ev = some now) :
    ArpRunsSidesPost c es1 es2 ev now b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).1)]
    simp [hb]
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).2.1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).2.1)]
    simp [ha]
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).2.2.1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).2.2.1)]
    simp [hu]
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (h1 e he).2.2.2.1),
      List.flatMap_eq_nil_iff.mpr (fun e he => (h2 e he).2.2.2.1)]
    simp [hd]
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (h | rfl) | h
    · exact Or.inr (h1 e h).2.2.2.2
    · exact Or.inr ht
    · exact Or.inl (h2 e h).2.2.2.2

theorem stationBroadcast4 {s : ArrayLink} {cfg : _root_.Link.Station.Config}
    (agree : ArpBroadcastsAgree s cfg) {wire : _root_.Link.Bytes}
    (native : LinkStationSend.IsIpv4Broadcast s wire) : cfg.isIpv4Broadcast wire := by
  rcases native with limited | ⟨array, octets, limited | ⟨mask, configured⟩⟩
  · exact Or.inl limited
  · left
    rw [octets, ← bytes4_from_be_bytes, limited]
    decide
  · right
    let address := core.num.U32.from_be_bytes array
    change (address &&& 3#u32) = 3#u32 at mask
    have hwire : wire = bytes4 address := octets.trans (bytes4_from_be_bytes array).symm
    have listed : wire ∈ cfg.ipv4Broadcasts := by
      rw [hwire]
      exact (agree address mask).mpr configured
    have last : (_root_.Link.ofWire (Wire.byte address.val)).toNat % 4 = 3 := by
      rw [LinkStationSend.ofWire_toNat, Wire.byte_val]
      have value := congrArg UScalar.val mask
      rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at value
      change address.val % 4 = 3 at value
      omega
    exact ⟨_root_.Link.ofWire (Wire.byte (address.val / 256 ^ 3)),
      _root_.Link.ofWire (Wire.byte (address.val / 256 ^ 2)),
      _root_.Link.ofWire (Wire.byte (address.val / 256)),
      _root_.Link.ofWire (Wire.byte address.val), by simpa [bytes4, Wire.beBytes] using hwire,
      last, listed⟩

/-- What `header4_network_refusal` gives about `es`, `q'`. -/
structure Header4NetworkRefusalPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_out : (es.flatMap (_root_.Link.Calls.rfc c).below) = []
  above_out : (es.flatMap (_root_.Link.Calls.rfc c).above) = [.sendRequest (a.val.map _root_.Link.ofWire) rq.bytes.val]
  up_out : (es.flatMap (_root_.Link.Calls.rfc c).up) = [.sendRefused .localNetwork]
  down_out : (es.flatMap (_root_.Link.Calls.rfc c).down) = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s q'

theorem header4_network_refusal {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hne_bc_arr : a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255])
    (hne_mc_arr : _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14)
    (hnot_held : ∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
    (eligible : (∃ row ∈ s.neighbours.val, row.kept = .Empty ∧
      row.address = core.num.U32.from_be_bytes a ∧ s.now.val < row.until.val) ∨
      (s.addresses_len = 0#usize ∧ ∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val)) :
    ∃ es q', Header4NetworkRefusalPost c s q rq a es q' := by
  have ha4 : a.val.length = 4 := a.property
  have hbytes_a := bytes4_from_be_bytes a
  by_cases heldBack : ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val
  · obtain ⟨u, held, active⟩ := heldBack
    have cooled : q.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
      rw [← hbytes_a]
      rcases eligible with live | ⟨-, passed⟩
      · exact (inv.arp_coolingDown_iff _).mpr live
      · exact False.elim ((Nat.not_le_of_lt active) (passed u held))
    have stamp : q.arp.heldBack = some u.val := by
      rw [inv.unheld_le.2, held]
      rfl
    have active' : q.arp.clock < u.val + c.station.timeout := by
      simpa only [inv.clock_eq, inv.station_timeout] using active
    let event : _root_.Link.Calls.Ev := .sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .localNetwork
    have step : _root_.Link.Calls.Step c q event q := by
      exact ⟨Or.inr (Or.inl ⟨rfl, by simp [ha4], hne_bc_arr, hne_mc_arr,
        Or.inr ⟨cooled, u.val, stamp, active'⟩⟩), rfl⟩
    exact ⟨[event], q, { runs := .snoc (log := []) (.nil rfl) step,
                         below_out := rfl,
                         above_out := rfl,
                         up_out := rfl,
                         down_out := rfl,
                         time_ok := fun e member => by simp only [List.mem_singleton] at member; subst e; exact Or.inl rfl,
                         inv := inv }⟩
  · have hnot_live : ∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val := by
      intro u held
      exact Nat.le_of_not_gt (fun live => heldBack ⟨u, held, live⟩)
    obtain ⟨es0, q0, hruns0, hsil0, hclk0, inv0, hfresh0⟩ := inv.flush_expired
    obtain ⟨esU, q1, hrunsU, hsilU, -, -, -, inv1, -, hnone⟩ :=
      inv0.forget_unkept (core.num.U32.from_be_bytes a) hnot_live
        (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) hfresh0
    let es1 := es0 ++ esU
    have hruns1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 :=
      runs_append hruns0 hrunsU
    have hsil1 : ∀ e ∈ es1,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some q.arp.clock) := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hsil0 e h; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hsilU e h; exact ⟨h1, h2, h3, h4, Or.inl h5⟩
    have hno_tbl : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧ ea.1.spa = a.val.map _root_.Link.ofWire := by
      rintro ⟨ea, hea, -, hspa⟩
      exact hnone ea hea (by rw [hspa, hbytes_a])
    have permitted : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
      rcases eligible with live | noLocal
      · right
        rw [← hbytes_a]
        exact (inv1.arp_coolingDown_iff _).mpr live
      · left
        simp [inv1.addrs4_eq, noLocal.1]
    have href : _root_.Link.Calls.SendRefusable c.station.timeout q1 (a.val.map _root_.Link.ofWire)
        rq.bytes.val .localNetwork :=
      Or.inr (Or.inl ⟨rfl, by simp [ha4], hne_bc_arr, hne_mc_arr, Or.inl ⟨hno_tbl, permitted⟩⟩)
    have hstep : _root_.Link.Calls.Step c q1 (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .localNetwork) q1 :=
      ⟨href, rfl⟩
    refine ⟨es1 ++ [.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .localNetwork], q1, { runs := .snoc hruns1 hstep,
                                                                                                   below_out := ?_,
                                                                                                   above_out := ?_,
                                                                                                   up_out := ?_,
                                                                                                   down_out := ?_,
                                                                                                   time_ok := ?_,
                                                                                                   inv := inv1 }⟩
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).1)]; rfl
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.1)]; rfl
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.1)]; rfl
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.2.1)]; rfl
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · rcases (hsil1 ev h1).2.2.2.2 with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, inv.clock_eq])
      · simp at h2; subst h2; exact Or.inl rfl

end LinkLayerArp
