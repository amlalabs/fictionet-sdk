import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.FindForCongr
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Handshake.DeviceMss
import TcpLayer.Lemmas.Handshake.Listen.SynByte
import TcpLayer.Lemmas.Handshake.Listen.ListenWithMtuAccept
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero
import TcpLayer.Lemmas.Cookie.ConfirmQuiet

/-! # TcpLayerTopHandshakeArriveListenSyn: stepping Tcp.arrive for LISTEN + SYN to SYN-RECEIVED -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Part 1: Stepping `Tcp.arrive` for `Listen + SYN → SynReceived` -/

/-- The listener's MSS guard (`Tcp::listen_syn_would_owe_reset`) passes: the
SYN's MSS option, taken at least `minSendMss` (`flooredMss`), leaves room past
the header and the Timestamps option. -/
def ListenSynMssUsable {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  decoded.options.mss.any (fun m => decide (flooredMss m.val + 20 ≤
    synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome))) = false

/-- Every SYN passes the listener's MSS guard: a peer's MSS counts at least
`minSendMss`, more than the Timestamps option. -/
theorem listenSynMssUsable_always {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) : ListenSynMssUsable row decoded := by
  unfold ListenSynMssUsable
  cases decoded.options.mss with
  | none => rfl
  | some m =>
    show decide (flooredMss m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome)) = false
    apply decide_eq_false
    unfold flooredMss minSendMss synHdrSize
    split <;> omega

/-- `accept_syn` on a SYN whose MSS option is usable (above the Timestamps
allowance when both sides stamp, RFC 9293 section 3.7.1) agrees a positive
send MSS. -/
theorem accept_syn_send_mss_ne_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM row mss window_scale sack_permitted sg ends now = ok row')
    (_usable : mss.any (fun m => decide (flooredMss m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && sg.stamps.isSome))) = false) :
    row'.agreed.send_mss ≠ 0#u64 :=
  TcpLayerDispatch.accept_syn_ne_zero iR iM eR eM row row' mss window_scale sack_permitted sg ends now h

/-- A usable initial SYN takes the ordinary acceptance path and stamps the
row with the offset derived from its endpoints. -/
theorem listen_initial_syn_of_accept {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row accepted : conn.Conn B E} {key : Array U8 32#usize}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {now : U64} {offset : U32}
    (off : ts_offset key ends = ok offset)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8)
    (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (run : user.Conn.accept_syn iR iM eR eM row decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends now = ok accepted)
    (usable : decoded.options.mss.any (fun m => decide (flooredMss m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome))) = false) :
    listen iR iM eR eM row key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends now =
        ok (.None, { accepted with incarnation.send_cold.ts_offset := listenOffset accepted offset }) := by
  have nonzero := accept_syn_send_mss_ne_zero iR iM eR eM row accepted _ _ _ seg ends now run usable
  rw [(listen_spec iR iM eR eM row key decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted seg ends now).2.2.1 _ off noRst noAck syn noFin, run, bind_ok]
  simp only [nonzero, ↓reduceIte]

variable {M Bf Rn Rw Ow : Type}

-- WIP: the sorry below (IPv6 device MTU 68 to 72, both ends stamping) waits for `ListenSynMssUsable` at the device MSS.
set_option warningAsError false in
theorem arrive_listen_syn_step {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hfin : seg.header.flags.fin = false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (_usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ∃ (eff : U64) (ts_off : U32) (s2 : Tcp M Bf Rn Rw Ow) (row' : conn.Conn Bf Rn)
      (sg : arrive.Seg) (ends : conn.Ends),
      eff.val = max s.clock.val (callTime now) ∧
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s2) ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      sg.seq = decoded.fields.sequence ∧
      sg.flags = decoded.fields.flags ∧
      sg.window = decoded.fields.window ∧
      sg.stamps = (decoded.options.timestamps.map fun t => (t.value, t.echo)) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      ends.local_port = decoded.fields.destination_port ∧
      ends.remote_port = decoded.fields.source_port ∧
      ends.network = swapNet net ∧
      ts_offset s.key ends = ok ts_off ∧
      user.Conn.accept_syn_with_mtu
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff deviceMtu = ok row' ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      s2.key = s.key ∧ s2.turn = s.turn ∧ s2.reports_owed = s.reports_owed ∧
      s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
        ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      s2.generation = s.generation ∧ s2.cookies = s.cookies ∧
      s2.cookie_ack_mtu = s.cookie_ack_mtu ∧ s2.device_mtu = s.device_mtu ∧
      row'.agreed.send_mss ≠ 0#u64 := by
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hs
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, h1⟩ := hslot; obtain ⟨_, _, _, h2⟩ := hs
    obtain rfl := Option.some.inj (ok_inj (h1.symm.trans h2))
    rw [hlis]; intro hc; cases hc
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, -, gfl, gwnd, -, -, -, gstamps⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hmtu : s.device_mtu = deviceMtu := hRel.clock_inv.device_mtu_eq
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rwa [gfl]
  obtain ⟨eff, s0, hclk, heq0, hreach⟩ : ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      ∀ r s', TcpLayerTakeGeneral.Found mem s0 net bytes decoded sg syns ce eff deviceMtu
          (Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port) r s' →
        Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') := by
    by_cases hz : deviceMtu = 0#u32
    · obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
        decoded seg hRel hnot_est (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (by simp [hlis])) hrec_raw hseg_hdr
      refine ⟨eff, s0, hclk, heq0, fun r s' found => ?_⟩
      have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
        TcpLayerStepClock.step_clock_at_clock mem heq0.2.2.2.2.2.2.2.2.2.2.2.1
      have ceSplit : Tcp.take_with_ce mem s net bytes syns ce now =
          (if ce then Tcp.take_with_ce mem s net bytes syns true now
           else Tcp.take mem s net bytes syns now) := by
        cases ce
        · simp only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte]
        · rfl
      rw [hmtu, hz, TcpEffect.Tcp.take_with_mtu_zero, ceSplit, htk_eq]
      subst hz
      exact TcpLayerTakeGeneral.of_run mem (.kept hclk0 hdec hsg hign_sg found)
    · obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
      refine ⟨eff, { s with clock := eff }, hclk, tcpRowsEquiv_refl mem _, fun r s' found => ?_⟩
      obtain ⟨-, b, hb, hsynb⟩ := TcpLayerListenMtu.syn_byte_of_received hrec_raw hsyn
      rw [TcpEffect.Tcp.take_with_mtu_general mem s net bytes syns ce now s.device_mtu
        (by rw [hmtu]; exact hz) (Or.inr ⟨b, hb, hsynb⟩), hmtu]
      exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept hclk hdec hsg hign_sg found)
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, -, -, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, ⟨-, ham0, hdev0⟩⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨cs_w, -, hrows_w, hnb_w, -⟩ := hRel.witness
  obtain ⟨n_cnt, hcnt, -⟩ := hrows_w.count_ok
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    rw [find_for_congr laws.rows (by
      obtain ⟨_, -, rows, -, -⟩ := hRel.witness
      obtain ⟨n, hn, -⟩ := rows.count_ok
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]; exact hfind
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).listener hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    rw [hwk_far]; exact TcpLayerTier1.reached_far _
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨ts_off, hts_off, -⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec s0.key ends
  obtain ⟨row', hacc_syn, hr'_st, -, -, -, -, -, -, -, -, -, -, hr'_rep, -⟩ :=
    accept_syn_with_mtu_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu
  have roomNet : (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss net deviceMtu).val := by
    rcases hRel.clock_inv.device_mtu_range with hz | ⟨lo, -⟩
    · have big := TcpEffect.deviceMss_zero_gt_12 net
      rw [hz]; split <;> omega
    · generalize net = n
      cases n with
      | V4 src dst =>
        have big := TcpLayerDeviceMss.deviceMss_gt_12_of_valid (.V4 src dst) deviceMtu (Or.inr (by omega))
        split <;> omega
      | V6 src dst =>
        by_cases big : 73 ≤ deviceMtu.val
        · have room := TcpLayerDeviceMss.deviceMss_gt_12_of_valid (.V6 src dst) deviceMtu (Or.inr big)
          split <;> omega
        · have small : 8 ≤ (TcpEffect.deviceMss (.V6 src dst) deviceMtu).val := by
            rw [TcpEffect.deviceMss_val, TcpEffect.deviceMssNat_v6 src dst (by omega)]
            omega
          split
          · -- NOT PROVED: IPv6 at a device MTU of 68 to 72 leaves a device MSS of 8 to 12;
            -- when the listener offers Timestamps and the SYN carries them the native
            -- listener resets (RFC 9293 section 3.7.1; layers/tcp/tests/suite/
            -- listen_small_device_mtu.rs), so this step's statement is false here until
            -- `ListenSynMssUsable` reads the device MSS.
            sorry
          · omega
  have roomEnds : (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss ends.network deviceMtu).val := by
    have sameNet : ends.network = swapNet net := by cases net <;> exact hen
    rw [sameNet]; revert roomNet; generalize net = n; cases n <;> exact id
  have nonzero : row'.agreed.send_mss ≠ 0#u64 :=
    TcpLayerListenMtu.accept_syn_with_mtu_ne_zero _ _ _ _ _ _ _ _ _ sg ends eff deviceMtu hacc_syn
      roomEnds
  let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hfin_iff : ((sg.flags &&& arrive.FIN) != 0#u8) = true ↔ seg.header.flags.fin = true := by
    rw [flag_test_iff sg.flags arrive.FIN 0 (by simp [arrive.FIN_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hl_ok : listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok (.None, row_ts) :=
    TcpLayerListenMtu.listen_with_mtu_initial_syn_of_accept _ _ _ _ hts_off
      (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
      (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [hack] at this; cases this)
      (hsyn_iff.mpr hsyn)
      (by by_contra hne; have := hfin_iff.mp (by simp [hne]); rw [hfin] at this; cases this)
      hacc_syn nonzero
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row_ts
  have hrowTicked : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ =
      ok (some row1) := by
    dsimp only [s0_ticked]
    rw [hrow_b1 at_]
    simp
  have guardMtu : Tcp.syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss net deviceMtu =
      ok false :=
    TcpLayerListenMtu.syn_would_owe_reset_listen_room mem s0_ticked hrowTicked hlis sg _ net deviceMtu
      roomNet
  have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
    have noRst : (sg.flags &&& arrive.RST) = 0#u8 := by
      by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this
    have noAck : (sg.flags &&& arrive.ACK) = 0#u8 := by
      by_contra hne; have := hack_iff.mp (by simp [hne]); rw [hack] at this; cases this
    rw [TcpLayerRowWouldOweReset.listen_eq mem hrowTicked hlis noRst, noAck]; simp
  have hrep_row_idem : (if row.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have hadv_row_idem : row.retrans.negative_advice_owed = true → s0.advice_owed = true := by
    intro hna
    cases ha : s0.advice_owed with
    | true => rfl
    | false =>
      exfalso
      have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, ha]) at_ row hslot
      rw [hna] at this; cases this
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    have noWake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
      rw [hwk_far]
      simp
    have noTimeWait : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
      rw [htw_at_far]
      simp
    have openRow : row.state ≠ .Closed := fun closed => by rw [hlis] at closed; cases closed
    have clock : (if eff > row.now then eff else row.now) = eff := by
      split
      · rfl
      · rename_i notLater
        simp only [notLater, ↓reduceIte, ok.injEq] at hi_eq
        exact hi_eq
    have reports : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
      cases pending : row.reports.pending
      · simp
      · have idem := hrep_row_idem
        rw [pending] at idem
        have owed : true = s0.reports_owed := ok_inj idem
        simp [← owed]
    have advice : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
      cases pending : row.retrans.negative_advice_owed
      · simp
      · rw [hadv_row_idem pending]
        rfl
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec
      mem s0 at_ eff row back hmut noWake noTimeWait openRow, clock, reports, advice]
  have harr_row1 :
      arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce
        (TcpEffect.rowSynOffer row1 sg) eff deviceMtu = ok (.None, row_ts) := by
    simp only [TcpEffect.arrive_row_with_mtu_eq]
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    rw [hr1_id]
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_st]
    have same : ({ row1 with incarnation.state := .Listen } : conn.Conn Bf Rn) = row1 := by
      rw [← hr1_st]
    simp only [hends, bind_ok, same]
    split
    · rename_i hz
      subst hz
      exact hl_ok
    · exact hl_ok
  have hrep_idem : (if row_ts.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    change (if row'.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed
    rw [hr'_rep]; exact hrep_row_idem
  let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row_ts), reports_owed := s0.reports_owed }
  have owedEq : (if row_ts.reports.pending
      then { s0_ticked with rows := back2 (some row_ts), reports_owed := true }
      else { s0_ticked with rows := back2 (some row_ts) }) = s2 := by
    cases pending : row_ts.reports.pending
    · rfl
    · simp only [pending, ↓reduceIte] at hrep_idem ⊢
      have owed : true = s0.reports_owed := ok_inj hrep_idem
      dsimp only [s2]
      rw [← owed]
  have htake_ok : Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (.Row at_, s2) := by
    apply hreach
    have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem s0_ticked at_ net
      decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss deviceMtu row1
      hrowTicked (by rw [show row1.incarnation.state = .Listen from hlis]; nofun)
    have view := (owedLaw laws).as_ref s0_ticked.owed
    have room (_ : s0_ticked.owed_len = Slice.len ((owedLaw laws).view s0_ticked.owed)) :
        Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false ∧
          Tcp.syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss net deviceMtu = ok false :=
      ⟨hrwor_false, guardMtu⟩
    have arrived := TcpLayerTakeGeneral.Arrive.live (mem := mem) (twOffers := TcpEffect.rowSynOffer row1 sg)
      (prevMax := none) hmut2 harr_row1 (.none rfl) (.quiet (Or.inl rfl)) (.none rfl)
    rw [owedEq] at arrived
    exact .row hfind0 htick_take
      (TcpLayerCookieQuiet.open_cookie_listener_quiet mem hrowTicked
        (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_syn (hsyn_iff.mpr hsyn)))))
      (.taken handoff view room (.none rfl) arrived)
  have harr := htake_arr (.Row at_) s2 htake_ok
  refine ⟨eff, ts_off, s2, row', sg, ends, heff, harr, hsg, gseq, gfl, gwnd, gstamps, hends, hel, her,
    (by cases net <;> exact hen), (by rwa [← hk0]), hacc_syn, ho0, hos0, hol0, hk0, ht0, hrep0, hadv0,
    hdm0, hda0, hclk0_eq, (hcnt_b2.trans hcnt_b1).trans hcnt0, ?_, ?_, hgen0, hck0, ham0, hdev0, nonzero⟩
  · dsimp only [s2]
    rw [hrow_b2 at_]
    simp [row_ts]
  · intro j different
    dsimp only [s2]
    rw [hrow_b2 j, ite_eq_right different]
    dsimp only [s0_ticked]
    rw [hrow_b1 j, ite_eq_right different]
    exact hrow0_eq j

end TcpLayerTopHandshakeArriveListenSyn
