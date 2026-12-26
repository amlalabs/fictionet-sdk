import TcpLayer.Lemmas.Handshake.Cookie.Stash.RouteNone
import TcpLayer.Step.Handshake.Arrive.Cookie.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Step.Handshake.Arrive.Cookie.ListenQuiet
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.FindForCongr
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.OverflowNone
import TcpLayer.Lemmas.Queue.OwedWriteback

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
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # Phase 1 (`Handshake`) transport dispatch: `held` bridge, `Closed`, `Listen` non-SYN, and `Untaken`

Provides:
* Exact bijection between `HostForm.held cs (toHostLog l)` and `SlotSome` (`mem_held_tcbs_iff`,
  `mem_held_listening_iff`, `recordAt_listen`, `recordAt_tcb`).
* Reset reply encoder (`build_owed_reset_seg`, `build_closed_rst_ok`, `build_listen_rst_ok`)
  constructing `(r, bs)` via `WireRoundTrip.encode` + `encode_encodes` without invoking
  `Tcp.write_reset`.
* Shared `step_host_reply_owe` stepper for `.closedOwe` and `.listenOwe` against `Tcp.owe_with`.
* Complete `ArriveObl` proofs for:
  - `arrive_transport_closed` (unmatched segment when `s.owed_len < cap`),
  - `arrive_transport_listen_non_syn` (LISTEN row receiving RST, ACK, or non-SYN),
  - `arrive_transport_untaken` (`s.owed_len = cap`, unmatched or `row_would_owe_reset = true`,
    discharging `ArriveObl`'s right disjunct via `OwesPrepare` + `controlOnly` + `[.clockTick t]`).
-/

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

theorem rstFormOk_of_reset_for (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
    (rep : arrive.Reply) (item : Owed) (r : TcpProtoSpec.Segment)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hitem : match rep with
      | .None => False
      | .Advise => False
      | .Reset q => item.seq = q ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST
      | .ResetAck a => item.seq = 0#u32 ∧ item.ack = a ∧ item.flags = (arrive.RST ||| arrive.ACK))
    (hsp : r.header.srcPort = s_in.header.dstPort)
    (hdp : r.header.dstPort = s_in.header.srcPort)
    (hsq : r.header.seq = UInt32.ofNat item.seq.val)
    (hak : r.header.ack = UInt32.ofNat item.ack.val)
    (hfl : r.header.flags = TcpProtoSpec.Flags.ofNat item.flags.val) :
    TcpProtoSpec.RstFormOk s_in r := by
  obtain ⟨rep', hrep', _, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg s_in hseq hf ht hlt
  rw [hrep] at hrep'; obtain rfl := ok_inj hrep'
  unfold TcpProtoSpec.RstFormOk
  cases ha : s_in.header.flags.ack with
  | true =>
    have e := hrf_ack hrst ha; subst e
    obtain ⟨h1, -, h3⟩ := hitem
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 4 := by
      rw [hfl, h3]; simp [arrive.RST_eq]
    refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha; subst e
    obtain ⟨h1, h2, h3⟩ := hitem
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST_eq, arrive.ACK_eq, UScalar.val_or]
    refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

variable {M Bf Rn Rw Ow : Type}

private theorem owe_with_ts_clock {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (howe : Tcp.owe_with_ts mem s ends reply tos hop tp tv te = ok s') :
    s'.clock = s.clock := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
  rfl

/-! ## Complete `ArriveObl` for `Closed` (unmatched port, `s.owed_len < cap`) -/

/-! ## Complete `ArriveObl` for `Listen` non-SYN (`RST`, `ACK`, or non-`SYN`) -/

private theorem flag_test_iff (flags flag : U8) (k : Nat) (hfk : flag.val = 2 ^ k) (_hk : k < 8) :
    ((flags &&& flag) != 0#u8) = true ↔ flags.val.testBit k = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hf
    apply hne
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, hfk, UScalar.ofNatCore_val_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp_all
    · simp [hkj]
  · intro ht heq
    have hv := congrArg (fun x : U8 => x.val.testBit k) heq
    simp only [UScalar.val_and, hfk, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      UScalar.ofNatCore_val_eq, Nat.zero_testBit] at hv
    rw [ht] at hv; cases hv

/-! ## `controlOnly` from `row_would_owe_reset = true` and `ArriveObl` for `Untaken` -/

theorem controlOnly_of_row_would_owe_reset {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (sg : arrive.Seg)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hrwor : Tcp.row_would_owe_reset mem s at_ sg = ok true)
    (hsyn_started : ∀ r, SlotSome mem s at_ r → r.state = .SynSent → r.send.iss.val < r.send.max.val)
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
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
      (.host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn)) := by
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg', hsg', -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  rw [hsg] at hsg'; obtain rfl := ok_inj hsg'
  let cs := Classical.choose hRel.witness
  have hwit := Classical.choose_spec hRel.witness
  have hreads := hwit.1
  have hrows := hwit.2.1
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hph_hdr : TcpProtoSpec.parseHeader segIn.bytes = seg.header := by
    rw [hbytes_eq]; exact hrec_raw.2.2.2.2.2.1.symm
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq]) (by omega), hseg_hdr, gfl]; rfl
  obtain ⟨res1, hres1, hsome1, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
    decoded.fields.source_port decoded.fields.destination_port
  rw [hfind] at hres1; obtain rfl := ok_inj hres1
  obtain ⟨row, hslot, hmatch⟩ := hsome1 at_ rfl
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  rcases hmatch with hconn | ⟨hlis_m, hnoc⟩
  · have hf := (hrows.slot_wf at_ row hslot).connected hconn.1
    obtain ⟨inc, hlast, hrm, -⟩ := slot_tcb_inc hrows hslot hconn.1
    have huna_ok : ∀ r', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r') →
        r'.send.una.val < 2 ^ 62 := fun r' hr' => by
      rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have hmax_lt := hf.max_lt_limit
      have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hf.una_le_next hf.next_le_max
      omega
    obtain ⟨b, hb, hb_t, -⟩ := row_would_owe_reset_spec mem s at_ sg huna_ok ⟨some row, hrow_at⟩
    rw [hrwor] at hb; obtain rfl := ok_inj hb
    obtain ⟨hrst0, hdisj⟩ := hb_t row hrow_at rfl
    have hrst_f : seg.header.flags.rst = false := by
      cases h1 : seg.header.flags.rst with
      | false => rfl
      | true => exfalso; have := hrst_iff.mpr h1; simp [hrst0] at this
    have hft_row : HasFourTuple row.state := hconn.1
    have hcur := current_of_active_row hreads hlast hrm
    have hpair_c := ((matchesPeerConn_iff_endsToPair row srcA dstA net _ _ hnet_of).mp hconn).2
    have hinc_pair : inc.pair =
        ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
         ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
      rw [← hrm.pair_eq hconn.1, hpair_c]
    refine ⟨cs, hreads, Or.inr (Or.inr ⟨by rw [hph_hdr]; exact hrst_f,
      slotRecordId at_ row, hrm.in_names, inc, inc.log, hcur, hrm.not_ended,
      by rw [hinc_pair], by rw [hinc_pair],
      by rw [hinc_pair, hph_hdr, hseg_hdr], by rw [hinc_pair, hph_hdr, hseg_hdr], ?_⟩)⟩
    rcases hdisj with hcl | ⟨hlis, -⟩ | ⟨hss, hack_ne⟩ | ⟨hsr, hack_ne⟩
    · exact False.elim (by simp [HasFourTuple, hcl] at hft_row)
    · exact False.elim (by simp [HasFourTuple, hlis] at hft_row)
    · have hlt := hsyn_started row hslot hss
      have hph : phase inc.agreed inc.proto = .synSent := by
        rw [hrm.phase_eq, rowPhase, show row.state = .SynSent from hss]; simp [hlt]
      have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
      exact Or.inl ⟨Or.inl hph, by rw [hph_hdr]; exact hack_t⟩
    · have hph : phase inc.agreed inc.proto = .synReceived := by
        rw [hrm.phase_eq, rowPhase, show row.state = .SynReceived from hsr]
      have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
      exact Or.inl ⟨Or.inr (Or.inl hph), by rw [hph_hdr]; exact hack_t⟩
  · have hlis := hlis_m.1
    have noRst : (sg.flags &&& arrive.RST) = 0#u8 := by
      simpa using TcpLayerRowWouldOweReset.noRst_of_owes mem hrwor
    have hrst_f : seg.header.flags.rst = false := by
      cases h1 : seg.header.flags.rst with
      | false => rfl
      | true => exfalso; have := hrst_iff.mpr h1; simp [noRst] at this
    rw [TcpLayerRowWouldOweReset.listen_eq mem hrow_at hlis noRst] at hrwor
    have hack_t : seg.header.flags.ack = true := hack_iff.mp (ok_inj hrwor)
    refine ⟨cs, hreads, Or.inr (Or.inl (Or.inl ⟨by rw [hph_hdr]; exact hrst_f,
      by rw [hph_hdr]; exact hack_t, ?_, ?_⟩))⟩
    · intro p hp heqs
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
      have hp_pair : endsToPair rj.ends =
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        rw [hpeq]
        obtain ⟨h1, h2, h3, h4⟩ := heqs
        rw [hph_hdr, hseg_hdr] at h3 h4
        cases p with
        | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
      exact hnoc j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hp_pair⟩)
    · let w : Lookup.Awaits AddressesRoutes.Address :=
        ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
      refine ⟨w, (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩, ?_, ?_⟩
      · dsimp only [w]; rw [hph_hdr, hseg_hdr, hlis_m.2.1]
      · have htk_w := ((matchesPeerListen_iff_takes row srcA dstA net
          decoded.fields.source_port decoded.fields.destination_port hnet_of).mp hlis_m).2
        unfold Lookup.Awaits.takes at htk_w
        cases ha_w : w.address with
        | none => exact Or.inl rfl
        | some a => exact Or.inr (congrArg some (htk_w.2.1 a ha_w))

/-- `arrive_transport_untaken` at a named witness `cs`: the row table and the witness
are kept (`RowsSameAt`). -/
theorem arrive_transport_untaken_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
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
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hans : TcpLayerCookieCongr.OverflowUntaken mem laws s now net decoded bytes deviceMtu) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopArriveOver.RowsSameAt mem laws config key cookieKey deviceMtu s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := TcpLayerCookieStash.take_with_mtu_route_none now net bytes syns ce decoded seg hRel hdec hfind
    hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, hcsa0⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0
  have heq0_full : TcpRowsEquiv mem s0 s1 :=
    ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, hcsa0⟩
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hfull0 : s0.owed_len = Slice.len ((owedLaw laws).view s0.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hol0, ho0]; exact hfull
  have howes_prep : OwesReply mem s now :=
    hprep (by rw [hfull]; exact hRel.clock_inv.owed_cap_pos)
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hph_hdr : TcpProtoSpec.parseHeader segIn.bytes = seg.header := by
    rw [hbytes_eq]; exact hrec_raw.2.2.2.2.2.1.symm
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res with
    | none => exact hres
    | some j =>
      exfalso
      obtain ⟨rj, hsj, hm⟩ := hsome j rfl
      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
      rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      rcases hm with hc | ⟨hl, -⟩
      · exact (hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩).1 hc
      · exact (hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩).2 hl
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  obtain ⟨next, htk, hview, hshape⟩ : ∃ next : Tcp M Bf Rn Rw Ow,
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (.Untaken, next) ∧
      (owedLaw laws).view next.owed = (owedLaw laws).view s0.owed ∧
      next = { s0 with owed := next.owed } := by
    rcases hans eff s0 sg hclk heq0_full hsg with hov | ⟨s2, hov, hview, hshape⟩
    · refine ⟨s0, ?_, rfl, rfl⟩
      refine htk_eq _ _ ?_
      exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept hclk0 hdec hsg hign_sg
        (.untaken hfind0 hov ((owedLaw laws).as_ref _) hfull0))
    · refine ⟨s2, ?_, hview, hshape⟩
      refine htk_eq _ _ ?_
      exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept hclk0 hdec hsg hign_sg (.cookie hfind0 hov))
  have hctrl : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [hbelow_eq]
    refine ⟨cs, hreads, Or.inl ?_⟩
    obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres1; obtain rfl := ok_inj hres1
    constructor
    · intro p hp heqs
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
      have hp_pair : endsToPair rj.ends =
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        rw [hpeq]
        obtain ⟨h1, h2, h3, h4⟩ := heqs
        rw [hph_hdr, hseg_hdr] at h3 h4
        cases p with
        | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
      exact (hnone1 rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hp_pair⟩)
    · intro w hw heqs
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads hrows w).mp hw
      obtain ⟨hp_w, ha_w⟩ := heqs
      rw [hph_hdr, hseg_hdr] at hp_w
      have htk_w : (⟨boundToAddr rj.bound, UInt16.ofNat rj.ends.local_port.val, none⟩ :
          Lookup.Awaits AddressesRoutes.Address).takes
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        unfold Lookup.Awaits.takes
        rw [hweq]
        refine ⟨hp_w, fun a ha => ?_, fun _ h => by rw [← hweq] at h; cases h⟩
        rcases ha_w with hnone_w | hsome_w
        · rw [hnone_w] at ha; cases ha
        · rw [hsome_w] at ha; exact (Option.some.inj ha).symm
      exact (hnone1 rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk_w⟩)
  have harr := htake_arr .Untaken next htk
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let ev : CallsEv Msg := .clockTick t
  obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff ev hRel heff
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ hc => by simp [ev] at hc)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  obtain ⟨hRel0, hrows0, hnb0, hdue0⟩ :=
    tcpTopRel_of_rowsEquiv_with heq0_full hRel1 hrows1 hnb1 hdue1
  obtain ⟨hRelN, hrowsN, hnbN, hdueN⟩ :=
    TcpLayerTopInv.owed_writeback hview hshape hRel0 hrows0 hnb0 hdue0
  have hcntN : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
    rw [hshape]; exact hcnt0
  have hrowN : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    rw [hshape]; exact hrow0_eq
  exact ⟨.Done, next, harr, trivial, Or.inr ⟨rfl, howes_prep, hctrl, [ev],
    ⟨hRelN, hcntN, hrowN, hreads1, hrowsN, hnbN, hdueN⟩, hAt, hOT⟩⟩

#print axioms arrive_transport_untaken_with

end TcpLayerTopHandshakeArriveDispatch
