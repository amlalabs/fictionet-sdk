import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Plan.Text
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.WireLen
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.DeviceMms
import TcpLayer.Lemmas.Frame.V6Device

/-! # Row emit: the size clauses of `SendOk` for the segment a row emits

The four size goals of `TcpLayerTopEmitSendOk.sendOk_of_ctx` (after
`refine ⟨C.hencs, ?rules, ?pathMtu, ?maxLen, ?mmsS, ?segSize⟩`):

* `maxLen_of_ctx`: the octets sent fit `maxSegmentLen` (decoding refuses longer ones).
* `pathMtu_of_ctx`, `mmsS_of_ctx`: the octets sent fit the log's path limit (`bytes_le_path`).
* `segSize_of_ctx`: the data fits the effective send MSS. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerTopRowPath (RowPathCong rowOptions rowIpVersion cfgPath cfgPath_nil)
open TcpLayerTopEmitPlanText (TextFits plan_text_fits)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHSizesFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-! ## Reductions -/

@[simp] theorem emitTx_ipOptionSize (s' : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) :
    (emitTx s' row inc hd out' seg).loc.ipOptionSize = 0 := rfl

@[simp] theorem emitTx_pathProbeLimit (s' : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) :
    (emitTx s' row inc hd out' seg).pathProbeLimit = none := rfl

@[simp] theorem emitTx_dontFragment (s' : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) :
    (emitTx s' row inc hd out' seg).dontFragment = true := rfl

/-- An encoded segment is its header, `4 * dataOffset` octets, then its data. -/
theorem encodes_length {net : Network} {sg : Segment} {bs : Bytes} (h : Encodes net sg bs) :
    bs.length = 4 * sg.header.dataOffset + sg.data.length ∧
      bs.length ≤ maxSegmentLen net := by
  obtain ⟨hdec, -, -⟩ := h
  unfold decode at hdec
  split at hdec
  · cases hdec
  split at hdec
  · cases hdec
  rename_i _ hlong
  dsimp only at hdec
  split at hdec
  · cases hdec
  split at hdec
  · cases hdec
  rename_i _ hbeyond
  split at hdec
  · cases hdec
  split at hdec
  · cases hdec
  rename_i os _
  cases hdec
  refine ⟨?_, Nat.le_of_not_lt hlong⟩
  simp only [payload, headerLen, parseHeader, List.length_drop] at hbeyond ⊢
  omega

/-! ## The four goals -/

theorem maxLen_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    List.length (emitTx s' row inc hd out' seg).bytes + (emitTx s' row inc hd out' seg).loc.ipOptionSize ≤
      maxSegmentLen (rowNet row.ends.network) := by
  rw [emitTx_ipOptionSize, Nat.add_zero]
  exact (encodes_length C.hencs).2

/-- The text of the row's segment fits `data_mss` of the row: the plan was made on a row with
the same agreement, cold bits and early runs (`PreparedRowReady.plan_source`), and every plan's
text fits there (`plan_text_fits`). -/
theorem textFits_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hpos : 0 < s'.built.plan.text.val) :
    TextFits mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan := by
  obtain ⟨source, hsrc, -, hplan⟩ := C.ready.plan_source (Or.inl hpos)
  have hf := plan_text_fits _ _ _ _ source _ hplan
  have heq : output.Conn.data_mss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row =
    output.Conn.data_mss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst source := by
    rw [← hsrc]
    rfl
  intro hp
  obtain ⟨dm, h1, h2⟩ := hf hp
  exact ⟨dm, heq.trans h1, h2⟩

/-- The path limit `mmsSFor` reads for the row's segment is the log's: no probe limit. -/
theorem mmsS_eq {config : RowPlaces} :
    mmsSFor ((tcpLocalConfigOf config.receive_bytes deviceMtu key).pathVersion (rowNet row.ends.network).version)
      inc.proto (emitTx s' row inc hd out' seg) =
      cfgPath deviceMtu config.receive_bytes key (rowIpVersion row) inc.proto := by
  unfold mmsSFor
  rw [emitTx_pathProbeLimit]
  have hv : (rowNet row.ends.network).version = rowIpVersion row := by
    unfold rowNet rowIpVersion; cases row.ends.network <;> rfl
  rw [hv]
  rfl

/-- A row whose SYN is acknowledged (ISS < SND.UNA) is past SYN-SENT and SYN-RECEIVED, has the
peer's SYN in its log, and is established there. -/
theorem peer_established
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hiss : row.send.iss.val < row.send.una.val) :
    row.state ≠ .SynSent ∧ row.state ≠ .SynReceived ∧ (peerSyn inc.proto).isSome = true ∧
      established inc.agreed inc.proto = true := by
  have hft := C.hft
  have hnss : row.state ≠ .SynSent := by
    intro h
    have := ((C.hRows.syn_una_iss_sync at_ row C.hslot hft).1 (Or.inl h))
    rw [this] at hiss
    exact Nat.lt_irrefl _ hiss
  have hnsr : row.state ≠ .SynReceived := by
    intro h
    have := ((C.hRows.syn_una_iss_sync at_ row C.hslot hft).1 (Or.inr h))
    rw [this] at hiss
    exact Nat.lt_irrefl _ hiss
  -- The peer's SYN is in the log, and the connection is established.
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have hph : phase inc.agreed inc.proto = .synchronized ∨
        phase inc.agreed inc.proto = .synReceived := by
      rw [C.hrm0.phase_eq]; unfold rowPhase
      cases hst : row.state with
      | SynSent => exact absurd hst hnss
      | Closed => rw [hst] at hft; exact hft.elim
      | Listen => rw [hst] at hft; exact hft.elim
      | SynReceived => exact Or.inr rfl
      | _ => exact Or.inl rfl
    cases hps : (peerSyn inc.proto).isSome
    · have he : established inc.agreed inc.proto = false := by
        unfold established; rw [hps]; rfl
      unfold phase at hph
      rw [he, hps] at hph
      simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hph
      rcases hph with hph | hph <;> (split at hph <;> cases hph)
    · rfl
  obtain ⟨-, -, -, hsa, -⟩ := C.hrm0.snd_sync hft (Nat.lt_of_lt_of_le hiss C.ready.una_max)
  refine ⟨hnss, hnsr, hpeer, ?_⟩
  unfold established
  rw [hpeer, hsa, decide_eq_true hiss]
  rfl

/-- The path limit is at least the TCP header: the device carries it (`tcpDeviceMms`) and every
learned path holds a timestamped header (`path_room`). -/
theorem cfgPath_ge_twenty
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    20 ≤ cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row) inc.proto := by
  refine TcpLayerTopRowPath.pathLimit_ge_of _ inc.proto 20 ?_ (fun e he t n hn => by
    have := C.hrm0.path_room e he t n hn
    unfold fixedHeaderLen at this
    omega)
  have h0 := cfgPath_nil (deviceMtu := deviceMtu) (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row)
  unfold cfgPath pathLimit at h0
  rw [List.foldl_nil] at h0
  rw [h0]
  exact TcpLayerDeviceMms.ge_twenty _ _

/-- RFC 9293 section 3.7.1 (MUST-16): the data of the row's segment fits the effective send
MSS. A segment with data goes only once our SYN is acknowledged, outside SYN-SENT and
TIME-WAIT; its octets are at most the fixed header, the row's Timestamps octets and SendMSS
(`emit_len_le`); SendMSS with those octets is within the peer's MSS and the opening path
(`agreed_sync`), and within any learned path, since SendMSS is at most SMSS (`cong_sync`) and
SMSS with those octets fits the learned path (`RowPathCong.mss_path`); the log's path limit is
the opening one cut by the learned path (`RowPathCong.path_sync`). -/
theorem segSize_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    SegmentSizeOk (sendMssNow (rowNet row.ends.network).version inc.agreed inc.proto)
      (mmsSFor ((tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).pathVersion (rowNet row.ends.network).version)
        inc.proto (emitTx s' row inc hd out' seg))
      (emitTx s' row inc hd out' seg).loc.ipOptionSize (emitTx s' row inc hd out' seg).seg := by
  rw [emitTx_ipOptionSize]
  show SegmentSizeOk _ _ 0 seg
  unfold SegmentSizeOk effSndMss
  by_cases hd0 : seg.data.length = 0
  · rw [hd0]; exact Nat.zero_le _
  have hpos : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
  have hft := C.hft
  -- The octets on the wire.
  have hlen := (encodes_length C.hencs).1
  have hL := TcpLayerTopEmitSendWireLen.emit_len_le _ _ _ _ (bufLaw laws) (runsLaw laws) row
    s'.built hd.len out out' C.ready (C.hRows.slot_wf at_ row C.hslot).send_ring C.hspan C.hwr hpos
    (textFits_of_ctx C hpos)
  obtain ⟨dm, hdm, htdm⟩ := textFits_of_ctx C hpos hpos
  have hdms := TcpLayerSegmentOut.data_mss_le _ _ _ _ row dm hdm
  -- Text goes only once our SYN is acknowledged.
  have hiss : row.send.iss.val < row.send.una.val := by
    have hiss_una : row.send.iss.val ≤ row.send.una.val := C.ready.iss_una
    obtain ⟨una_le, end_le, -⟩ := C.hspan hpos
    by_cases hu : row.send.una = row.send.iss
    · exfalso
      have hempty : row.send_buffer.len = 0#usize → False := by
        intro h0
        have h0v : row.send_buffer.len.val = 0 := by rw [h0]; rfl
        change row.send.una.val ≤ s'.built.plan.seq.val at una_le
        change s'.built.plan.seq.val + s'.built.plan.text.val ≤
          row.send.una.val + row.send_buffer.len.val at end_le
        omega
      rcases (C.hRows.syn_una_iss_sync at_ row C.hslot hft).2 hu with h | h | h | h
      · have := (C.hff.synSent_only h).1
        rw [this] at hpos; exact absurd hpos (by decide)
      · have := C.hff.synRecv_no_text h
        rw [this] at hpos; exact absurd hpos (by decide)
      · exact hempty (C.hrm0.syn_unacked_no_text hft hu h)
      · exact hempty (C.hreads.closing_no_text h hu)
    · have hne : row.send.una.val ≠ row.send.iss.val := fun h => hu (UScalar.eq_of_val_eq h)
      omega
  have hntw : row.state ≠ .TimeWait := C.ready.occupied_not_time_wait (Or.inl hpos)
  obtain ⟨hnss, -, hpeer, hest⟩ := peer_established C hiss
  -- SendMSS against the peer's MSS, the opening path and SMSS.
  have hsv : row.agreed.send_mss.val = row.incarnation.agreed.send_mss.val := rfl
  have hag : row.agreed.send_mss.val = 0 ∨ row.agreed.send_mss.val + rowOptions row ≤ inc.agreed.sendMss := by
    have h1 := (C.hrm0.agreed_sync hft hnss).1
    have h2 := Nat.min_le_left inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val
    generalize min inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val = least at h1 h2
    unfold rowOptions
    cases hs : row.agreed.stamps <;> simp only [hs] at h1 ⊢ <;> omega
  have hpl20 := cfgPath_ge_twenty C
  obtain ⟨-, hsm_cm, -⟩ := C.hrm0.cong_sync hft hest
  have hsend : sendMssNow (rowNet row.ends.network).version inc.agreed inc.proto = inc.agreed.sendMss := by
    unfold sendMssNow; simp [hpeer]
  rw [hsend]
  -- The path limit: the opening one cut by the learned path.
  rw [mmsS_eq]
  have hsync := C.hpathRow.path_sync hft (config.receive_bytes (slotRecordId at_ row)) key
  have hmp := C.hpathRow.mss_path hft hntw
  have hdl := C.hdlen
  rw [hlen] at hL
  have hL' : 4 * seg.header.dataOffset + seg.data.length ≤
      20 + rowOptions row + row.agreed.send_mss.val := hL
  have hdms' : dm.val ≤ row.agreed.send_mss.val := hdms
  rw [cfgPath_nil] at hsync
  unfold fixedHeaderLen at hsync
  have hmms := TcpLayerTopRowPath.deviceMss_val_mms row deviceMtu
  have hge := TcpLayerDeviceMms.ge_twenty (rowIpVersion row) deviceMtu.val
  have hmax : tcpDeviceMms (rowIpVersion row) deviceMtu.val ≤ 65535 := by
    cases rowIpVersion row
    · exact (TcpLayerDeviceMms.v4_le _).trans (by decide)
    · exact TcpLayerDeviceMms.v6_le _
  have hdev : row.agreed.send_mss.val + rowOptions row ≤
      (TcpEffect.deviceMss row.ends.network deviceMtu).val := C.hrm0.device_mss_sync hft
  generalize hPL : cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row) inc.proto = PL at hsync hpl20 ⊢
  by_cases hfar : row.send_cold.path_mss = seq.FAR
  · have hfv : row.send_cold.path_mss.val = 18446744073709551615 := by
      rw [hfar, seq.FAR_val]
    rcases hnet : row.ends.network with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hst : row.agreed.stamps <;>
      simp only [rowIpVersion, rowOptions, hnet, hst] at hsync hag hL' hmms hge hdev hpl20 hmax <;> omega
  · have hcm := hmp hfar
    rcases hnet : row.ends.network with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hst : row.agreed.stamps <;>
      simp only [rowIpVersion, rowOptions, hnet, hst] at hsync hag hL' hcm hmms hge hdev hpl20 hmax <;> omega

/-- SendMSS is at most SMSS once the row is past SYN-SENT: established, the congestion clause
says so (`cong_sync`); before that, with our SYN unacknowledged in SYN-RECEIVED, FIN-WAIT-1 or
CLOSING, SMSS is SendMSS (`syn_recv_fresh`, `fw1_syn_cong`). -/
theorem sendMss_le_smss
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hnss : row.state ≠ .SynSent) :
    row.agreed.send_mss.val ≤ row.congestion.mss.val := by
  have hft := C.hft
  by_cases hu : row.send.una = row.send.iss
  · rcases (C.hRows.syn_una_iss_sync at_ row C.hslot hft).2 hu with h | h | h | h
    · exact absurd h hnss
    · exact Nat.le_of_eq (congrArg UScalar.val (C.hreads.syn_recv_fresh h).mss_eq.symm)
    · exact Nat.le_of_eq (congrArg UScalar.val (C.hreads.fw1_syn_cong (Or.inl h) hu).1.mss_eq.symm)
    · exact Nat.le_of_eq (congrArg UScalar.val (C.hreads.fw1_syn_cong (Or.inr h) hu).1.mss_eq.symm)
  · have hiss_una : row.send.iss.val ≤ row.send.una.val := C.ready.iss_una
    have hne : row.send.una.val ≠ row.send.iss.val := fun h => hu (UScalar.eq_of_val_eq h)
    obtain ⟨-, -, -, hest⟩ := peer_established C (by omega)
    exact (C.hrm0.cong_sync hft hest).2.1

/-- Octets within the fixed header, the row's option octets and SendMSS fit the path limit of a
live row past SYN-SENT: SendMSS with those octets is within the opening path (`agreed_sync`), and
within any learned path, since SendMSS is at most SMSS and SMSS with those octets fits the
learned path (`RowPathCong.mss_path`); the log's path limit is the opening one cut by the
learned path (`RowPathCong.path_sync`). -/
theorem send_fits_path
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hntw : row.state ≠ .TimeWait) (hnss : row.state ≠ .SynSent) {n : Nat}
    (hb : n ≤ 20 + rowOptions row + row.agreed.send_mss.val) :
    n ≤ cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row) inc.proto := by
  have hft := C.hft
  have hsv : row.agreed.send_mss.val = row.incarnation.agreed.send_mss.val := rfl
  have hag : row.agreed.send_mss.val = 0 ∨ row.agreed.send_mss.val + rowOptions row ≤ inc.agreed.sendMss := by
    have h1 := (C.hrm0.agreed_sync hft hnss).1
    have h2 := Nat.min_le_left inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val
    generalize min inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val = least at h1 h2
    unfold rowOptions
    cases hs : row.agreed.stamps <;> simp only [hs] at h1 ⊢ <;> omega
  have hpl20 := cfgPath_ge_twenty C
  have hsm := sendMss_le_smss C hnss
  have hsync := C.hpathRow.path_sync hft (config.receive_bytes (slotRecordId at_ row)) key
  have hmp := C.hpathRow.mss_path hft hntw
  have hfl := C.hpathRow.path_floor hft
  rw [cfgPath_nil] at hsync
  unfold fixedHeaderLen at hsync
  have hmms := TcpLayerTopRowPath.deviceMss_val_mms row deviceMtu
  have hge := TcpLayerDeviceMms.ge_twenty (rowIpVersion row) deviceMtu.val
  have hmax : tcpDeviceMms (rowIpVersion row) deviceMtu.val ≤ 65535 := by
    cases rowIpVersion row
    · exact (TcpLayerDeviceMms.v4_le _).trans (by decide)
    · exact TcpLayerDeviceMms.v6_le _
  have hdev : row.agreed.send_mss.val + rowOptions row ≤
      (TcpEffect.deviceMss row.ends.network deviceMtu).val := C.hrm0.device_mss_sync hft
  generalize cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row) inc.proto = PL at hsync hpl20 ⊢
  by_cases hfar : row.send_cold.path_mss = seq.FAR
  · have hfv : row.send_cold.path_mss.val = 18446744073709551615 := by
      rw [hfar, seq.FAR_val]
    rcases hnet : row.ends.network with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hst : row.agreed.stamps <;>
      simp only [rowIpVersion, rowOptions, hnet, hst] at hsync hag hb hmms hge hdev hpl20 hmax <;> omega
  · have hcm := hmp hfar
    rcases hnet : row.ends.network with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hst : row.agreed.stamps <;>
      simp only [rowIpVersion, rowOptions, hnet, hst] at hsync hag hb hcm hmms hge hdev hpl20 hmax <;> omega

/-- **The octets of the row's segment fit the path limit** (RFC 9293 section 3.7.1, MMS_S;
RFC 7323 section 5.7). A segment with text, or without text and without SYN, of a live row past
SYN-SENT is within the fixed header, the row's option octets and SendMSS (`emit_len_le`,
`bare_len_le`), which `send_fits_path` places within the path limit. A SYN or SYN,ACK is at most
40 octets (`syn_len_le`), and the learned path MSS is at least 28 (`RowPathCong.path_floor`). A
TIME-WAIT row sends a bare ACK and holds no out-of-order runs (`RowReads.closing_tw_early`), so
at most the fixed header and the Timestamps octets go, 32, and every path limit the log records
is at least 32 (`path_room`). -/
theorem bytes_le_path
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).bytes.length ≤
      cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row) inc.proto := by
  show (tcpOcts out'.val).length ≤ _
  have hft := C.hft
  have hwf := (C.hRows.slot_wf at_ row C.hslot).send_ring
  have hsynb := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  by_cases htw : row.state = .TimeWait
  · obtain ⟨h0, hsf⟩ := C.hff.tw_ack_only htw
    have hsyn : s'.built.plan.flags.val.testBit 1 = false := by
      rw [← hsynb, hsf]; rewrite [arrive.SYN_eq]; decide
    have hb := (TcpLayerTopEmitSendWireLen.bare_len_le _ _ _ _ (bufLaw laws) (runsLaw laws) row
      s'.built hd.len out out' C.ready hwf C.hspan C.hwr hsyn (by rw [h0]; rfl)).2
      (C.hreads.closing_tw_early (Or.inr htw))
    have hopt : rowOptions row ≤ 12 := by unfold rowOptions; split <;> decide
    -- The device carries the bare ACK: `device_mss_sync` puts the row's option octets within
    -- the device MSS.
    have hinit : 20 + rowOptions row ≤ ((tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).pathVersion
        (rowIpVersion row)).initialPathLimit := by
      have h0 := cfgPath_nil (deviceMtu := deviceMtu) (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row)
      unfold cfgPath pathLimit at h0
      rw [List.foldl_nil] at h0
      rw [h0]
      have hmms := TcpLayerTopRowPath.deviceMss_val_mms row deviceMtu
      have hge := TcpLayerDeviceMms.ge_twenty (rowIpVersion row) deviceMtu.val
      have hdev : row.agreed.send_mss.val + rowOptions row ≤
          (TcpEffect.deviceMss row.ends.network deviceMtu).val := C.hrm0.device_mss_sync hft
      omega
    have hpl := TcpLayerTopRowPath.pathLimit_ge_of _ inc.proto (20 + rowOptions row) hinit (fun e he t n hn => by
      have := C.hrm0.path_room e he t n hn
      unfold fixedHeaderLen at this
      omega)
    unfold cfgPath
    omega
  · by_cases hsyn : s'.built.plan.flags.val.testBit 1 = true
    · have hb := TcpLayerTopEmitSendWireLen.syn_len_le _ _ _ _ (bufLaw laws) (runsLaw laws) row
        s'.built hd.len out out' C.ready hwf C.hspan C.hwr hsyn
      have hsync := C.hpathRow.path_sync hft (config.receive_bytes (slotRecordId at_ row)) key
      have hfl := C.hpathRow.path_floor hft
      rw [cfgPath_nil] at hsync
      unfold fixedHeaderLen at hsync
      -- the SYN's 40 octets fit: the opening MMS_S is at least 48 octets, an IPv6 row running
      -- on a device of IP MTU 0 or at least 1280 (`v6_device`, RFC 8200 section 5)
      have hv6 := C.hrm0.v6_device hft
      obtain ⟨_, hrelE⟩ := C.hrelE
      have hrange := hrelE.clock_inv.device_mtu_range
      have hmms : 48 ≤ tcpDeviceMms (rowIpVersion row) deviceMtu.val := by
        unfold rowIpVersion
        revert hv6
        cases row.ends.network with
        | V4 _ _ =>
          intro _
          simp only [tcpDeviceMms]
          rcases hrange with z | ⟨lo, _⟩
          · rw [z]; simp
          · split <;> omega
        | V6 _ _ =>
          intro dev
          simp only [tcpDeviceMms]
          rcases dev with z | big
          · rw [z]; simp
          · split <;> omega
      omega
    · have hsyn' : s'.built.plan.flags.val.testBit 1 = false := Bool.eq_false_iff.mpr hsyn
      have hnss : row.state ≠ .SynSent := fun h => by
        rw [(C.hff.synSent_only h).2.2] at hsyn'
        cases hsyn'
      refine send_fits_path C htw hnss ?_
      by_cases hpos : 0 < s'.built.plan.text.val
      · exact TcpLayerTopEmitSendWireLen.emit_len_le _ _ _ _ (bufLaw laws) (runsLaw laws) row
          s'.built hd.len out out' C.ready hwf C.hspan C.hwr hpos (textFits_of_ctx C hpos)
      · exact (TcpLayerTopEmitSendWireLen.bare_len_le _ _ _ _ (bufLaw laws) (runsLaw laws) row
          s'.built hd.len out out' C.ready hwf C.hspan C.hwr hsyn' (by omega)).1

/-- RFC 9293 section 3.7.1: the row's segment fits MMS_S (`bytes_le_path`). -/
theorem mmsS_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    List.length (emitTx s' row inc hd out' seg).bytes + (emitTx s' row inc hd out' seg).loc.ipOptionSize ≤
      mmsSFor ((tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).pathVersion (rowNet row.ends.network).version)
        inc.proto (emitTx s' row inc hd out' seg) := by
  rw [emitTx_ipOptionSize, Nat.add_zero, mmsS_eq]
  exact bytes_le_path C

/-- RFC 7323 section 5.7: under PAWS the row's segment goes with Don't Fragment set and fits the
path limit (`mmsS_of_ctx`: no probe limit, so MMS_S is the path limit). -/
theorem pathMtu_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    PathMtuSendOk ((tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).pathVersion (rowNet row.ends.network).version)
      inc.agreed inc.proto (emitTx s' row inc hd out' seg) := by
  intro _ _
  refine ⟨emitTx_dontFragment .., ?_⟩
  rw [emitTx_pathProbeLimit]
  have h := mmsS_of_ctx C
  unfold mmsSFor at h
  rw [emitTx_pathProbeLimit] at h
  exact h

end TcpLayerTopEmitSendHSizesFill
