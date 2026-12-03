import TcpLayerTopEmitSendCtx
import TcpLayerTopEmitSendWireLen

/-! # Row emit: the size clauses of `SendOk` for the segment a row emits

The four size goals of `TcpLayerTopEmitSendOk.sendOk_of_ctx` (after
`refine ⟨C.hencs, ?rules, ?pathMtu, ?maxLen, ?mmsS, ?segSize⟩`):

* `maxLen_of_ctx`: the octets sent fit `maxSegmentLen` (decoding refuses longer ones).
* `pathMtu_of_ctx`, `mmsS_of_ctx`, `segSize_of_ctx`: each reduces (proved below) to one bound,
  `4 * dataOffset + data ≤ pathLimit` (and `≤ sendMss + 20` for `segSize`). -/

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

namespace TcpLayerTopEmitSendHSizesFill

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-! ## Reductions -/

@[simp] theorem emitTx_ipOptionSize (s' : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) :
    (emitTx s' row inc hd out' seg).loc.ipOptionSize = 0 := rfl

@[simp] theorem emitTx_pathProbeLimit (s' : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) :
    (emitTx s' row inc hd out' seg).pathProbeLimit = none := rfl

@[simp] theorem emitTx_dontFragment (s' : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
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

/-- `SegmentSizeOk` from the total bound: the octets sent fit both `sendMss + 20` and MMS_S. -/
theorem segSize_of_total {net : Network} (sendMss mmsS : Nat) (x : Tx)
    (henc : Encodes net x.seg x.bytes) (hip : x.loc.ipOptionSize = 0)
    (hb : x.bytes.length ≤ min (sendMss + 20) mmsS) :
    SegmentSizeOk sendMss mmsS x.loc.ipOptionSize x.seg := by
  have hl := (encodes_length henc).1
  unfold SegmentSizeOk effSndMss
  rw [hip]
  omega

/-! ## The four goals -/

theorem maxLen_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    List.length (emitTx s' row inc hd out' seg).bytes + (emitTx s' row inc hd out' seg).loc.ipOptionSize ≤
      maxSegmentLen (rowNet row.ends.network) := by
  rw [emitTx_ipOptionSize, Nat.add_zero]
  exact (encodes_length C.hencs).2

/-- Not proved. The bound it needs is the one `mmsS_of_ctx` needs (`bytes ≤ pathLimit`), under
PAWS with Timestamps in use after the send; the SYN,ACK case and the TIME-WAIT case of
`mmsS_of_ctx` stay open here for the same reasons. -/
theorem pathMtu_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    PathMtuSendOk ((tcpLocalConfigOf config.receive_bytes key).pathVersion (rowNet row.ends.network).version)
      inc.agreed inc.proto (emitTx s' row inc hd out' seg) := by
  intro _ _
  refine ⟨emitTx_dontFragment .., ?_⟩
  rw [emitTx_pathProbeLimit]
  sorry

/-- Not proved. The octets of a segment with text fit the path limit (the bound inside
`segSize_of_ctx`). Two kinds of segment have no fact in hand that bounds them:

* a SYN or SYN,ACK (up to 40 octets: MSS, window scale, Timestamps, SACK-permitted) after the
  row learned a path: `RowPathCong.path_floor` says only `12 < path_mss`, so the log's path
  limit is known to be above 32 only. Native `path_mtu` never learns a path below 28
  (`path_mtu_exact_with_floor`: the report is at least the IP header plus 48), so the clause
  `path_floor` would have to say `28 ≤ path_mss`.
* a bare ACK carrying SACK blocks (20 + 12 + 8 per block octets) in TIME-WAIT, where
  `RowPathCong` holds nothing and `path_room` puts the limit only at 32 or above; native
  `arrive_fin` clears the early runs, so a TIME-WAIT row holds none, but no invariant says so. -/
theorem mmsS_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    List.length (emitTx s' row inc hd out' seg).bytes + (emitTx s' row inc hd out' seg).loc.ipOptionSize ≤
      mmsSFor ((tcpLocalConfigOf config.receive_bytes key).pathVersion (rowNet row.ends.network).version)
        inc.proto (emitTx s' row inc hd out' seg) := by
  rw [emitTx_ipOptionSize, Nat.add_zero]
  unfold mmsSFor
  rw [emitTx_pathProbeLimit]
  sorry

/-- The text of the row's segment fits `data_mss` of the row: the plan was made on a row with
the same agreement, cold bits and early runs (`PreparedRowReady.plan_source`), and every plan's
text fits there (`plan_text_fits`). -/
theorem textFits_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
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

/-- RFC 9293 section 3.7.1 (MUST-16): the data of the row's segment fits the effective send
MSS. A segment with data goes only once our SYN is acknowledged, outside SYN-SENT and
TIME-WAIT; its octets are at most the fixed header, the row's Timestamps octets and SendMSS
(`emit_len_le`); SendMSS with those octets is within the peer's MSS and the opening path
(`agreed_sync`), and within any learned path, since SendMSS is at most SMSS (`cong_sync`) and
SMSS with those octets fits the learned path (`RowPathCong.mss_path`); the log's path limit is
the opening one cut by the learned path (`RowPathCong.path_sync`). -/
theorem segSize_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    SegmentSizeOk (sendMssNow (rowNet row.ends.network).version inc.agreed inc.proto)
      (mmsSFor ((tcpLocalConfigOf config.receive_bytes key).pathVersion (rowNet row.ends.network).version)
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
  have hest : established inc.agreed inc.proto = true := by
    unfold established
    rw [hpeer, hsa, decide_eq_true hiss]
    rfl
  -- SendMSS against the peer's MSS, the opening path and SMSS.
  have hag := (C.hrm0.agreed_sync hft hnss).1
  obtain ⟨-, hsm_cm, -⟩ := C.hrm0.cong_sync hft hest
  have hsend : sendMssNow (rowNet row.ends.network).version inc.agreed inc.proto = inc.agreed.sendMss := by
    unfold sendMssNow; simp [hpeer]
  rw [hsend]
  -- The path limit: the opening one cut by the learned path.
  have hmms : mmsSFor ((tcpLocalConfigOf config.receive_bytes key).pathVersion (rowNet row.ends.network).version)
      inc.proto (emitTx s' row inc hd out' seg) =
      cfgPath config.receive_bytes key (rowIpVersion row) inc.proto := by
    unfold mmsSFor
    rw [emitTx_pathProbeLimit]
    have hv : (rowNet row.ends.network).version = rowIpVersion row := by
      unfold rowNet rowIpVersion; cases row.ends.network <;> rfl
    rw [hv]
    rfl
  rw [hmms]
  have hsync := C.hpathRow.path_sync hft hntw config.receive_bytes key
  have hmp := C.hpathRow.mss_path hft hntw
  have hdl := C.hdlen
  rw [hlen] at hL
  have hL' : 4 * seg.header.dataOffset + seg.data.length ≤
      20 + rowOptions row + row.agreed.send_mss.val := hL
  have hdms' : dm.val ≤ row.agreed.send_mss.val := hdms
  rw [cfgPath_nil] at hsync
  unfold fixedHeaderLen at hsync
  generalize hPL : cfgPath config.receive_bytes key (rowIpVersion row) inc.proto = PL at hsync ⊢
  by_cases hfar : row.send_cold.path_mss = seq.FAR
  · have hfv : row.send_cold.path_mss.val = 18446744073709551615 := by
      rw [hfar, TcpLayerTopRowPath.far_val]; norm_num
    rcases hnet : row.ends.network with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hst : row.agreed.stamps <;>
      simp only [rowIpVersion, rowOptions, hnet, hst] at hsync hag hL' <;> omega
  · have hcm := hmp hfar
    rcases hnet : row.ends.network with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hst : row.agreed.stamps <;>
      simp only [rowIpVersion, rowOptions, hnet, hst] at hsync hag hL' hcm <;> omega

end TcpLayerTopEmitSendHSizesFill
