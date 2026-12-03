import TcpLayerTopEmitSendCtx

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

set_option autoImplicit false

namespace TcpLayerTopEmitSendHSizesFill

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-! ## Reductions -/

@[simp] theorem emitTx_ipOptionSize (s' : Tcp M Bf Rn Rw Ow Ls) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) :
    (emitTx s' row inc hd out' seg).loc.ipOptionSize = 0 := rfl

@[simp] theorem emitTx_pathProbeLimit (s' : Tcp M Bf Rn Rw Ow Ls) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) :
    (emitTx s' row inc hd out' seg).pathProbeLimit = none := rfl

@[simp] theorem emitTx_dontFragment (s' : Tcp M Bf Rn Rw Ow Ls) (row : conn.Conn Bf Rn) (inc : Inc Msg)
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

/-- Not proved: needs `bytes.length ≤ pathLimit cfg inc.proto` (see `mmsS_of_ctx`). -/
theorem pathMtu_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    PathMtuSendOk ((tcpLocalConfigOf config.receive_bytes key).pathVersion (rowNet row.ends.network).version)
      inc.agreed inc.proto (emitTx s' row inc hd out' seg) := by
  intro _ _
  refine ⟨emitTx_dontFragment .., ?_⟩
  rw [emitTx_pathProbeLimit]
  sorry

/-- Not proved. `pathLimit cfg inc.proto` is cut by every `pathMtuReduced` entry of the log;
nothing in `EmitSendCtx` ties those entries to the row's segment size. The fact that does is
`RowPathCong row inc` (`RowsInvPlus.path`, the `RecordsInv` the caller of
`rowEmitStepResidual_of_minimal` holds), not a field of `EmitSendCtx`. With it, the bound
also needs the native header-plus-text size: text at most `data_mss` (SACK option octets
taken off `send_mss`) on every plan path, with the SACK blocks `write` puts out equal to the
ones the plan counted. -/
theorem mmsS_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    List.length (emitTx s' row inc hd out' seg).bytes + (emitTx s' row inc hd out' seg).loc.ipOptionSize ≤
      mmsSFor ((tcpLocalConfigOf config.receive_bytes key).pathVersion (rowNet row.ends.network).version)
        inc.proto (emitTx s' row inc hd out' seg) := by
  rw [emitTx_ipOptionSize, Nat.add_zero]
  unfold mmsSFor
  rw [emitTx_pathProbeLimit]
  sorry

/-- Not proved: needs `bytes.length ≤ min (sendMssNow .. + 20) (pathLimit ..)`
(`segSize_of_total`); the `pathLimit` half is the bound `mmsS_of_ctx` lacks. -/
theorem segSize_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    SegmentSizeOk (sendMssNow (rowNet row.ends.network).version inc.agreed inc.proto)
      (mmsSFor ((tcpLocalConfigOf config.receive_bytes key).pathVersion (rowNet row.ends.network).version)
        inc.proto (emitTx s' row inc hd out' seg))
      (emitTx s' row inc hd out' seg).loc.ipOptionSize (emitTx s' row inc hd out' seg).seg := by
  apply segSize_of_total _ _ _ C.hencs (emitTx_ipOptionSize ..)
  sorry

end TcpLayerTopEmitSendHSizesFill
