import RfcFormTcpUniqPaws
import TcpLayer.Inv.TopInv.TcpTopRel

/-! # PAWS on every reading of the stack's log

The host's own reading of its log runs PAWS on every record (`RowsInv.paws_used`). The log holds the
verdict of every arrival, so every other reading of it has the same segments refused, also one that
says of a connection that it does not use PAWS (`Uniq.old_tsval_refused`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
  {l : List (CallsEv Msg)} {h : List LayerEv}

/-- RFC 7323 Section 5.3 R1, on every reading `cs` of the log: an arrival whose TSval is older than a
TS.Recent recorded in the last 24 days is refused and not processed. -/
theorem TcpTopInv.old_tsval_refused (rel : TcpTopInv mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    {i : Nat} {x : Rx} (arrives : inc.proto[i]? = some (.received x)) {c : TsConn} {v : UInt32}
    (seen : (peerSyn (inc.proto.take i)).isSome = true)
    (used : tsOkNow inc.agreed (inc.proto.take i) = true)
    (state : tsState inc.agreed (inc.proto.take i) = some c) (valid : c.st.tsRecentValid = true)
    (reset : x.seg.header.flags.rst = false) (value : x.d.tsVal = some v)
    (old : lt32 v c.st.tsRecent = true) (recent : x.t ≤ c.lastRecordMs + tsIdleLimitMs) :
    x.d.verdict = .rejectSendAck ∧ x.d.action ≠ .process := by
  obtain ⟨own, ownReads, rows, _⟩ := rel.witness
  exact Uniq.old_tsval_refused (ownReads.1 nm named) (reads.1 nm named)
    (rows.reopen_no_syn_data nm named) (rows.listen_start_clean nm named) rfl
    (rows.paws_used nm named) member arrives seen used state valid reset value old recent

/-- RFC 7323 Section 5.5, on every reading `cs` of the log: PAWS refuses only an arrival whose TSval is
older than TS.Recent, on a connection idle for at most 24 days. -/
theorem refused_old_tsval {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    {i : Nat} {x : Rx} (arrives : inc.proto[i]? = some (.received x))
    (refused : x.d.verdict = .rejectSendAck) :
    ∃ c v, (peerSyn (inc.proto.take i)).isSome = true ∧ tsOkNow inc.agreed (inc.proto.take i) = true ∧
      tsState inc.agreed (inc.proto.take i) = some c ∧ c.st.tsRecentValid = true ∧
      x.seg.header.flags.rst = false ∧ x.d.tsVal = some v ∧ lt32 v c.st.tsRecent = true ∧
      x.t ≤ c.lastSegmentMs + tsIdleLimitMs := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  have events := trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  exact (events _ (Uniq.mem_withPrefix_of_getElem? _ arrives)).2.2.2.2.2.2.refused_old_tsval refused

end TcpLayerTopInv
