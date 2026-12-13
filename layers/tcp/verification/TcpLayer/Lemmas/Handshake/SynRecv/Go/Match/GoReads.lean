import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen

/-! # The row reads the SYN-RECEIVED go lemmas read

`SynRecvGoReads row inc`: the four clauses of `RowReads row inc` that the
SYN-RECEIVED go lemmas (`TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_procRowOk`
and the lemmas it calls) read of the old row: `ka_off_probes`, `probe_sync`,
`synrecv_max` and `first_syn_ack`. `RowReads.goReads` reads them off the row
reads.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowReads

/-- The clauses of `RowReads row inc` the SYN-RECEIVED go lemmas read, each as
the field of that name. -/
structure SynRecvGoReads {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  ka_off_probes  : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8
  probe_sync     : HasFourTuple row.state →
                     (row.retrans.probe_seen = true ↔
                       ((withPrefix inc.proto).any fun pe => match pe.2 with
                         | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
                     (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true)
  synrecv_max : SynRecvMaxLe row
  first_syn_ack : FirstSynAckOwed row inc

/-- The row reads give the clauses the SYN-RECEIVED go lemmas read. -/
theorem RowReads.goReads {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowReads deviceMtu row inc) : SynRecvGoReads row inc :=
  ⟨h.ka_off_probes, h.probe_sync, h.synrecv_max, h.first_syn_ack⟩

end TcpLayerTopRowReads
