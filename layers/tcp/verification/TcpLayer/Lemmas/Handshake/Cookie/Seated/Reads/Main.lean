import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.LogClauses

/-!
# The four row reads the SYN-RECEIVED go lemmas read

`synrecv_max`, `first_syn_ack`, `probe_sync` and `ka_off_probes` of the seated
row: the clauses `synRecv_go_procRowOk` reads of the old row.
`c` = `cookieSynAckSent seatedRow sent` (the seated row before the confirming
<ACK> is taken), `incB` = `seatInc inc p a r rm s sm` (the record's log with
the rebuilt <SYN> and <SYN,ACK>). Each `seated_<field>` is typed as the
`TcpLayerTopRowReads.RowReads` field of that name for `c` and `incB`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopRowReads

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- `ka_off_probes` of the seated row. -/
theorem seated_ka_off_probes
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent).state → (TcpEffect.cookieSynAckSent seatedRow sent).keep_alive_ms = seq.FAR → (TcpEffect.cookieSynAckSent seatedRow sent).probes_unanswered = 0#u8 :=
  SeatedFacts.ka_off_probes (run.seatedFacts op)

/-- `probe_sync` of the seated row. -/
theorem seated_probe_sync
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent).state →
                       ((TcpEffect.cookieSynAckSent seatedRow sent).retrans.probe_seen = true ↔
                         ((withPrefix (seatInc inc p a r rm s sm).proto).any fun pe => match pe.2 with
                           | .sent x => isEffProbe (seatInc inc p a r rm s sm).agreed pe.1 x.seg | _ => false) = true) ∧
                       ((TcpEffect.cookieSynAckSent seatedRow sent).probe_answered = conn.Answered.Yes → (TcpEffect.cookieSynAckSent seatedRow sent).retrans.probe_seen = true) :=
  SeatedFacts.probe_sync (run.seatedFacts op) op.shape op.proto

/-- `synrecv_max` of the seated row. -/
theorem seated_synrecv_max
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    SynRecvMaxLe (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.synrecv_max (run.seatedFacts op)

/-- `first_syn_ack` of the seated row. -/
theorem seated_first_syn_ack
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    FirstSynAckOwed (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.first_syn_ack (run.seatedFacts op) op.shape op.proto


end TcpLayerCookieSeatedPremises

#print axioms TcpLayerCookieSeatedPremises.seated_ka_off_probes
#print axioms TcpLayerCookieSeatedPremises.seated_probe_sync
#print axioms TcpLayerCookieSeatedPremises.seated_synrecv_max
#print axioms TcpLayerCookieSeatedPremises.seated_first_syn_ack
