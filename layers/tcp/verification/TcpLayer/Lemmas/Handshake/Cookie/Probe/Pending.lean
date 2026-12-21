import TcpLayer.Lemmas.Handshake.Cookie.Probe.Trace
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Opening

/-!
# The record's obligations after a seated window probe

RFC 9293 §3.10.7.4: the record that logged the rebuilt <SYN> and <SYN,ACK>
and then the probe is SYN-RECEIVED and owes exactly the <ACK> of IRS+1
(`TcpProtoSpec.Cookie.cookie_probe_trace`), which the final row owes
(`ProbeAck.ackOwed`).

`probe_pending`: the record's phase and owed replies, from the probe's event
rule (`EventOk`, part of `ValidTraceUntimed` of the open's protocol log) and
the shut window the seated row offered.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **The record's obligations after a seated window probe.** -/
theorem probe_pending {deviceMtu : Aeneas.Std.U32} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {eff : U64}
    {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
    {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
    {s : Tx} {sm : SendMore} {y : Rx} {cfg : LocalConfig}
    (op : ProbeOpening deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r
      rm s sm y)
    (shut : y.d.rcvWnd = 0)
    (event : EventOk net cfg a ([.received r, .sent s], .received y)) :
    phase a [.received r, .sent s, .received y] = .synReceived ∧
    owedReplies a [.received r, .sent s, .received y] = [.ack (UInt32.ofBitVec peerIsn.bv + 1)] := by
  obtain ⟨-, ph, owed⟩ := Cookie.cookie_probe_trace op.confirms
    (probe_seq y.seg op.probe op.ackSeg.seq) (Or.inr shut) op.synSeg op.synAckSeg op.synTaken
    op.synAccepted event
  rw [op.answered] at owed
  exact ⟨ph, by simpa using owed⟩

end TcpLayerCookieProbe
