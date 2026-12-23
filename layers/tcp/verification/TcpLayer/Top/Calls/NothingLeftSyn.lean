import TcpLayer.Lemmas.NothingLeft.FirstSyn

/-! # Once the host has no segment left, a first SYN that did not go was put off

RFC 9293 3.10.1 ("a SYN segment of the form <SEQ=ISS><CTL=SYN> is sent") and 3.10.7.2 ("a SYN segment is sent
of the form: <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). After a `prepare` with no segment, a connection that
sent no SYN yet is one the layer below put off at this very time. Under every reading of the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle}

/-- A SYN,ACK still owed was put off. -/
theorem nothing_left_syn_ack (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (asked : phase inc.agreed inc.proto = .synReceived)
    (unsent : ourSyns inc.proto = []) :
    Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es) :=
  first_syn_put_off rel none_ rel' reads named member live (.inl (by rw [asked]; exact nofun)) unsent

/-- The SYN of a dial (`activeOpen`: the last OPEN on record was active) that did not go was put off. -/
theorem nothing_left_dial (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (dialled : activeOpen inc.log = true)
    (unsent : ourSyns inc.proto = []) :
    Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es) :=
  first_syn_put_off rel none_ rel' reads named member live (.inr dialled) unsent

end TcpTop
