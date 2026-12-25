import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Lemmas.NothingLeft.FirstSyn
import TcpLayer.Top.Calls.Relation

/-! # Before the host wakes, a first SYN that did not go was put off

RFC 9293 3.10.1 ("a SYN segment of the form <SEQ=ISS><CTL=SYN> is sent") and 3.10.7.2 ("a SYN segment is sent
of the form: <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). At a time before the wake, a connection that sent no SYN yet is
one the layer below put off at the host's clock. Under every reading of the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64} {t : Nat}

/-- A SYN,ACK still owed was put off. -/
theorem nothing_left_syn_ack (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (later : t < w.val) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) (asked : phase c.agreed (proj (entries log)) = .synReceived)
    (unsent : ourSyns (proj (entries log)) = []) : PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := TcpLayerLetGo.open_now reads named now_
  exact first_syn_put_off inv.toRel run later reads named member live
    (.inl fun start => by cases asked.symm.trans start) unsent

/-- The SYN of a dial (`activeOpen`: the last OPEN on record was active) that did not go was put off. -/
theorem nothing_left_dial (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (later : t < w.val) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) (dialled : activeOpen log = true)
    (unsent : ourSyns (proj (entries log)) = []) : PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := TcpLayerLetGo.open_now reads named now_
  exact first_syn_put_off inv.toRel run later reads named member live (.inr dialled) unsent

end TcpTop
