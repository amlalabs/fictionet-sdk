import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceivedOfTcb

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcHostRx

variable {Message : Type}

theorem hostReads_snoc_conn_received {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (hph : phase last.agreed last.proto ≠ .start)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hreopen : IncReopens (ownConfig cfgOf nm) secret tolPpm
      (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]))
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (afterOk :
      let ev := HostEv.conn nm (⟨some last.pair, none, .entry (.received x m)⟩ : Tagged Message)
      let extended := TcpLayerTopRecoverable.extendLast last (.entry (.received x m))
      let records := fun n => if n = nm then init ++ [extended] else cs n
      extended.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer (log ++ [ev]) records nm extended)
        (hostHandedOff (log ++ [ev]) records nm extended)) :
    let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.received x m)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.received x m)] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  exact hostReads_snoc_conn_received_of_tcb hreads hmem hcs_nm hend (.inl hph) htime
    hfits hno_reopen_act hreopen hdispatch complete afterOk

#print axioms hostReads_snoc_conn_received

end TcpLayerTopDataRfcHostRx
