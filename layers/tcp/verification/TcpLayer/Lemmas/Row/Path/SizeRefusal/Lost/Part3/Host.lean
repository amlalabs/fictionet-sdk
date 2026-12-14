import TcpLayer.Lemmas.Data.Rfc.React.HostReadsSnocConnNonWireReact
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty

/-! # The host log across the record after a lost segment

A size refusal taken as a lost segment ends its host log, when a congestion
state is in force, with the congestion record on the connection's record,
`.conn nm ⟨none, none, .entry (.congestion t c)⟩`, right after the segment's
`.sent`. `sent_record_host_reads` carries the host readings over that event:
the record is a reaction entry (`IsNonWireReactEntry`), so the generic step
`hostReads_snoc_conn_nonWireReact` applies once the endpoint trace holds of
the connection's log with the record (`lost_send_congestion_trace`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast)

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The host readings carry over the congestion record appended to the last
incarnation of record `nm`, whose log ends in a `.sent`, given the endpoint
trace of its log with the record. -/
theorem sent_record_host_reads {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {mid : Inc Msg}
    {pre : List (Entry Msg)} {tx : Tx} {more : SendMore} {t : Nat} {current : CongestionVars}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (named : nm ∈ names log)
    (selected : cs nm = init ++ [mid])
    (midLog : entries mid.log = pre ++ [.sent tx more])
    (logTime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ t)
    (trace : ∀ net, network mid.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg mid.agreed
        (entries mid.log ++ [.congestion t current]) mid.start.isReopened
        (hostStaleOffer log cs nm mid) (hostHandedOff log cs nm mid)
        (mid.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    HostReads cfgOf secret tolPpm cfg
      (log ++ [.conn nm ⟨none, none, .entry (.congestion t current)⟩])
      (fun n => if n = nm then
        init ++ [{ mid with own := mid.own ++ [.entry (.congestion t current)] }] else cs n)
      cookies := by
  have recorded : mid ∈ cs nm := by rw [selected]; simp
  have midOk := (hreads.1 nm named).2.2.2.2.2.2.2.2 mid recorded
  have nextOk : (extendLast mid (.entry (.congestion t current))).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer log cs nm mid) (hostHandedOff log cs nm mid) :=
    TcpLayerTopDataHostBurst.inc_ok_snoc_entry (e := .congestion t current) midOk
      (fun _ _ => by trivial) trace
  have protocol : mid.toConn.proto = proj pre ++ [.sent tx] := by
    change proj (entries mid.log) = _
    rw [midLog, TcpLayerTopDataRfc.proj_append]
    rfl
  have notListen : nextStart mid.toConn ≠ .listen := by
    unfold nextStart
    rw [protocol, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp
  exact TcpLayerTopDataRfcReact.hostReads_snoc_conn_nonWireReact
    (Or.inr (Or.inl ⟨t, current, rfl⟩)) hreads named selected logTime nextOk notListen complete

end TcpLayerSizeRefusal
