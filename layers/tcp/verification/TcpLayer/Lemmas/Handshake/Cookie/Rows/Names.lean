import TcpLayer.Lemmas.Handshake.Cookie.Inv.Events
import TcpLayer.Lemmas.Handshake.Cookie.Host2.Congr
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin

/-!
# The names of the log after a seated cookie confirmation

The events of a seated cookie confirmation (`openEvs nm … ++ rest`) are all
events of the record `nm` the log already names: the log names no new record
(`names_seated`), and `seatedLogs` agrees with the plain update of record
`nm`'s logs on every name of the new log (`seatedLogs_agree_seated`), so the
clauses part (c) states at `Function.update` read the same at `seatedLogs`.
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataHostBurst TcpLayerCookieShape

set_option autoImplicit false

namespace TcpLayerCookieRows

variable {l : List (CallsEv Msg)} {nm : Nat} {p : Pair Address} {r : Rx} {rm : RecvMore} {sx : Tx}
  {sm : SendMore} {y : Rx} {ym : RecvMore} {rest : List (CallsEv Msg)}

/-- The log after the events names the records the log before named. -/
theorem names_seated (hin : nm ∈ names (toHostLog l)) (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    ∀ n, n ∈ names (toHostLog (l ++ (openEvs nm p r rm sx sm y ym ++ rest))) ↔
      n ∈ names (toHostLog l) := by
  intro n
  rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append, List.mem_append]
  constructor
  · rintro (hn | hn)
    · exact hn
    · rw [names_of_quiet (TcpLayerCookieInv.quiet_open synAt synAckAt hrest) n hn]; exact hin
  · exact Or.inl

/-- `seatedLogs` is the update of record `nm`'s logs on every name of the new log. -/
theorem seatedLogs_agree_seated (cs : Nat → List (Inc Msg)) (new : List (Inc Msg))
    (hin : nm ∈ names (toHostLog l)) (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    ∀ n ∈ names (toHostLog (l ++ (openEvs nm p r rm sx sm y ym ++ rest))),
      TcpLayerCookieHost2.seatedLogs cs (toHostLog l) nm new n = Function.update cs nm new n :=
  fun n hn => TcpLayerCookieHost2.seatedLogs_agree cs (toHostLog l) nm new n
    ((names_seated hin synAt synAckAt hrest n).mp hn)

end TcpLayerCookieRows
