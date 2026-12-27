import TcpLayer.Lemmas.Data.Rfc.HostReadsSnocConnDataUser
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # A call of the application on a connection that has ended: the log

`closedIncOk_snoc_dataUser`: an ended log that owes nothing owes nothing after a SEND or a
RECEIVE, taken or refused. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRfc TcpLayerTopDataRelOnTime
open TcpLayerTopTimersTickLogParts (ClosedIncOk)

set_option autoImplicit false

namespace TcpLayerTopDataUserClosed

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The last log with one more entry. -/
abbrev withEntry (last : Inc Msg) (e : Entry Msg) : Inc Msg :=
  { last with own := last.own ++ [.entry e] }

theorem withEntry_entries (last : Inc Msg) (e : Entry Msg) :
    entries (withEntry last e).log = entries last.log ++ [e] := by
  show entries (last.carried ++ (last.own ++ [.entry e])) = entries (last.carried ++ last.own) ++ [e]
  rw [← List.append_assoc, entries_snoc_entry]

theorem withEntry_proto (last : Inc Msg) {e : Entry Msg} (he : IsDataUserEntry e) :
    (withEntry last e).proto = last.proto := by
  show proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
    proj (entries (last.carried ++ last.own))
  rw [← List.append_assoc, entries_snoc_entry]
  exact proj_snoc_none _ e (isDataUserEntry_event?_none he)

theorem closedIncOk_snoc_dataUser {config : memory.Config} {key : Std.Array U8 32#usize}
    {l l' : List (CallsEv Msg)} {nm : Nat} {last : Inc Msg} {e : Entry Msg}
    (he : IsDataUserEntry e) (ok : ClosedIncOk config key cookieKey deviceMtu l nm last)
    (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') →
      AckDeadlinesOkCalls l' nm last.agreed last.proto ∧
        FinishedAckOkCalls l' nm last.agreed last.proto) :
    ClosedIncOk config key cookieKey deviceMtu l' nm (withEntry last e) := by
  have proto := withEntry_proto last he
  have log := withEntry_entries last e
  have over : ended (proj (entries (withEntry last e).log)) = true := by
    change ended (withEntry last e).proto = true
    rw [proto]
    exact ok.1
  obtain ⟨done, ⟨net, known, replies, abort, tw, pending, closeCall, abortCall, _, _⟩, _⟩ := ok
  refine ⟨by rw [proto]; exact done, ⟨net, known, by rw [proto]; exact replies,
    by rw [proto]; exact abort, by rw [proto]; exact tw, ?_,
    fun _ => .inr (by rw [proto]; exact done), fun _ => by rw [proto]; exact done,
    fun _ _ _ _ _ => .inr (.inr over), fun _ _ _ _ _ _ _ => .inr over⟩, ?_⟩
  · rw [log]
    have flag : (withEntry last e).own.any Ev.isRebuilt = last.own.any Ev.isRebuilt :=
      TcpLayerCookie.any_isRebuilt_snoc_entry _ _
    rw [flag]
    exact noPending_snoc_dataUser he pending
  · rw [proto]
    exact timed

#print axioms closedIncOk_snoc_dataUser
end TcpLayerTopDataUserClosed
