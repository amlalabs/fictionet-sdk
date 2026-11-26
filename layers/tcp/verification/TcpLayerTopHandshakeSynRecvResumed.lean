import TcpLayerTopHandshakeSynRecvToListen

/-! # A SYN-RECEIVED reopened from TIME-WAIT back to TIME-WAIT: the next log

RFC 9293 §3.6.1 (MAY-2, condition (2)) and RFC 6191: a connection reopened
from TIME-WAIT by a new SYN goes back to TIME-WAIT when that new connection
is reset (§3.10.7.4 second check) or takes an in-window SYN (fourth check).
In `rfc-form` the reopened log ends with the arrival (`RxAction.toListen`),
and the next log is the TIME-WAIT log again without the SYN that reopened it
(`Start.resumed`, carrying whether that TIME-WAIT log was itself reopened).

Pure `rfc-form` / `rfc/tcp` facts; the TIME-WAIT log's facts come from
`RowsInv.reopen_saved_sync`, which the caller projects:

* `resumedNext`: the next log (own events none, the TIME-WAIT log's agreed
  values and events but its last).
* `follows_resumed`: it follows the ended reopened log (`Follows`).
* `incOk_resumedNext`: it is correct for its pair (`Inc.Ok`).
* `resumedNext_proto`, `resumedNext_not_ended`: its protocol log is the
  TIME-WAIT log's without the SYN, and has not ended.
* `reopenOkUntimed_snoc_toListen`: the reopened log with the arrival still
  meets `ReopenOkUntimed` against the TIME-WAIT log, now with the resumed
  branch (`rest = []`, the resumed log has no events of its own yet).
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvToListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvResumed

/-- The log after a reopened log returns to TIME-WAIT: the TIME-WAIT log
`prev` again without its last event (the SYN that reopened it), with its
agreed values, no own events, for the reopened log's pair. -/
def resumedNext {M : Type} (prev inc : Inc M) : Inc M where
  start := .resumed prev.start.isReopened
  agreed := prev.agreed
  carried := prev.log.dropLast
  own := []
  pair := inc.pair

/-- A `toListen` arrival on a reopened log: the next log resumes the
TIME-WAIT log before it. -/
theorem follows_resumed {M : Type} (prev c d : Conn M) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .toListen) (hstart : c.start = .reopened)
    (hd_start : d.start = .resumed prev.start.isReopened)
    (hd_car : d.carried = prev.log.dropLast) (hd_ag : d.agreed = prev.agreed) :
    Follows (some prev) { c with own := c.own ++ [.entry (.received x m)] } d := by
  have hp := proto_snoc_rx c x m
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    unfold ended
    rw [Uniq.withPrefix_snoc, List.any_append]
    simp [hact]
  · rw [hd_start]
    unfold nextStart
    rw [hp]
    simp [hact, hstart]
  · simp only [hd_start]
    exact ⟨prev, rfl, hd_car, hd_ag, rfl⟩

theorem follows_resumedNext {M : Type} (prev inc : Inc M) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .toListen) (hstart : inc.start = .reopened) :
    Follows (some prev.toConn) ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc M).toConn
      (resumedNext prev inc).toConn :=
  follows_resumed prev.toConn inc.toConn (resumedNext prev inc).toConn x m hact hstart rfl rfl rfl

/-- Dropping a log's last event, a received segment, drops the last event of
its protocol log. -/
theorem proj_entries_dropLast_rx {M : Type} (l : List (Ev M)) (x : Rx) (m : RecvMore)
    (hl : l.getLast? = some (.entry (.received x m))) :
    proj (entries l.dropLast) = (proj (entries l)).dropLast := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rw [List.dropLast_concat, Uniq.entries_append, Uniq.proj_append]
  simp [entries, proj, Entry.event?]

theorem resumedNext_proto {M : Type} (prev inc : Inc M) (y : Rx) (m : RecvMore)
    (hlast : prev.log.getLast? = some (.entry (.received y m))) :
    (resumedNext prev inc).proto = prev.proto.dropLast := by
  show proj (entries (prev.log.dropLast ++ [])) = (proj (entries prev.log)).dropLast
  rw [List.append_nil]
  exact proj_entries_dropLast_rx prev.log y m hlast

theorem resumedNext_not_ended {M : Type} (prev inc : Inc M) (y : Rx) (m : RecvMore)
    (hlast : prev.log.getLast? = some (.entry (.received y m)))
    (hne : ended prev.proto.dropLast = false) :
    ended (resumedNext prev inc).proto = false := by
  rw [resumedNext_proto prev inc y m hlast]
  exact hne

/-- The resumed log is correct for its pair: it is the TIME-WAIT log as it
was before the SYN that reopened it (`reopen_saved_sync`). -/
theorem incOk_resumedNext {M Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (net : Network) (prev inc : Inc M)
    (hnet : network inc.pair = some net)
    (hetu : EndpointTraceUntimed cfgOf secret net tolPpm cfg prev.agreed
      (entries prev.log.dropLast) prev.start.isReopened) :
    (resumedNext prev inc).Ok cfgOf secret tolPpm cfg := by
  refine ⟨net, hnet, fun e he => by simp [resumedNext] at he, ?_⟩
  show EndpointTraceUntimed cfgOf secret net tolPpm cfg prev.agreed
    (entries (prev.log.dropLast ++ [])) prev.start.isReopened
  rw [List.append_nil]
  exact hetu

/-- A non-processed arrival leaves `SND` as it was. -/
theorem sndState_snoc_rx_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [Uniq.withPrefix_snoc, List.foldl_append]
  have hb : (x.d.action == .process) = false := by
    cases h : x.d.action <;> simp_all
  simp [sndStep, hb]

/-- `ReopenOkUntimed` of the TIME-WAIT log `old` and the reopened log
`opened` (no resumed events yet) still holds once `opened` takes the
`toListen` arrival that sends it back to TIME-WAIT, given the reopened log
with the arrival is valid and the TIME-WAIT log without its SYN is valid. -/
theorem reopenOkUntimed_snoc_toListen {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (aOld : Agreed) (old : List Event)
    (aNew : Agreed) (opened : List Event) (x : Rx)
    (hro : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened [])
    (hact : x.d.action = .toListen)
    (hv' : ValidTraceUntimed cfgOf secret net tolPpm aNew (opened ++ [.received x]))
    (hvold : ValidTraceUntimed cfgOf secret net tolPpm aOld old.dropLast) :
    ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew (opened ++ [.received x]) [] := by
  obtain ⟨h1, -, ⟨x0, y, tail, hx, hxreop, hop, ht1, hbs, har⟩, hisn, -, hTie⟩ := hro
  have hnp : x.d.action ≠ .process := by rw [hact]; decide
  refine ⟨h1, hv', ⟨x0, y, tail ++ [.received x], hx, hxreop, by rw [hop]; rfl, ht1, hbs, har⟩,
    ?_, ?_, hTie⟩
  · intro iss hss
    rw [sndState_snoc_rx_nonProcess aNew opened x hnp] at hss
    exact hisn iss hss
  · intro _
    refine ⟨by rw [List.append_nil]; exact hvold, fun _ _ e he => by cases he⟩

end TcpLayerTopHandshakeSynRecvResumed
