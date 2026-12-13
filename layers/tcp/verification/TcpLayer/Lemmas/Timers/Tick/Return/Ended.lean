import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickReturnEnded`): the log an R2 return ends

An R2 return (`TcpLayerTopTimersTickReturnRun`) logs, for the row's record, the R1 negative
advice, the R1 report the first time R1 is reached with reports on, the expiry, and the
deletion `.wire (.closed t .toListenTimeout)` (`retAll t fresh`).
They end the record's last log `inc`: `endInc inc (retEntries t fresh) t`
(`TcpLayerTopTimersTickReturnReads.endInc`).

* `retEntries`, `retAll`: the entries, and their call events through
  `TcpLayerTopTimersTickCloseLog.closeEv` (`retAll_close`).
* `entries_endInc`, `proto_endInc`: the ended log's entries and protocol events.
* `ended_record`: what Frame D asks of the ended log (`Inc.Ok`, `ClosedIncOk`, `IncFacts`),
  given that its entries meet the endpoint rules. The ACK-deadline part of `ClosedIncOk`
  comes from the host reading before the tick, as in
  `TcpLayerTopTimersTickCloseInc.close_record`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany tickTag QuietEntry extendMany_log proto_extendMany)
open TcpLayerTopTimersTickReturnReads (endInc closedTL)
open TcpLayerTopTimersTickCloseLog (CloseEntry closeEv closeEvs_frame)
open TcpLayerTopTimersTickCloseInc (entries_map_entry crossingSyns_snoc_closed
  peerSyns_snoc_closed)
open TcpLayerTopTimersTickFrameRe (IncFacts)
open TcpLayerTopHandshakeReclaim (ended_snoc_closed owedReplies_snoc_closed
  pendingAbort_snoc_closed ourSyns_snoc_closed)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickReturnEnded

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The entries an R2 return logs at `t` before the deletion: the R1 negative advice, the R1
report when `fresh`, the expiry. -/
def retEntries (t : Nat) (fresh : Bool) : List (Entry Msg) :=
  [.negativeAdvice t] ++ (if fresh then [.report t .excessiveRetransmission] else []) ++
    [.timerExpired t]

/-- Everything an R2 return logs at `t`, the deletion last. -/
def retAll (t : Nat) (fresh : Bool) : List (Entry Msg) := retEntries t fresh ++ [closedTL t]

theorem retAll_close (t : Nat) (fresh : Bool) : ∀ e ∈ retAll t fresh, CloseEntry t e := by
  intro e he
  unfold retAll retEntries at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((h | h) | h) | h
  · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · cases fresh <;> simp at h; subst h; exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · subst h; exact Or.inl rfl
  · subst h; exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem proj_retEntries (t : Nat) (fresh : Bool) : proj (retEntries t fresh) = [] := by
  cases fresh <;> rfl

theorem retEntries_quiet (t : Nat) (fresh : Bool) : ∀ e ∈ retEntries t fresh, QuietEntry e :=
  fun e he => by
    cases fresh <;> simp [retEntries] at he <;>
      rcases he with rfl | he <;> first | trivial | rcases he with rfl | rfl <;> trivial

theorem retEntries_time (t : Nat) (fresh : Bool) : ∀ e ∈ retEntries t fresh, e.time = t :=
  fun e he => TcpLayerTopTimersTickCloseLog.closeEntry_time
    (retAll_close t fresh e (List.mem_append_left _ he))

theorem entries_endInc (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    entries (endInc c E t).log = entries c.log ++ (E ++ [closedTL t]) := by
  unfold endInc
  rw [extendMany_log, TcpLayerTopRecoverable.entries_append, entries_map_entry]

theorem proto_endInc (c : Inc Msg) {E : List (Entry Msg)} (t : Nat) (hE : proj E = []) :
    (endInc c E t).proto = c.proto ++ [.closed t .toListenTimeout] := by
  unfold endInc
  rw [proto_extendMany, entries_map_entry, TcpLayerTopDataRfc.proj_append, hE]
  rfl

/-- Everything a passive R2 return to LISTEN logs at `t`, with an optional
abandoned-SEND notice after the close. -/
def retListenAll (t : Nat) (fresh : Bool) (abandoned : Option Nat) : List (Entry Msg) :=
  retAll t fresh ++ match abandoned with | none => [] | some n => [.report t (.abandoned n)]

/-- The ended incarnation of a passive R2 return to LISTEN. -/
def endIncListen (c : Inc Msg) (t : Nat) (fresh : Bool) (abandoned : Option Nat) : Inc Msg :=
  extendMany c ((retListenAll t fresh abandoned).map Ev.entry)

theorem retListenAll_close (t : Nat) (fresh : Bool) (abandoned : Option Nat) :
    ∀ e ∈ retListenAll t fresh abandoned, CloseEntry t e := by
  intro e he
  unfold retListenAll at he
  rcases List.mem_append.mp he with old | extra
  · exact retAll_close t fresh e old
  · cases abandoned with
    | none => simp at extra
    | some n =>
      rw [List.mem_singleton] at extra
      subst e
      exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))

theorem entries_endIncListen (c : Inc Msg) (t : Nat) (fresh : Bool) (abandoned : Option Nat) :
    entries (endIncListen c t fresh abandoned).log =
      entries c.log ++ retListenAll t fresh abandoned := by
  unfold endIncListen
  rw [extendMany_log, TcpLayerTopRecoverable.entries_append, entries_map_entry]

theorem proto_endIncListen (c : Inc Msg) (t : Nat) (fresh : Bool) (abandoned : Option Nat) :
    (endIncListen c t fresh abandoned).proto = c.proto ++ [.closed t .toListenTimeout] := by
  unfold endIncListen
  rw [proto_extendMany, entries_map_entry]
  cases fresh <;> cases abandoned <;> rfl

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The ended log of an R2 return.** Record `nm`'s logs are `pre ++ [inc]`; the tick logs
the call events of `E ++ [closedTL t]` at the host clock `t`, `E` closing entries with no
protocol event. Given that the grown entries meet the endpoint rules, the ended log is
correct for its pair, meets `ClosedIncOk` after the tick, and keeps the per-log facts
`RowsInv` asks (`IncFacts`), its return to LISTEN carrying a clean LISTEN log (`hlsc`). -/
theorem ended_record {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm t : Nat}
    {pre : List (Inc Msg)} {inc : Inc Msg} {E : List (Entry Msg)}
    {p : Lookup.Pair AddressesRoutes.Address} {net : Network}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l))
    (hcs : cs nm = pre ++ [inc])
    (hcl : Uniq.AllReopenClean (cs nm))
    (hls : Uniq.AllListenStartClean (cs nm))
    (hws : Uniq.SynsWsConsistent inc.proto)
    (hne_end : ended inc.proto = false)
    (hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = t)
    (ht : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hE : ∀ e ∈ E ++ [closedTL t], CloseEntry t e)
    (hEp : proj E = [])
    (hnet : network inc.pair = some net)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ (E ++ [closedTL t])) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ (E ++ [closedTL t])) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hret : RetransmittedOnExpiry inc.agreed (entries inc.log ++ (E ++ [closedTL t])))
    (hact : ActiveOpenSentOk net inc.agreed (entries inc.log ++ (E ++ [closedTL t])))
    (hlsc : TcpProtoSpec.nextStart (endInc inc E t).toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries
        (TcpProtoSpec.startPrefix (endInc inc E t).agreed (endInc inc E t).log)) = []) :
    (endInc inc E t).Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig ∧
    ClosedIncOk config key cookieKey deviceMtu (l ++ (E ++ [closedTL t]).map (closeEv nm p)) nm (endInc inc E t) ∧
    IncFacts (endInc inc E t) := by
  have hent := entries_endInc inc E t
  have hproto := proto_endInc inc t hEp
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ List.mem_cons_self
  have hlast : (cs nm).getLast? = some inc := by rw [hcs]; exact List.getLast?_concat
  obtain ⟨net0, hnet0, hown0, _⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnn : net0 = net := Option.some.inj (hnet0.symm.trans hnet)
  subst hnn
  have hended : ended (endInc inc E t).proto = true := by
    rw [hproto]; exact ended_snoc_closed _ _ _
  have hok : (endInc inc E t).Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig := by
    refine ⟨net0, hnet, fun e he => ?_, by rw [hent]; exact_flag htr⟩
    rcases List.mem_append.1 he with h1 | h1
    · exact hown0 e h1
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
      rcases hE x hx with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl <;> trivial
  have hframe := closeEvs_frame (nm := nm) (p := p) hE
  refine ⟨hok, ⟨hended, ⟨net0, hnet,
      by rw [hproto]; exact owedReplies_snoc_closed _ _ _ _,
      by rw [hproto]; exact pendingAbort_snoc_closed _ _ _ _,
      fun _ => hended, by rw [hent]; exact (by exact_flag hno), fun _ => Or.inr hended, fun _ => hended,
      by rw [hent]; exact hret, by rw [hent]; exact hact⟩, ?_⟩,
    ⟨fun y m h => hcl inc hinc_mem y m h, hlsc, ?_⟩⟩
  · intro hrec
    have hown_es : ∀ e ∈ (E ++ [closedTL t]).map (closeEv nm p),
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
      fun e he => ⟨(hframe.2.2.2.1 e he).1, (hframe.2.2.2.1 e he).2.1⟩
    have hrec0 := recoverable_back_list ((E ++ [closedTL t]).map (closeEv nm p)) l hown_es
      hframe.2.2.2.2.1 (le_of_eq hlat) hrec
    rw [hlat] at hrec0
    have hack := Uniq.ackDeadlinesOkCalls_of_recoverable hR ht hrec0 hnm hcl hls hinc_mem hws
    have hmiss := Uniq.unacked_needsAck_deadline_of_recoverable hR ht hrec0 hnm hcl hls hlast
      hne_end hws
    obtain ⟨h1, h2⟩ :=
      TcpLayerTopRecoverable.ackDeadlinesOkCalls_and_finishedAck_snoc_closed
        (cause := .toListenTimeout) hack hmiss
    rw [hproto]
    exact ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right h1,
      TcpLayerTopRecoverable.finishedAckOkCalls_append_right h2⟩
  · intro hc
    rw [hproto, crossingSyns_snoc_closed] at hc
    rw [hproto, ourSyns_snoc_closed, peerSyns_snoc_closed]
    exact hws hc

/-- **The ended log of a passive R2 return to LISTEN**, with optional
abandoned-SEND report after the close. -/
theorem ended_record_listen {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm t : Nat}
    {pre : List (Inc Msg)} {inc : Inc Msg} {fresh : Bool} {abandoned : Option Nat}
    {p : Lookup.Pair AddressesRoutes.Address} {net : Network}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l))
    (hcs : cs nm = pre ++ [inc])
    (hcl : Uniq.AllReopenClean (cs nm))
    (hls : Uniq.AllListenStartClean (cs nm))
    (hws : Uniq.SynsWsConsistent inc.proto)
    (hne_end : ended inc.proto = false)
    (hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = t)
    (ht : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hnet : network inc.pair = some net)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ retListenAll t fresh abandoned) inc.start.isReopened offer handed
      (inc.own.any Ev.isRebuilt))
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ retListenAll t fresh abandoned) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hlsc : TcpProtoSpec.nextStart (endIncListen inc t fresh abandoned).toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries
        (TcpProtoSpec.startPrefix (endIncListen inc t fresh abandoned).agreed
          (endIncListen inc t fresh abandoned).log)) = []) :
    (endIncListen inc t fresh abandoned).Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig offer handed ∧
    ClosedIncOk config key cookieKey deviceMtu (l ++ (retListenAll t fresh abandoned).map (closeEv nm p)) nm
      (endIncListen inc t fresh abandoned) ∧
    IncFacts (endIncListen inc t fresh abandoned) := by
  have hent := entries_endIncListen inc t fresh abandoned
  have hproto := proto_endIncListen inc t fresh abandoned
  have hE := retListenAll_close t fresh abandoned
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ List.mem_cons_self
  have hlast : (cs nm).getLast? = some inc := by rw [hcs]; exact List.getLast?_concat
  obtain ⟨net0, hnet0, hown0, _⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnn : net0 = net := Option.some.inj (hnet0.symm.trans hnet)
  subst hnn
  have hended : ended (endIncListen inc t fresh abandoned).proto = true := by
    rw [hproto]; exact ended_snoc_closed _ _ _
  have hok : (endIncListen inc t fresh abandoned).Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig offer handed := by
    refine ⟨net0, hnet, fun e he => ?_, by
      rw [hent]
      exact htr.cookie_eq (TcpLayerCookie.any_isRebuilt_append (own := inc.own)
        (es := (retListenAll t fresh abandoned).map Ev.entry)
        (fun _ m => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; rfl)).symm⟩
    rcases List.mem_append.1 he with h1 | h1
    · exact hown0 e h1
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
      rcases hE x hx with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl <;> trivial
  have hframe := closeEvs_frame (nm := nm) (p := p) hE
  refine ⟨hok, ⟨hended, ⟨net0, hnet,
      by rw [hproto]; exact owedReplies_snoc_closed _ _ _ _,
      by rw [hproto]; exact pendingAbort_snoc_closed _ _ _ _,
      fun _ => hended, by rw [hent]; exact (by exact_flag hno), fun _ => Or.inr hended, fun _ => hended,
      fun _ _ _ _ _ => Or.inr (Or.inr hended), fun _ _ _ _ _ _ _ => Or.inr hended⟩, ?_⟩,
    ⟨fun y m h => hcl inc hinc_mem y m h, hlsc, ?_⟩⟩
  · intro hrec
    have hown_es : ∀ e ∈ (retListenAll t fresh abandoned).map (closeEv nm p),
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
      fun e he => ⟨(hframe.2.2.2.1 e he).1, (hframe.2.2.2.1 e he).2.1⟩
    have hrec0 := recoverable_back_list ((retListenAll t fresh abandoned).map (closeEv nm p)) l hown_es
      hframe.2.2.2.2.1 (le_of_eq hlat) hrec
    rw [hlat] at hrec0
    have hack := Uniq.ackDeadlinesOkCalls_of_recoverable hR ht hrec0 hnm hcl hls hinc_mem hws
    have hmiss := Uniq.unacked_needsAck_deadline_of_recoverable hR ht hrec0 hnm hcl hls hlast
      hne_end hws
    obtain ⟨h1, h2⟩ :=
      TcpLayerTopRecoverable.ackDeadlinesOkCalls_and_finishedAck_snoc_closed
        (cause := .toListenTimeout) hack hmiss
    rw [hproto]
    exact ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right h1,
      TcpLayerTopRecoverable.finishedAckOkCalls_append_right h2⟩
  · intro hc
    rw [hproto, crossingSyns_snoc_closed] at hc
    rw [hproto, ourSyns_snoc_closed, peerSyns_snoc_closed]
    exact hws hc

end

end TcpLayerTopTimersTickReturnEnded
