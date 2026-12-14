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
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCloseInc`): the record's last log after a closing tick

A tick that closes a row appends to the last connection log `inc` of the row's
record `nm` the entries `E` (`extendMany inc (E.map Ev.entry)`), which end the
connection: their only protocol event is `.closed t cause`. Given that the grown
entry list meets the RFC (`EndpointTraceUntimed`, `NoPendingEndpointObligations`,
`RetransmittedOnExpiry`, `ActiveOpenSentOk`, from `TcpLayerTopTimersCloseRfc`),
`close_record` proves what Frame B asks of the new last log: the host reads the
grown log with the record's last log extended (`csAppend`), the new last log meets
`ClosedIncOk` (its ACK-deadline part from the reading before the tick, through
`Uniq.ackDeadlinesOkCalls_of_recoverable` and
`Uniq.unacked_needsAck_deadline_of_recoverable`), and it keeps the reading's
per-log facts.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag extendMany_log proto_extendMany
  hostReads_append_tick_reopens)
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopHandshakeReclaim (ended_snoc_closed owedReplies_snoc_closed
  pendingAbort_snoc_closed ourSyns_snoc_closed rxs_snoc_closed withPrefix_snoc)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseInc

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem entries_map_entry {M : Type} : ∀ E : List (Entry M), entries (E.map Ev.entry) = E
  | [] => rfl
  | e :: rest => by simp only [List.map_cons, entries]; rw [entries_map_entry rest]

theorem peerSyns_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    peerSyns (p ++ [.closed t c]) = peerSyns p := by
  unfold peerSyns
  rw [rxs_snoc_closed, withPrefix_snoc]
  have hfs : ∀ (f : List Event × Event → Option Segment), f (p, Event.closed t c) = none →
      (withPrefix p ++ [(p, Event.closed t c)]).findSome? f = (withPrefix p).findSome? f :=
    fun f hf => by
      rw [List.findSome?_append]
      cases (withPrefix p).findSome? f <;> simp [hf]
  dsimp only
  rw [hfs _ rfl]

theorem crossingSyns_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    crossingSyns (p ++ [.closed t c]) = crossingSyns p := by
  unfold crossingSyns
  rw [ourSyns_snoc_closed, rxs_snoc_closed]

/-- A terminal close preserves the recorded SYN options and makes the next
incarnation fresh. -/
theorem incFacts_of_close {inc terminal : Inc Msg} {t : Nat} {cause : CloseCause}
    (reopenClean : ∀ y m, (terminal.start = .reopened ∧
      terminal.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    (syns : Uniq.SynsWsConsistent inc.proto)
    (proto : terminal.proto = inc.proto ++ [.closed t cause])
    (fresh : nextStart terminal.toConn = .fresh) :
    TcpLayerTopTimersTickFrameRe.IncFacts terminal := by
  refine ⟨reopenClean, fun h => ?_, ?_⟩
  · rw [fresh] at h
    cases h
  · intro noCrossing
    rw [proto, crossingSyns_snoc_closed] at noCrossing
    rw [proto, ourSyns_snoc_closed, peerSyns_snoc_closed]
    exact syns noCrossing

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The record's last log after a closing tick.** -/
theorem close_record {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm t : Nat}
    {pre : List (Inc Msg)} {inc : Inc Msg} {E : List (Entry Msg)} {cause : CloseCause}
    {p : Lookup.Pair AddressesRoutes.Address} {net : Network}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l))
    (hcs : cs nm = pre ++ [inc])
    (hp : p = inc.pair)
    (hcl : Uniq.AllReopenClean (cs nm))
    (hls : Uniq.AllListenStartClean (cs nm))
    (hws : Uniq.SynsWsConsistent inc.proto)
    (hne_end : ended inc.proto = false)
    (hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = t)
    (ht : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hE : ∀ e ∈ E, CloseEntry t e)
    (hproj : proj E = [.closed t cause])
    (hcause : cause ≠ .toListenTimeout)
    (notHard : ∀ passive, cause ≠ .hardIcmp passive)
    (hnet : network inc.pair = some net)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ E) inc.start.isReopened
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc)
      (inc.own.any Ev.isRebuilt))
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log ++ E)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hret : RetransmittedOnExpiry inc.agreed (entries inc.log ++ E))
    (hact : ActiveOpenSentOk net inc.agreed (entries inc.log ++ E))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (notHandOff : cause ≠ .handOff) :
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ E.map (closeEv nm p))) (csAppend cs nm pre inc (E.map Ev.entry)) (tcpCookieTags cookieKey) ∧
    ClosedIncOk config key cookieKey deviceMtu (l ++ E.map (closeEv nm p)) nm (extendMany inc (E.map Ev.entry)) ∧
      (∀ y m, ((extendMany inc (E.map Ev.entry)).start = .reopened ∧
        (extendMany inc (E.map Ev.entry)).carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false) ∧
    (TcpProtoSpec.nextStart (extendMany inc (E.map Ev.entry)).toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix
        (extendMany inc (E.map Ev.entry)).agreed (extendMany inc (E.map Ev.entry)).log)) = []) ∧
    (TcpProtoSpec.crossingSyns (extendMany inc (E.map Ev.entry)).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (extendMany inc (E.map Ev.entry)).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (extendMany inc (E.map Ev.entry)).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (extendMany inc (E.map Ev.entry)).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (extendMany inc (E.map Ev.entry)).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)) := by
  have hent : entries (extendMany inc (E.map Ev.entry)).log = entries inc.log ++ E := by
    rw [extendMany_log, TcpLayerTopRecoverable.entries_append, entries_map_entry]
  have hproto : (extendMany inc (E.map Ev.entry)).proto = inc.proto ++ [.closed t cause] := by
    rw [proto_extendMany, entries_map_entry, hproj]
  have hEt : ∀ e ∈ E, e.time = t := fun e he => closeEntry_time (hE e he)
  have hEq : ∀ e ∈ E, TcpLayerTopTimersTickReads.QuietEntry e := by
    intro e he
    apply closeEntry_quiet (hE e he)
    intro t0 passive equal
    have member : Event.closed t0 (.hardIcmp passive) ∈ proj E :=
      List.mem_filterMap.2 ⟨e, he, by rw [equal]; rfl⟩
    rw [hproj, List.mem_singleton] at member
    exact notHard passive (Event.closed.inj member).2.symm
  have hEl : ∀ t0, Entry.wire (.closed t0 .toListenTimeout) ∉ E := by
    intro t0 hm
    have hin : Event.closed t0 .toListenTimeout ∈ proj E := List.mem_filterMap.2 ⟨_, hm, rfl⟩
    rw [hproj, List.mem_singleton] at hin
    injection hin with _ hc
    exact hcause hc.symm
  have hfresh : nextStart (extendMany inc (E.map Ev.entry)).toConn = .fresh := by
    unfold nextStart
    rw [show (extendMany inc (E.map Ev.entry)).toConn.proto = inc.proto ++ [.closed t cause]
      from hproto, List.getLast?_concat]
    cases cause <;> first | rfl | exact (hcause rfl).elim | exact (notHard _ rfl).elim
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ List.mem_cons_self
  have hlast : (cs nm).getLast? = some inc := by rw [hcs]; exact List.getLast?_concat
  obtain ⟨net0, hnet0, hown0, _⟩ := (hR.1 nm hnm).incOk inc hinc_mem
  have hnn : net0 = net := Option.some.inj (hnet0.symm.trans hnet)
  subst hnn
  have ordinary := no_handoff_of_close_projection hproj notHandOff
  have hok : (extendMany inc (E.map Ev.entry)).Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (hostStaleOffer (toHostLog l) cs nm inc)
        (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net0, hnet, fun e he => ?_, by
      rw [hent]
      exact htr.cookie_eq (TcpLayerCookie.any_isRebuilt_append fun e member => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl).symm⟩
    rcases List.mem_append.1 he with h1 | h1
    · exact hown0 e h1
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
      rcases hE x hx with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl <;> trivial
  have hR' := hostReads_append_tick_reopens hR hnm hcs hp E ht hEt hEq hEl (fun _ => hfresh) complete ordinary hok
  have hL : toHostLog (l ++ E.map (closeEv nm p)) =
      toHostLog l ++ (E.map (tickTag p)).map (HostEv.conn nm) := by
    rw [toHostLog_append, toHostLog_closeEvs]
  have hended : ended (extendMany inc (E.map Ev.entry)).proto = true := by
    rw [hproto]; exact ended_snoc_closed _ _ _
  have hframe := closeEvs_frame (nm := nm) (p := p) hE
  refine ⟨hL ▸ hR', ClosedIncOk.of_ended hended hnet ?_ ?_ ?_ ?_ ?_ ?_,
    incFacts_of_close (fun y m h => hcl inc hinc_mem y m h) hws hproto hfresh⟩
  · rw [hproto]
    exact owedReplies_snoc_closed _ _ _ _
  · rw [hproto]
    exact pendingAbort_snoc_closed _ _ _ _
  · rw [hent]
    exact (by exact_flag hno)
  · rw [hent]
    exact hret
  · rw [hent]
    exact hact
  · intro hrec
    have hown_es : ∀ e ∈ E.map (closeEv nm p), (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
      fun e he => ⟨(hframe.2.2.2.1 e he).1, (hframe.2.2.2.1 e he).2.1⟩
    have hrec0 := recoverable_back_list (E.map (closeEv nm p)) l hown_es hframe.2.2.2.2.1
      (le_of_eq hlat) hrec
    rw [hlat] at hrec0
    have hack := Uniq.ackDeadlinesOkCalls_of_recoverable hR ht hrec0 hnm hcl hls hinc_mem hws
    have hmiss := Uniq.unacked_needsAck_deadline_of_recoverable hR ht hrec0 hnm hcl hls hlast
      hne_end hws
    obtain ⟨h1, h2⟩ :=
      TcpLayerTopRecoverable.ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := cause)
        hack hmiss
    rw [hproto]
    exact ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right h1,
      TcpLayerTopRecoverable.finishedAckOkCalls_append_right h2⟩

end

end TcpLayerTopTimersTickCloseInc
