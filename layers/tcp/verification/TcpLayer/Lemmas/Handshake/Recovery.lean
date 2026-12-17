import RfcFormTcpCalls.PathAndReceive
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 recovery from the actual step

The Phase 1 steppers (CLOSED and LISTEN arrivals that owe a reply, ignored
host events, and the OPEN calls) build two timed facts. Both come from the
step itself, not from a blanket `Rel → Recoverable` premise.

* `closed_inc_timed_of_old`: the timed part of the post `closed_inc_ended`
  for an incarnation the step did not touch. It comes from that field's own
  post `Recoverable` input.
* `onTime_of_rel_names`: `OnTime` for events that keep `cs` and the host
  log's names, such as a non-connection host event. It comes from `OnTime`'s
  own old `Recoverable` input.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopRecoverable

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeRecovery

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The timed part of `closed_inc_ended` after a step, for an ended
incarnation whose record the step left alone (`cs' nm = cs nm`). It holds
under the post log's own recoverability. -/
theorem closed_inc_timed_of_old {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    (hclock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey))
    {nm : Nat} (hnm : nm ∈ names (toHostLog l)) (hnm' : nm ∈ names (toHostLog l'))
    (hcs : cs' nm = cs nm) {inc : Inc Msg} (hinc : inc ∈ cs nm) (hend : ended inc.proto = true)
    (hle : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') →
      AckDeadlinesOkCalls l' nm inc.agreed inc.proto ∧
      FinishedAckOkCalls l' nm inc.agreed inc.proto := by
  intro hpost
  have hhost : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l := fun e he ta hta => by
    rw [← hclock.clock_eq]; exact hclock.host_time_le e he ta hta
  have hproto : ∀ e ∈ inc.proto, e.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l' :=
    fun e he => Nat.le_trans
      (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hreads hhost hnm inc hinc e he) hle
  exact TcpLayerTopDataAlign.closed_inc_ackDeadlines_and_finished_of_recoverable hpost hreads' hnm'
    (hcs ▸ hinc) hend (hcs ▸ hrows.reopen_no_syn_data nm hnm) (hcs ▸ hrows.listen_start_clean nm hnm)
    hproto

/-- `OnTime` for events `es` that keep `cs` and the host log's names (a
non-connection host event, or events with no host part). The old log's
recoverability, which `OnTime` supplies, finishes the new log. -/
theorem onTime_of_rel_names {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ es))
    (hnames : names (toHostLog (l ++ es)) = names (toHostLog l))
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ es) (tcpCookieTags cookieKey))
    (pathOk : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ es) (tcpCookieTags cookieKey)) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t := by
  intro hrec
  obtain ⟨hack_l, hfin_l, _⟩ := ackDeadlines_and_live_of_rel_recoverable hClk hR hRows ht hrec
  have ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
    fun e he ta hta => Nat.le_trans (hClk.host_time_le e he ta hta) ht
  have hack_all : ∀ nm ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs nm,
      AckDeadlinesOkCalls (l ++ es) nm c.agreed c.proto := by
    intro nm hnm c hc
    rw [hnames] at hnm
    exact ackDeadlinesOkCalls_append_right (hack_l nm hnm c hc)
  have hfin_closed : ∀ nm ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs nm,
      ¬ ActiveRowOwns deviceMtu mem laws s' (l ++ es) nm c →
      FinishedAckOkCalls (l ++ es) nm c.agreed c.proto := by
    intro nm hnm c hc hna'
    have hend_c : ended c.proto = true := (hRows'.closed_inc_ended nm hnm c hc hna').1
    have hna : ¬ ActiveRowOwns deviceMtu mem laws s l nm c := by
      rintro ⟨_, _, _, _, _, hm⟩
      rw [hm.not_ended] at hend_c; cases hend_c
    rw [hnames] at hnm
    exact finishedAckOkCalls_append_right (hfin_l nm hnm c hc hna)
  have hno_missed : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs (l ++ es) i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) (slotRecordId i row) r := by
    intro i row inc hact idx r hi hna
    have hnm_l : slotRecordId i row ∈ names (toHostLog l) := by
      rw [← hnames]; exact hact.2.2.2.in_names
    have h0 := Uniq.unacked_needsAck_deadline_of_recoverable hR ht_h hrec hnm_l
      (hRows.reopen_no_syn_data _ hnm_l) (hRows.listen_start_clean _ hnm_l)
      hact.2.2.1 hact.2.2.2.not_ended
      (hRows.all_syns_ws _ hnm_l inc (List.mem_of_getLast? hact.2.2.1))
      idx r hi hna
    rcases h0 with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
    · exact Or.inl ⟨k, tx, hik, hk, htime.imp id ackDeferredBelow_append_right, hacks⟩
    · exact Or.inr (Or.inl hlt)
    · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  exact recoverable_of_rel_at hClk' hQ' hR' hRows' ht' hack_all hfin_closed hno_missed icmp
    pathOk

#print axioms closed_inc_timed_of_old
#print axioms onTime_of_rel_names

end TcpLayerTopHandshakeRecovery
