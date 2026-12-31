import RfcFormTcpCalls.LastRules
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Recoverable.ClosedAck
import RfcFormTcpCalls.Sizes

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Message : Type}

section OnTimeHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

/-! # TcpLayerTopRecoverable: OnTime and Recoverable step lemmas for phases 1 to 4 -/

variable {settled : Nat → Nat → Prop}

/-- Monotonicity of `Recoverable` in the lower time bound: `t₁ ≤ t₂ → Recoverable l t₂ → Recoverable l t₁`. -/
theorem recoverable_mono_le {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {t₁ t₂ : Nat} {cookies : Option Cookie.Tag} (hle : t₁ ≤ t₂)
    (hrec : (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).Recoverable l t₂) :
    (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).Recoverable l t₁ := by
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  exact ⟨ext, hown, fun e he ta hta => Nat.le_trans hle (hfrom e he ta hta), hfin⟩

variable {M Bf Rn Rw Ow : Type}

/-- Extract `AckDeadlinesOkCalls`, closed `FinishedAckOkCalls`, and live `needsAck` deadlines
directly from `TcpTopRel` + `Recoverable l t` via `RfcFormTcpUniq`! -/
theorem ackDeadlines_and_live_of_rel_recoverable {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (ht : s.clock.val ≤ t)
    (hrec : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t) :
    (∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm, AckDeadlinesOkCalls l nm c.agreed c.proto) ∧
    (∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm, ¬ ActiveRowOwns deviceMtu mem laws s l nm c →
      FinishedAckOkCalls l nm c.agreed c.proto) ∧
    (∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) := by
  have ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
    fun e he ta hta => Nat.le_trans (hClk.host_time_le e he ta hta) ht
  have hrec_lat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) :=
    recoverable_mono_le (by rw [← hClk.clock_eq]; exact ht) hrec
  refine ⟨?_, ?_, ?_⟩
  · intro nm hnm c hc
    exact Uniq.ackDeadlinesOkCalls_of_recoverable hR ht_h hrec hnm
      (hRows.reopen_no_syn_data nm hnm) (hRows.listen_start_clean nm hnm) hc (hRows.all_syns_ws nm hnm c hc)
  · intro nm hnm c hc hna
    exact ((hRows.closed_inc_ended nm hnm c hc hna).2.2 hrec_lat).2
  · intro i row inc hact
    exact Uniq.unacked_needsAck_deadline_of_recoverable hR ht_h hrec hact.2.2.2.in_names
      (hRows.reopen_no_syn_data _ hact.2.2.2.in_names) (hRows.listen_start_clean _ hact.2.2.2.in_names)
      hact.2.2.1 hact.2.2.2.not_ended
      (hRows.all_syns_ws _ hact.2.2.2.in_names inc (List.mem_of_getLast? hact.2.2.1))

/-- The host log and its reading stay, the connections of the log keep their memory, and the last three rules are kept
(`pathOk`): what could be finished before the step can be finished after it. -/
theorem recoverable_of_rel_same_host {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config config' : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hClk' : ClockInv mem laws config' key cookieKey deviceMtu s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows' : RowsInv mem laws config' key cookieKey deviceMtu s' cs (l ++ es))
    (hsame_host : toHostLog (l ++ es) = toHostLog l)
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (icmp : UnmatchedIcmpOk (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ es) (tcpCookieTags cookieKey))
    (pathOk : LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
        (tcpCookieTags cookieKey) →
      LastRulesOk (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es)
        (tcpCookieTags cookieKey))
    (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu) := by exact .refl) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t →
      (tcpHostForm config'.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es) t := by
  intro hrec
  have times : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
    fun e he ta hta => Nat.le_trans (hClk.host_time_le e he ta hta) ht
  have acks {nm} (named : nm ∈ names (toHostLog (l ++ es))) {c} (member : c ∈ cs nm) :
      AckDeadlinesOkCalls l nm c.agreed c.proto :=
    Uniq.ackDeadlinesOkCalls_of_recoverable hR times hrec (hsame_host ▸ named) (hRows'.reopen_no_syn_data nm named)
      (hRows'.listen_start_clean nm named) member (hRows'.all_syns_ws nm named c member)
  refine recoverable_of_rel_at hClk' hQ' (hsame_host.symm ▸ sizes.reads hR) hRows' ht'
    (fun nm named c member => ackDeadlinesOkCalls_append_right (acks named member))
    (fun nm named c member unowned => finishedAckOkCalls_append_right (closed_ack_of_recoverable hR
      (hRows'.reopen_no_syn_data nm named) (hRows'.listen_start_clean nm named) (hRows'.all_syns_ws nm named c member)
      times hrec (hsame_host ▸ named) member (hRows'.closed_inc_ended nm named c member unowned).1).2)
    (fun i row inc active idx r found needs => ?_) icmp (pathOk (lastRulesOk_of_recoverable hrec))
  have named := active.2.2.2.in_names
  rcases Uniq.unacked_needsAck_deadline_of_recoverable hR times hrec (hsame_host ▸ named)
      (hRows'.reopen_no_syn_data _ named) (hRows'.listen_start_clean _ named) active.2.2.1 active.2.2.2.not_ended
      (hRows'.all_syns_ws _ named inc (List.mem_of_getLast? active.2.2.1)) idx r found needs with
    ⟨k, tx, later, sent, timed, acked⟩ | early | deferred
  · exact .inl ⟨k, tx, later, sent, timed.imp id ackDeferredBelow_append_right, acked⟩
  · exact .inr (.inl early)
  · exact .inr (.inr (ackDeferredBelow_append_right deferred))

/-- **1-line `OnTime` discharger when `toHostLog (l ++ es) = toHostLog l` with the same `cs`**
(covers `clockTick`, `pullReport`, `sendReply`, `unsentReply`, `deferred`, `localSetting`,
`upperRefusal`, `flushAbort`, and a `hostRefused` of any call but RECEIVE). -/
theorem onTime_of_rel_same_host {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hClk' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ es))
    (hsame_host : toHostLog (l ++ es) = toHostLog l)
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (icmp : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ es) (tcpCookieTags cookieKey))
    (quiet : ∀ x ∈ es, x.callQuiet = true := by call_quiet)
    (sized : ∀ x ∈ es, x.sizeQuiet = true := by size_quiet) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t :=
  recoverable_of_rel_same_host hClk hClk' hQ' hR hRows' hsame_host ht ht' icmp
    fun old => lastRulesOk_append old sized quiet

#print axioms onTime_of_rel_same_host

end OnTimeHelpers
end TcpLayerTopRecoverable
