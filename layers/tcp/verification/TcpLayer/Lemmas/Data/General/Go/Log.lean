import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Frame.ButKarn

/-! # The log-only clauses of a processed row (`TcpLayerTopDataGeneralGoLog`)

A `.process` arrival adds to the record's last log `inc` the entries of its
burst: the `.received` entry, then at most an RTT sample, an urgent report,
a congestion step, a `cwndReduced` and a loss detection (`BurstEntry`). None
is a user call, so every setting the log carries (`lastCall`), and whether
CLOSE, ABORT or OPEN was called, is the same after the burst.

`procInc inc es`: `inc` with the entries `es` appended to its own events.

`go_log`: the clauses of `RowMatchesInc` that read only those settings and
calls (`settings_sync`, `no_abort_call`, `fin_called_iff`, `receive_mss_ok`)
and the ones that are vacuous on a synchronized row
(`listen_sync`, `syn_sent_syns`, `syn_recv_*`) hold for the processed row
`row'` and `procInc inc es`, given the row fields they read are kept.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoLog

/-- An entry a `.process` arrival's burst may add. -/
def BurstEntry (e : Entry Msg) : Prop :=
  (∃ x m, e = .received x m) ∨ (∃ t r, e = .rtt t r) ∨ (∃ t n, e = .report t (.urgent n)) ∨
  (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t)) ∨
  (∃ t y, e = .lossDetected t y)

/-- `inc` with the entries `es` appended to its own events. -/
def procInc (inc : Inc Msg) (es : List (Entry Msg)) : Inc Msg :=
  { inc with own := inc.own ++ es.map .entry }

theorem entries_map_entry (es : List (Entry Msg)) : entries (es.map Ev.entry) = es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [entries, ih]

theorem procInc_entries (inc : Inc Msg) (es : List (Entry Msg)) :
    entries (procInc inc es).log = entries inc.log ++ es := by
  show entries (inc.carried ++ (inc.own ++ es.map Ev.entry)) = entries (inc.carried ++ inc.own) ++ es
  rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append, entries_map_entry]

theorem lastCall_append_burst {α : Type} (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, BurstEntry e)
    (f : UserCall → Option α) : lastCall (tr ++ es) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.filterMap_eq_nil_iff.mpr ?_, List.nil_append]
  intro e he
  rcases hes e (List.mem_reverse.mp he) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem any_call_append_burst (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, BurstEntry e) :
    (tr ++ es).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ es).any Entry.abortCall = tr.any Entry.abortCall ∧
    (tr ++ es).any Entry.openCall = tr.any Entry.openCall := by
  have h : ∀ e ∈ es, e.closeCall = false ∧ e.abortCall = false ∧ e.openCall = false := by
    intro e he
    rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have hc : es.any Entry.closeCall = false := List.any_eq_false.mpr fun e he => by simp [(h e he).1]
  have ha : es.any Entry.abortCall = false := List.any_eq_false.mpr fun e he => by simp [(h e he).2.1]
  have ho : es.any Entry.openCall = false := List.any_eq_false.mpr fun e he => by simp [(h e he).2.2]
  simp only [List.any_append, hc, ha, ho, Bool.or_false, and_self]

/-- The clauses of `RowMatchesInc` that read only the settings and calls of
the log, or are vacuous on a synchronized row, hold after the burst. -/
theorem go_log {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {es : List (Entry Msg)}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc)
    (hes : ∀ e ∈ es, BurstEntry e)
    (hft : HasFourTuple row.state) (hft' : HasFourTuple row'.state)
    (hss' : row'.state ≠ .SynSent) (hsr' : row'.state ≠ .SynReceived)
    (hnagle : row'.nagle = row.nagle) (halg : row'.settings.algorithm = row.settings.algorithm)
    (hr2 : row'.settings.r2_ms = row.settings.r2_ms)
    (hut : row'.user_timeout_ms = row.user_timeout_ms)
    (hka : row'.keep_alive_ms = row.keep_alive_ms)
    (hrep : row'.settings.reports = row.settings.reports)
    (htos : row'.tos = row.tos) (hhop : row'.hop_limit = row.hop_limit)
    (hopened : row'.opened = row.opened)
    (hrmss : row'.agreed.receive_mss = row.agreed.receive_mss)
    (hfin : row'.send.fin = row.send.fin) :
    let inc' := procInc inc es
    (nagleOn tcpEndpointConfig (entries inc'.log) =
        (match row'.nagle with | .On => true | .Off => false) ∧
      cubicOn (entries inc'.log) =
        (match row'.settings.algorithm with | .Cubic => true | .Reno => false) ∧
      r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (entries inc'.log)) =
        (if row'.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row'.settings.r2_ms.val)) ∧
      userTimeoutNow (entries inc'.log) =
        (if row'.user_timeout_ms = seq.FAR then none else some row'.user_timeout_ms.val) ∧
      (keepAliveNow tcpEndpointConfig (entries inc'.log)).1 = (row'.keep_alive_ms != seq.FAR) ∧
      (row'.keep_alive_ms ≠ seq.FAR →
        (keepAliveNow tcpEndpointConfig (entries inc'.log)).2 = row'.keep_alive_ms.val) ∧
      reportsOn tcpEndpointConfig (entries inc'.log) =
        (match row'.settings.reports with | .On => true | .Off => false) ∧
      diffservNow tcpEndpointConfig (entries inc'.log) = row'.tos.val / 4 ∧
      ttlNow tcpEndpointConfig (entries inc'.log) =
        (match row'.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
      openedPassively (entries inc'.log) =
        (match row'.opened with | .Passive => true | .Active => false)) ∧
    (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false ∧
    (row'.send.fin ≠ conn.Fin.None ↔ List.any (entries inc'.log) TcpProtoSpec.Entry.closeCall = true) ∧
    row'.agreed.receive_mss.val + 20 ≤ 1480 ∧
    (row'.state = .Listen → False) ∧
    (row'.state = .SynSent → False) ∧
    (row'.state = .SynReceived → False) := by
  intro inc'
  have hent : entries inc'.log = entries inc.log ++ es := procInc_entries inc es
  have hlc : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc'.log) f = lastCall (entries inc.log) f := by
    intro α f; rw [hent]; exact lastCall_append_burst _ es hes f
  have hsettings (defaults : Settings) :
      defaults.read (entries inc'.log) = defaults.read (entries inc.log) := by
    rw [hent, Settings.read_append]
    apply Settings.read_of_noSettings
    intro e he
    rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hconfig : settingsNow tcpEndpointConfig (entries inc'.log) =
      settingsNow tcpEndpointConfig (entries inc.log) := hsettings _
  obtain ⟨hcl, hab, -⟩ := any_call_append_burst (entries inc.log) es hes
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn; rw [hconfig, hnagle]; exact s1
  · unfold cubicOn; rw [hsettings, halg]; exact s2
  · unfold r2Now; rw [hconfig, hr2]; exact s3
  · unfold userTimeoutNow; rw [hsettings, hut]; exact s4
  · unfold keepAliveNow; rw [hconfig, hka]; exact s5
  · unfold keepAliveNow; rw [hconfig, hka]; exact s6
  · unfold reportsOn; rw [hconfig, hrep]; exact s7
  · unfold diffservNow; rw [hconfig, htos]; exact s8
  · unfold ttlNow; rw [hconfig, hhop]; exact s9
  · unfold openedPassively; rw [hlc, hopened]; exact s10
  · rw [hent, hab]; exact hm.no_abort_call
  · rw [hent, hcl, hfin]; exact hm.fin_called_iff hft
  · rw [hrmss, hm.receive_mss_ok hft]; exact TcpEffect.deviceMss_zero_le_1460 _
  · intro h; rw [h] at hft'; exact hft'
  · exact fun h => hss' h
  · exact fun h => hsr' h

#print axioms go_log

end TcpLayerTopDataGeneralGoLog
