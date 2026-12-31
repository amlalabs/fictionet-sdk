import RfcFormTcpCalls.LastRules
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffRows
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Array U8 32#usize} {host final : Tcp M B E R O}
  {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}

theorem handoff_at {donor listener : Nat} {pair : Lookup.Pair AddressesRoutes.Address}
    {rx : Rx} {more : RecvMore} (when : Nat) (atTime : rx.t = when) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At when (handoffEvents donor listener pair rx more) := by
  intro event member observed time
  rw [TcpLayerTopCloseLog.form_time, handoffEvents_time member] at time
  exact (Option.some.inj time).symm.trans atTime

/-- Only the listener receive represents an input datagram. The donor's
wire close and queued report are internal events. -/
theorem handoff_kept (before : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (donor listener : Nat) (pair : Lookup.Pair AddressesRoutes.Address)
    (rx : Rx) (more : RecvMore) (input : Bl)
    (below : tcpReading.below (downs h) (.record input) =
      .host (.segment pair.remoteSocket.address pair.localSocket.address (rx.input more)))
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ handoffEvents donor listener pair rx more)) cs (tcpCookieTags cookieKey))
    (timers : TimerRunsWhileKept cs (l ++ handoffEvents donor listener pair rx more))
    (clock : ClockInv mem laws config key cookieKey deviceMtu final (l ++ handoffEvents donor listener pair rx more)) :
    Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ handoffEvents donor listener pair rx more) (h ++ [.below input]) := by
  obtain ⟨_, owed, ⟨reports, pending⟩, _, unmatched, _, pathOk⟩ := before.allowed
  refine TcpLayerTopDataKept.kept_step before
    ⟨⟨cs, reads, timers⟩, ?_, ⟨reports ++ [(donor, .closedNormally)],
      handoffEvents_reports donor listener pair rx more pending⟩, clock.non_decreasing,
      unmatchedIcmpOk_append unmatched (by simp [handoffEvents]),
      hostChallengeThrottleOk_without_host_limit rfl,
      lastRulesOk_append pathOk (by simp [handoffEvents, CallsEv.sizeQuiet])
        (by simp [handoffEvents, closeTag, closeEv, CallsEv.callQuiet])⟩ ?_ ?_ ?_ ?_
  · rw [handoffEvents_owed]
    exact owed
  · change [CallsBelow.host (.segment pair.remoteSocket.address pair.localSocket.address (rx.input more))] =
      [tcpReading.below (downs h) (.record input)]
    rw [below]
  · rfl
  · exact List.Forall₂.nil
  · exact List.Forall₂.nil

/-- The final relation uses the closed donor's report and the receiver's
actual row and history, all at the same call suffix. -/
theorem tcpTopRel_after_handoff (before : TcpTopRel mem laws config key cookieKey deviceMtu host l h)
    (donor listener : Nat) (pair : Lookup.Pair AddressesRoutes.Address)
    (rx : Rx) (more : RecvMore) (input : Bl)
    (below : tcpReading.below (downs h) (.record input) =
      .host (.segment pair.remoteSocket.address pair.localSocket.address (rx.input more)))
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ handoffEvents donor listener pair rx more)) cs (tcpCookieTags cookieKey))
    (clock : ClockInv mem laws config key cookieKey deviceMtu final (l ++ handoffEvents donor listener pair rx more))
    (queue : HostQueueInv mem laws final (l ++ handoffEvents donor listener pair rx more))
    (rows : RowsInv mem laws config key cookieKey deviceMtu final cs (l ++ handoffEvents donor listener pair rx more))
    (notBefore : NotBeforeInv deviceMtu mem laws final cs (l ++ handoffEvents donor listener pair rx more))
    (due : DueInv deviceMtu mem laws final cs (l ++ handoffEvents donor listener pair rx more))
    (processed : rx.d.action = .process) :
    TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ handoffEvents donor listener pair rx more)
      (h ++ [.below input]) := by
  refine
    { kept := handoff_kept before.kept donor listener pair rx more input below reads rows.timers_kept clock
      clock_inv := clock
      host_queue := queue
      witness := ⟨cs, reads, rows, notBefore, due⟩
      only_logged := before.only_logged.appendCalls ?_
      opened := before.opened.appendCalls ⟨?_, rfl⟩ }
  · intro n tag entry present shape
    simp only [handoffEvents_log, List.mem_cons, List.not_mem_nil, or_false, HostEv.conn.injEq] at present
    rcases present with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases shape
    · rfl
    · exact neverLogged_received (by simp [processed])
    · rfl
  · intro n tag t localAddress group route opens present opening opened
    simp only [handoffEvents_log, List.mem_cons, List.not_mem_nil, or_false, HostEv.conn.injEq] at present
    rcases present with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases opened

end TcpLayerTopCloseArriveHandoff
