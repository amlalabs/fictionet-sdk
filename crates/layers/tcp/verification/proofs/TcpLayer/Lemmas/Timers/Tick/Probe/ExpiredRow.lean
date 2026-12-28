import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Output.Probing
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Row.Recovery.ProbeTimer
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredKept
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # The row's match across a timeout of the probes' timer

`rowMatchesInc_probeEntries`: a row that probes the peer's closed window counts the timeout
(`TcpEffect.timedOut`) and owes a probe (`TcpEffect.probeOwed`), while its record's log gains `rowProbeEntries`. The
probe's timer, the delayed ACK's timer and the count of the timeout are all it changes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpEffect (timedOut)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickProbe

section
variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- The row a probe timeout at `now` leaves, its wake settled to `wake`. -/
abbrev probedRow (row : conn.Conn Bf Rn) (now wake : U64) : conn.Conn Bf Rn :=
  { TcpEffect.probeOwed (timedOut row) now with
    incarnation.timers.wake := wake }

/-- The parts of the row a probe timeout changes. -/
def probeChanged : List Part := [.retransState, .probes, .ackOwed, .timersAck]

theorem probe_parts_same (row : conn.Conn Bf Rn) (now wake : U64) :
    ∀ p, p ∉ probeChanged → p.Same row (probedRow row now wake) := by
  intro p kept
  cases p <;>
    first
    | exact absurd (by decide) kept
    | rfl
    | exact Nat.le_refl _
    | ((repeat' apply And.intro) <;> rfl)

theorem rowMatchesInc_probeEntries {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now wake : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (notTw : row.state ≠ .TimeWait)
    (bounds : RowBounds row)
    (next : row.incarnation.send.una.val ≤ row.incarnation.send.next.val ∧
      row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (probing : TcpEffect.probing row = true)
    (noFin : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at') (timer : ProbeTimer row inc.agreed (entries inc.log))
    (obligations :
      let after := Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)
      NoPendingEndpointObligations tcpEndpointConfig after.agreed (entries after.log)
        after.start.isReopened (after.own.any Ev.isRebuilt)) :
    RowMatchesInc deviceMtu lwB lwE (l ++ (rowProbeEntries row now).map (closeEv nm inc.pair)) nm
      (probedRow row now wake)
      (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)) := by
  have waits := TcpLayerTopTimersTickRow.windowWaits_true_of_probing matched four notTw next
    probing noFin
  have fields := TcpEffect.probing_iff.mp probing
  have quiet : row.send.max = row.send.una := fields.2.1
  have hasSent : row.send.iss.val < row.send.max.val := by rw [quiet]; exact fields.2.2.1
  have started : phase inc.agreed inc.proto ≠ .start := by
    rw [matched.phase_eq]
    cases state : row.state <;> simp [rowPhase, state, hasSent, HasFourTuple] at four ⊢
  have reports := TcpLayerTopRowRecovery.reportsOn_of_row matched
  have entry : ∀ e ∈ rowProbeEntries row now, ProbeEntry e := fun e => probeEntry_of_mem
  have some_ : (rowProbeEntries row now : List (Entry Msg)) ≠ [] := by simp [rowProbeEntries, expiryEntries]
  have log : entries (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).log =
      entries inc.log ++ rowProbeEntries row now := by
    rw [appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have proto : (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).proto = inc.proto := by
    show proj (entries (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).log) = _
    rw [log]
    exact proj_append_timerOnly _ _ fun e member => timerOnly_of_mem member
  have ackOwed : (probedRow row now wake).ack_owed = true →
      row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR := by
    intro owed
    change (row.timers.ack != seq.FAR || row.ack_owed) = true at owed
    rw [Bool.or_eq_true, bne_iff_ne] at owed
    exact owed.symm
  have ackKept : row.ack_owed = true → (probedRow row now wake).ack_owed = true := by
    intro owed
    change (row.timers.ack != seq.FAR || row.ack_owed) = true
    rw [owed, Bool.or_true]
  refine rowMatchesInc_frame matched (fun _ => bounds) probeChanged (probe_parts_same row now wake)
    probeKept (fun o member =>
      probeEntries_kept nm inc.pair _ l inc entry started o member some_) ?_
  frame_rest
  case listen_sync =>
    intro listens
    exact absurd (show row.state = .Listen from listens) (fun h => by rw [h] at four; exact four)
  case no_pending_obl =>
    exact obligations
  case owed_sync =>
    intro _ r member
    change r ∈ owedReplies inc.agreed (Inc.appendOwn inc _).proto at member
    rw [proto] at member
    rcases matched.owed_sync four r member with ⟨n, same, owed, rest⟩ | ⟨same, owed, rest⟩ | rest
    · exact Or.inl ⟨n, same, ackKept owed, rest⟩
    · exact Or.inr (Or.inl ⟨same, ackKept owed, rest⟩)
    · exact Or.inr (Or.inr rest)
  case ack_allowance_sync =>
    intro _ notSyn
    obtain ⟨count, none_, owed⟩ := matched.ack_allowance_sync four notSyn
    change row.recv.unacknowledged.val ≤ (ackAllowance inc.agreed (Inc.appendOwn inc _).proto).1 ∧ _
    rw [show (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).proto = inc.proto from proto]
    refine ⟨count, ?_⟩
    simp only [appendOwn_agreed]
    refine ⟨none_, fun now_ => ?_⟩
    rcases ackOwed now_ with before | running
    · exact owed before
    · exact Or.inl (Nat.lt_of_lt_of_le (matched.ack_timer_unacked four notSyn running) count)
  case ack_owed_read =>
    intro _ notSyn now_ none_ noAck
    simp only [appendOwn_agreed, proto] at none_ noAck
    rw [log]
    refine readSinceAck_append (fun e member => ?_) ?_
    · obtain ⟨t, rfl | rfl | rfl⟩ := entry e member <;> simp [AckSend]
    rcases ackOwed now_ with before | running
    · exact matched.ack_owed_read four notSyn before none_ noAck
    · have count := (matched.ack_allowance_sync four notSyn).1
      have unread := matched.ack_timer_unacked four notSyn running
      omega
  case ack_timer_unacked =>
    intro _ _ running
    exact absurd rfl running
  case retrans_sync =>
    intro _ out
    change row.send.una.val < row.send.max.val at out
    rw [quiet] at out
    exact absurd out (Nat.lt_irrefl _)
  case window_probe_sync =>
    change WindowProbeSync _ inc.agreed
      (entries (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).log)
    rw [log]
    simp only [windowWaits, Bool.and_eq_true] at waits
    exact matched.window_probe_sync.timed_out probing ⟨four, notTw⟩ waits.1 timer reports rfl
      (TcpEffect.probing_frame rfl rfl)

end

end TcpLayerTopTimersTickProbe
