import TcpLayer.Lemmas.Late.SynElapsed
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.SynTimer

/-! # The wake of an outstanding SYN, in terms of its record

Before the public wake, the SYN's timer is still running, the log has a lower deferral,
or R2 has stopped its retransmission. The timer bound counts backoffs in the record.
The elapsed-time bound also asks that the record dates its timer starts and expiries. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {w : U64} {t : Nat}

/-- The record bounds the RTO of an outstanding SYN by the number of backoffs, or gives a reason it waits. -/
theorem syn_retry_before_wake (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w)
    (time : (tcpForm config key cookieKey deviceMtu).latest l ≤ t) (beforeWake : t < w.val)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (young : (sndState c.agreed (proj (entries log))).synAcked = false)
    (sent : ourSyns (proj (entries log)) ≠ []) {option : List Nat → Nat}
    (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true)) :
    (∃ before x more after, entries log = before ++ .sent x more :: after ∧ x.seg.isSyn = true ∧
        (∀ at_, .timerExpired at_ ∉ after) ∧
        (t : Rat) < x.t + wholeRto tcpEndpointConfig.rto c.agreed (entries log) ∧
        ((rtoAfter tcpEndpointConfig.rto c.agreed (entries log)).backoffs ≤ (ourSyns (proj (entries log))).length - 1 →
          (t : Rat) < x.t + 1000 * 2 ^ ((ourSyns (proj (entries log))).length - 1)) ∧
        (∀ dial : Nat, (∀ e ∈ entries log, dial ≤ e.time) →
          (∀ x m, .received x m ∉ entries log) →
          TimerManagedOk tcpEndpointConfig.rto c.agreed (entries log) →
          (t : Rat) < x.t + (x.t + 1000 - dial))) ∨
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).latest l) nm ∈ project l ∨
      ∃ y, (sndState c.agreed (proj (entries log))).iss = some y ∧
        earliestRtoPosition c.agreed (entries log) = some y ∧ StoppedByR2 c.agreed (entries log) y t := by
  rw [latest_eq_host_clock rel] at time ⊢
  rcases wake_by_syn rel run reads named now_ live young sent first took time with
    ⟨before, x, more, after, split, syn, quiet, bound⟩ | zero | put | stopped
  · obtain ⟨member, same⟩ := open_now reads named now_
    obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
    rw [← same] at trace
    have samples : ∀ e ∈ entries log, e.isRtt = false :=
      fun _ => TcpLayerLate.no_rtt_before_syn_ack trace.2.2.2.2.2.2.2.2.1 young
    have past : (t : Rat) < w.val := by exact_mod_cast beforeWake
    have early := past.trans_le bound
    refine .inl ⟨before, x, more, after, split, syn, quiet, early, ?_, ?_⟩
    · intro counted
      exact TcpLayerLate.syn_retry_count_bound samples young early counted
    · intro dial begun silent timed
      have samples := trace.2.2.2.2.2.2.2.2.1
      have bounds := TcpLayerLate.SynExpiryBound.of_managed (cap := 60000) rfl (by decide) (by decide)
        (by decide) samples young timed silent
      exact TcpLayerLate.syn_retry_elapsed_bound samples young trace.2.1 split quiet early begun bounds
  · omega
  · obtain ⟨clock, i, row, slot, matchesName, openRow, deferred⟩ := put
    obtain ⟨-, _, inv, -⟩ := rel
    have logged := inv.toRel.host_queue.deferred_row_logged i row slot openRow deferred
    rw [← clock, matchesName] at logged
    exact .inr (.inl logged)
  · exact .inr (.inr stopped)

end TcpTop
