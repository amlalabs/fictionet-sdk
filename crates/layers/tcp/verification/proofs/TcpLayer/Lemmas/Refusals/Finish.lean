import RfcFormTcpCalls.HostSackedSkip
import RfcFormTcpCalls.RefusalsDue
import TcpLayer.Lemmas.Handshake.Host.OwnTimes
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Refusals.OwedRow

/-! # A log can be finished without sending reported text again, and with every segment PAWS refused answered

It can at `t` when it can be finished at `t` at all, the log so far did not, and those answers are due at `t`: the
finishing events come at `t`, send no text and end every connection (`finished_of_rel_at`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable

set_option autoImplicit false

namespace TcpLayerTopRefusals

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
  {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}

theorem cleanStarts_of_finishes {log log' : List (CallsEv Msg)} {cs cs' : Nat → List (Inc Msg)}
    (clean : CleanStarts log cs)
    (finishes : ∀ nm ∈ names (toHostLog log'), nm ∈ names (toHostLog log) ∧
      ∀ c' ∈ cs' nm, ∃ c ∈ cs nm, Finishes c c') : CleanStarts log' cs' := by
  intro nm named
  obtain ⟨old, same⟩ := finishes nm named
  refine ⟨fun c' member y m starts => ?_, fun c' member listens => ?_⟩
  · obtain ⟨c, before, -, ⟨_, rfl, -⟩, -⟩ := same c' member
    exact (clean nm old).1 c before y m starts
  · obtain ⟨c, before, -, -, rfl | other⟩ := same c' member
    · exact (clean nm old).2 _ before listens
    · exact absurd listens other

private theorem latest_le {r : Rfc (CallsEv Msg) (CallsBelow Msg) Up Above Down} {time : Nat}
    (past : ∀ e ∈ l, ∀ u, r.time e = some u → u ≤ time) : r.latest l ≤ time := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    refine Nat.max_le.mpr ⟨?_, ih fun e member => past e (List.mem_cons_of_mem _ member)⟩
    cases timed : r.time e with
    | none => exact Nat.zero_le _
    | some u => exact past e List.mem_cons_self u timed

/-- What can be finished from `t` on can be finished from the last time of the log on. -/
private theorem recoverable_after_latest :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    r.Recoverable l t → r.Recoverable l (max (r.latest l) t) := by
  rintro r ⟨ext, own, from_, finished⟩
  refine ⟨ext, own, fun e member time timed => Nat.max_le.mpr ⟨?_, from_ e member time timed⟩, finished⟩
  exact latest_le fun old before u stamped =>
    (List.pairwise_append.mp finished.2.2.2.1).2.2 old before e member u time stamped timed

/-- Finished from `t` on by events that send no reported text again and also answer, in time, every segment PAWS
refused, if those answers are due at `t`. -/
theorem recoverable_answered (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {sackRuns : Nat → Nat}
    (skips : HostSackedSkipOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig sackRuns l
      (tcpCookieTags cookieKey))
    (recoverable : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t) :
    ∃ ext, (∀ e ∈ ext, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).From t ext ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ ext) ∧
      HostSackedSkipOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig sackRuns (l ++ ext)
        (tcpCookieTags cookieKey) ∧
      (s.clock.val ≤ t → RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
          (tcpCookieTags cookieKey) t →
        RefusalsAnswered (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ ext)
          (tcpCookieTags cookieKey)) := by
  obtain ⟨cs, reads, rows, -, -⟩ := rel.witness
  have after := recoverable_after_latest recoverable
  rw [← rel.clock_inv.clock_eq] at after
  have later := Nat.le_max_left s.clock.val t
  obtain ⟨deadlines, closed, live⟩ :=
    ackDeadlines_and_live_of_rel_recoverable rel.clock_inv reads rows later after
  obtain ⟨ext, cs', own, reads', finished, finishes⟩ :=
    finished_of_rel_at rel.clock_inv rel.host_queue reads rows later deadlines closed live
      (unmatchedIcmpOk_of_recoverable after) (pathAndReceiveOk_of_recoverable after)
  have from_ : ∀ e ∈ ext, ∀ ta, e.time = some ta → t ≤ ta := fun e inside ta time =>
    Option.some.inj ((own e inside).2.symm.trans time) ▸ Nat.le_max_right _ _
  have clean := cleanStarts rows
  have clean' := cleanStarts_of_finishes clean finishes
  refine ⟨ext, fun e inside => (own e inside).1, from_, finished, ?_, fun already due => ?_⟩
  · have grown := hostSackedSkipOk_of_reading (es := []) (sackRuns := sackRuns) reads' clean' fun nm named c' member => by
      obtain ⟨old, same⟩ := finishes nm named
      obtain ⟨c, before, -, ⟨added, rfl, quiet⟩, -⟩ := same c' member
      rw [Conn.log, ← List.append_assoc, entries_append]
      exact (skips cs reads nm old c before).append_quiet quiet
    rwa [List.append_nil] at grown
  · rw [Nat.max_eq_right already] at own
    refine refusalsAnswered_of_ended (T := t) reads' clean'
      (due.append reads clean (.of_dated (fun _ _ _ _ _ _ _ inside => nomatch (own _ inside).1.1) from_)) ?_
      fun nm named c' member => ?_
    · intro e inside ta time
      rw [toHostLog_append] at inside
      rcases List.mem_append.mp inside with old | new
      · exact Nat.le_trans (rel.clock_inv.host_time_le e old ta time) already
      · obtain ⟨e, listed, same⟩ := TcpLayerTopHandshakeHostSpecs.mem_toHostLog_of_own_time
          (fun e listed => (own e listed).1) new time
        exact Nat.le_of_eq (Option.some.inj (same.symm.trans (own e listed).2))
    · obtain ⟨_, _, over, _⟩ := (finishes nm named).2 c' member
      exact over

end TcpLayerTopRefusals
