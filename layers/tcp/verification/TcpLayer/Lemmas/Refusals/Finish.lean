import RfcFormTcpCalls.RefusalsDue
import TcpLayer.Lemmas.Handshake.Host.OwnTimes
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Refusals.OwedRow

/-! # A log can be finished with every segment PAWS refused answered

It can at `t` when it can be finished at `t` at all, and those answers are due at `t`: the finishing
events come at `t` and end every connection (`finished_of_rel_at`). -/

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

private theorem cleanStarts_of_finishes {log log' : List (CallsEv Msg)} {cs cs' : Nat → List (Inc Msg)}
    (clean : CleanStarts log cs)
    (finishes : ∀ nm ∈ names (toHostLog log'), nm ∈ names (toHostLog log) ∧
      ∀ c' ∈ cs' nm, ∃ c ∈ cs nm, Finishes c c') : CleanStarts log' cs' := by
  intro nm named
  obtain ⟨old, same⟩ := finishes nm named
  refine ⟨fun c' member y m starts => ?_, fun c' member listens => ?_⟩
  · obtain ⟨c, before, -, rfl | ⟨start, carried, -⟩⟩ := same c' member
    · exact (clean nm old).1 _ before y m starts
    · exact (clean nm old).1 c before y m (by rw [← start, ← carried]; exact starts)
  · obtain ⟨c, before, -, rfl | ⟨-, -, other⟩⟩ := same c' member
    · exact (clean nm old).2 _ before listens
    · exact absurd listens other

/-- Finished at `t` by events that also answer, in time, every segment PAWS refused. -/
theorem recoverable_answered (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (later : s.clock.val ≤ t)
    (recoverable : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t)
    (due : RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) t) :
    ∃ ext, (∀ e ∈ ext, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).From t ext ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ ext) ∧
      RefusalsAnswered (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ ext)
        (tcpCookieTags cookieKey) := by
  obtain ⟨cs, reads, rows, -, -⟩ := rel.witness
  obtain ⟨deadlines, closed, live⟩ :=
    ackDeadlines_and_live_of_rel_recoverable rel.clock_inv reads rows later recoverable
  obtain ⟨ext, cs', own, reads', finished, finishes⟩ :=
    finished_of_rel_at rel.clock_inv rel.host_queue reads rows later deadlines closed live
      (unmatchedIcmpOk_of_recoverable recoverable) (pathAndReceiveOk_of_recoverable recoverable)
  have at_ : ∀ g ∈ toHostLog ext, ∀ ta, g.time = some ta → ta = t := fun g inside ta time => by
    obtain ⟨e, listed, same⟩ := TcpLayerTopHandshakeHostSpecs.mem_toHostLog_of_own_time
      (fun e listed => (own e listed).1) inside time
    exact Option.some.inj (same.symm.trans (own e listed).2)
  have from_ : ∀ e ∈ ext, ∀ ta, e.time = some ta → t ≤ ta := fun e inside ta time =>
    Nat.le_of_eq (Option.some.inj ((own e inside).2.symm.trans time))
  refine ⟨ext, fun e inside => (own e inside).1, from_, finished, ?_⟩
  have clean := cleanStarts rows
  refine refusalsAnswered_of_ended (T := t) reads' (cleanStarts_of_finishes clean finishes)
    (due.append reads clean (.of_dated (.of_below fun e inside => (own e inside).1.1) from_)) ?_
    fun nm named c' member => ?_
  · intro e inside ta time
    rw [toHostLog_append] at inside
    rcases List.mem_append.mp inside with old | new
    · exact Nat.le_trans (rel.clock_inv.host_time_le e old ta time) later
    · exact Nat.le_of_eq (at_ e new ta time)
  · obtain ⟨_, _, over, _⟩ := (finishes nm named).2 c' member
    exact over

end TcpLayerTopRefusals
