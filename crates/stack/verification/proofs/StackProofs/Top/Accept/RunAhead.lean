import TcpLayer.Top.Calls.ReceiveAnswers
import TcpLayer.Top.Join.PlacesAfter
import TcpLayer.Top.Runs.RunHolds

/-! # The octets shown of a connection come in one run, or their count is written

`consume` takes octets past the end of the first run that `Tcp::readable` shows only up to the count that `peek_slice`
wrote in the entry. `RunAhead` says that such a count is there when the program needs it: the octets it was shown are no
more than the count, or they lie before the end of the ring, and so in the first run.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopJoin (TcpSettleEv named_append placesAfter_named project)
open TcpProtoSpec.HostCalls (RowPlaces TcpHostConfig tcpNameId toHostLog)
open TcpProtoSpec.HostForm (names)
open TcpTop (RunHolds receivedOn receivedOn_append)

set_option autoImplicit false

namespace StackAccept

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {config : TcpHostConfig} {log log' : List TcpSettleEv}
  {host host' : fictionet_layer_tcp.Tcp TM B G C O} {nm : TcpName} {shown marked marked' taken : Nat}

/-- The size of the memory that the connection `nm` has by the log. -/
abbrev memoryBy (config : TcpHostConfig) (log : List TcpSettleEv) (nm : TcpName) : RowPlaces :=
  (config.after log).places (tcpNameId nm)

/-- `shown` octets of the connection `nm` were shown, and `marked` is the count in its entry. -/
structure RunAhead (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (config : TcpHostConfig)
    (log : List TcpSettleEv) (host : fictionet_layer_tcp.Tcp TM B G C O) (nm : TcpName) (shown marked : Nat) : Prop where
  /-- The connection is on record, so the size of its memory stays. -/
  named : tcpNameId nm ∈ names (toHostLog (project log))
  /-- The ring of a new connection starts at its first octet, and only a RECEIVE moves the start. -/
  fresh : RunHolds mem (memoryBy config log nm) host nm
    ((memoryBy config log nm).receive_bytes.val - (receivedOn log nm).length)
  /-- More octets than the ring holds were shown only of a connection that is over. -/
  shown : shown ≤ (memoryBy config log nm).receive_bytes.val →
    shown ≤ marked ∨ RunHolds mem (memoryBy config log nm) host nm shown

/-- After a step that took `taken` octets of the connection. -/
theorem RunAhead.step (ahead : RunAhead mem config log host nm shown marked) (grown : log <+: log')
    (runs : ∀ k ≤ (memoryBy config log nm).receive_bytes.val, RunHolds mem (memoryBy config log nm) host nm k →
      RunHolds mem (memoryBy config log nm) host' nm (k - taken))
    (received : (receivedOn log nm).length + taken ≤ (receivedOn log' nm).length) (marks : marked ≤ marked' + taken)
    (fits : taken = 0 ∨ shown ≤ (memoryBy config log nm).receive_bytes.val) :
    RunAhead mem config log' host' nm (shown - taken) marked' := by
  obtain ⟨more, rfl⟩ := grown
  have same : memoryBy config (log ++ more) nm = memoryBy config log nm := placesAfter_named ahead.named more
  refine ⟨named_append ahead.named, ?_, ?_⟩ <;> rw [same]
  · exact (runs _ (Nat.sub_le _ _) ahead.fresh).mono (by omega)
  · intro small
    have fits : shown ≤ (memoryBy config log nm).receive_bytes.val := by omega
    exact (ahead.shown fits).imp (by omega) (runs _ fits)

/-- After a step that took nothing. -/
theorem RunAhead.after (ahead : RunAhead mem config log host nm shown marked) (grown : log <+: log')
    (runs : ∀ k ≤ (memoryBy config log nm).receive_bytes.val, RunHolds mem (memoryBy config log nm) host nm k →
      RunHolds mem (memoryBy config log nm) host' nm k)
    (marks : marked ≤ marked') : RunAhead mem config log' host' nm shown marked' := by
  refine ahead.step (taken := 0) grown runs ?_ marks (.inl rfl)
  obtain ⟨more, rfl⟩ := grown
  rw [receivedOn_append, List.length_append]
  omega

theorem RunAhead.of_runs (ahead : RunAhead mem config log host nm shown marked)
    (kept : TcpLayerTopJoin.RunsKept mem host host') (marks : marked ≤ marked') :
    RunAhead mem config log host' nm shown marked' :=
  ahead.after List.prefix_rfl (fun _ _ holds => holds.of_runs kept) marks

/-- Where the whole ring lies ahead. -/
theorem RunAhead.of_whole (named : tcpNameId nm ∈ names (toHostLog (project log)))
    (whole : RunHolds mem (memoryBy config log nm) host nm (memoryBy config log nm).receive_bytes.val) :
    RunAhead mem config log host nm shown marked :=
  ⟨named, whole.mono (Nat.sub_le _ _), fun small => .inr (whole.mono small)⟩

#print axioms RunAhead.step

end StackAccept
