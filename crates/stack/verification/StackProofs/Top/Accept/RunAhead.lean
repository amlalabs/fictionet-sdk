import TcpLayer.Top.Calls.ReceiveAnswers
import TcpLayer.Top.Runs.RunHolds

/-! # The octets shown of a connection come in one run, or their count is written

`consume` takes octets past the end of the first run that `Tcp::readable` shows only up to the count that `peek_slice`
wrote in the entry. `RunAhead` says that such a count is there when the program needs it: the octets it was shown are no
more than the count, or they lie before the end of the ring, and so in the first run.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopJoin (TcpSettleEv)
open TcpTop (RunHolds receivedOn receivedOn_append)

set_option autoImplicit false

namespace StackAccept

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {config : fictionet_layer_tcp.memory.Config} {log log' : List TcpSettleEv}
  {host host' : fictionet_layer_tcp.Tcp TM B G C O} {nm : TcpName} {shown marked marked' taken : Nat}

/-- `shown` octets of the connection `nm` were shown, and `marked` is the count in its entry. -/
structure RunAhead (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (config : fictionet_layer_tcp.memory.Config)
    (log : List TcpSettleEv) (host : fictionet_layer_tcp.Tcp TM B G C O) (nm : TcpName) (shown marked : Nat) : Prop where
  /-- The ring of a new connection starts at its first octet, and only a RECEIVE moves the start. -/
  fresh : RunHolds mem config host nm.row (config.receive_bytes.val - (receivedOn log nm).length)
  /-- More octets than the ring holds were shown only of a connection that is over. -/
  shown : shown ≤ config.receive_bytes.val → shown ≤ marked ∨ RunHolds mem config host nm.row shown

/-- After a step that took `taken` octets of the connection. -/
theorem RunAhead.step (ahead : RunAhead mem config log host nm shown marked)
    (runs : ∀ k ≤ config.receive_bytes.val, RunHolds mem config host nm.row k →
      RunHolds mem config host' nm.row (k - taken))
    (received : (receivedOn log nm).length + taken ≤ (receivedOn log' nm).length) (marks : marked ≤ marked' + taken)
    (fits : taken = 0 ∨ shown ≤ config.receive_bytes.val) :
    RunAhead mem config log' host' nm (shown - taken) marked' where
  fresh := (runs _ (Nat.sub_le _ _) ahead.fresh).mono (by omega)
  shown small := by
    have fits : shown ≤ config.receive_bytes.val := by omega
    exact (ahead.shown fits).imp (by omega) (runs _ fits)

/-- After a step that took nothing. -/
theorem RunAhead.after (ahead : RunAhead mem config log host nm shown marked)
    (runs : ∀ k ≤ config.receive_bytes.val, RunHolds mem config host nm.row k → RunHolds mem config host' nm.row k)
    (grown : log <+: log') (marks : marked ≤ marked') : RunAhead mem config log' host' nm shown marked' := by
  obtain ⟨more, rfl⟩ := grown
  exact ahead.step (taken := 0) runs (by rw [receivedOn_append, List.length_append]; omega) marks (.inl rfl)

theorem RunAhead.of_runs (ahead : RunAhead mem config log host nm shown marked)
    (kept : TcpLayerTopJoin.RunsKept mem host host') (marks : marked ≤ marked') :
    RunAhead mem config log host' nm shown marked' :=
  ahead.after (fun _ _ holds => holds.of_runs kept) List.prefix_rfl marks

/-- Where the whole ring lies ahead. -/
theorem RunAhead.of_whole (whole : RunHolds mem config host nm.row config.receive_bytes.val) :
    RunAhead mem config log host nm shown marked :=
  ⟨whole.mono (Nat.sub_le _ _), fun small => .inr (whole.mono small)⟩

#print axioms RunAhead.step

end StackAccept
