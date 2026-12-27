import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable

/-! # A native state, with its ledger and its records

`StandsAt o s n state g r`: the state is reached at a model whose histories, after the `n` Link events of
the constructor, are the records `r`, it holds
what the ledger `g` says the program knows, and its TCP table is ready (`TcpTableReady`, the premise of
`PublicReached.wake_in_time`). For fixed `o` and `s` it has the shape `CallReplays` asks of what stands
before and after each call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

def StandsAt {p : PublicProfile} (o : Offsets) (s : Settings) (n : Nat) (state : p.State) (g : Program)
    (r : Records) : Prop :=
  ∃ m, PublicReached p state m ∧ RecordsOf n m r ∧ ProgramOf o s state g r ∧
    TcpTableReady p.tcp state.sockets.tcp

end StackAccept
