import StackProofs.Acceptance.Program

/-! # What a connection was shown and did not take, against TCP's record

The clause `shown` of `ProgramOf`. Octets that the program was shown stay what a RECEIVE may give, until it takes them.
An ABORT that was taken flushes them (RFC 9293 3.10.5): then the connection is over and nothing waits. The program's
ledger keeps them, so the clause says that too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {g g' : Program} {r : Records}

/-- Octets shown on a connection and not taken: a RECEIVE may give them, or the connection is over and nothing
waits. -/
def ShownWaits (o : Offsets) (s : Settings) (r : Records) (nm : Option TcpName) (octets : List U8) : Prop :=
  octets ≠ [] → ∃ n, nm = some n ∧ (Receivable o s r n octets ∨ NoneWaits o s r n ∧ Over o s r n)

/-- The clause `shown` of `ProgramOf`. -/
def ShownReceivable (o : Offsets) (s : Settings) (g : Program) (r : Records) : Prop :=
  ∀ h, ShownWaits o s r (g.nm h) (g.shown h)

theorem ShownReceivable.same (shown : ShownReceivable o s g r) (octets : g'.shown = g.shown) (names : g'.nm = g.nm) :
    ShownReceivable o s g' r := fun h => by
  rw [octets, names]; exact shown h

end StackAccept
