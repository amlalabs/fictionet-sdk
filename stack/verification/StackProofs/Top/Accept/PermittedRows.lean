import StackProofs.Top.Accept.UdpNamesHeld

/-! # A socket the program has the permission for has a row that may send from 0.0.0.0

The other direction of `PermitsHeld`: a send that names 0.0.0.0 with the permission goes from 0.0.0.0, so the row
has to hold what the ledger says (`Program.asksSource`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g told : Program}
  {r r' more : Records} {m next : PublicModel p} {one : Step} {call : PublicCall p before after} {tcpNow : Nat}

def PermittedRows (state : p.State) (g : Program) : Prop :=
  ∀ h ∈ g.udps, g.permitted h = true → ∀ slot : Usize, slot.val = h.row.val → ∀ row,
    (udpRowsOf p.udp).row state.sockets.udp.udp.rows slot = ok (some row) → row.bootstrap = .Acquiring

/-- **After every public call.** Not proved yet. -/
theorem PermittedRows.step (held : PermittedRows before g) (reached : PublicReached p before m)
    (program : ProgramOf o s before g r) (names : UdpNamesHeld before g) (there : PublicReached p after next)
    (shown : StepOf call one) (tells : Tells o s r' more g told one) :
    PermittedRows after (told.after o s one r' more tcpNow) := by
  sorry

end StackAccept
