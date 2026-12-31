import StackProofs.Top.Accept.TellsUdpEntry
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The whole-stack statement, `TellsUdp`: a refused `close` of a UDP socket

One arm of `TellsUdp`: `close` of a UDP socket is refused only for a handle the program does not
hold, and the ledger stays. Stated for a call in which UDP's record gained no datagram and no call
(`sends = []`, `calls = []`): that the record gains none in a refused close is the law of the call that
names what it saw, and is NOT proved here. `remove_udp`, which the text shows as the same call, is
NOT here.

An arm of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem tellsUdp_close_refused {m : PublicModel p} (reached : PublicReached p before m)
    (program : ProgramOf o s before g r) {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64)
    {e : sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (.Err e, next))
    (r' : Records) (addressing : iface.Addressing) {clock : Nat} {denied : Denied → Prop} :
    TellsUdp s r' addressing clock denied [] [] g g (.udpClose handle (.Err e)) := by
  obtain ⟨-, refused, -⟩ :=
    udpSockets_close_outcome p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory reached.udp.carrier.table minted ran
  exact ⟨rfl, rfl, fun held => program.udp_not_refused held refused, rfl⟩

#print axioms tellsUdp_close_refused

end StackAccept
