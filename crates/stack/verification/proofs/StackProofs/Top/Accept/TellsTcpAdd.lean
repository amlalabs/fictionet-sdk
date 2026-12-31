import StackProofs.Top.Accept.TcpNoPlace
import StackProofs.Top.Accept.TellsCalls

/-! # `Tells`: `add_tcp`

A handle is given for a row the program holds no socket of, one of the places of the table, and the ledger gains it with the
memory of the row. `add_tcp` refuses for a reason that `NoTcpPlace` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

theorem tellsCall_addTcp (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets)
    {buffers : sockets.layout.TcpBuffers} (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (answer, next)) :
    TellsCall o s (PublicCall.addTcp (p := p) (before := before) buffers answer next ran) := by
  obtain ⟨_, _, _, calls, -, named, -⟩ := public_tcp_add_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
    p.storage.tcpMemory p.storage.tcpEntries ran
  refine tellsCall_tcp named @fun _ _ g _ steps step stands shown _ onRecord _ _ => ?_
  cases answer with
  | Ok h =>
    obtain ⟨_, _, again, row⟩ := stands.row_added ran
    cases Library.ok_inj (named.symm.trans again)
    obtain ⟨inside, memory, at_⟩ := stands.new_memory (call := .addTcp _ _ _ ran)
      (more := { tcpLog := steps, tcpEvents := _ }) named onRecord rfl rfl ran
    exact ⟨g.withTcp h memory, userCalls_settles fun c mem => ⟨_, row.settles c mem⟩, row.fresh, row.apart, inside, memory,
      at_, rfl⟩
  | Err e =>
    exact ⟨g, userCalls_settles fun c mem => (stands.unsettled ran named c mem).imp fun _ => .imp fun _ is => ⟨_, is⟩, rfl,
      shown.denied ▸ stands.no_place_after ran named onRecord rfl⟩

end StackAccept
