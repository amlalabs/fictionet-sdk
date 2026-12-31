import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.UdpAdded
import StackProofs.Top.Accept.UdpRefitItems

/-! # The step law for `add_udp`

One of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

theorem keepsProgram_addUdp {buffers : sockets.layout.UdpBuffers} (answer : core.result.Result sockets.UdpHandle sockets.Full)
    (next : p.Sockets)
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (answer, next)) :
    KeepsProgram o s (PublicCall.addUdp (p := p) (before := before) buffers answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  have told_ := tells.2.1
  rw [shown.said] at told_
  obtain ⟨_, ⟨run, passed, rows, -, refits, rfl⟩, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  obtain rfl := items_of_ran read
  have table := stands.program.udpTable.same_records
    (r' := r.and (recordsSeen (p := p) (UdpRecord.resized run passed rows).seen (itemsOf passed)))
    (append_refits refits.isRefit) (by simp [Records.and])
  have noError := errorsOn_refit_items refits.isRefit
  have occupied := stands.reached.udp.carrier.table
  cases answer with
  | Err _ =>
    obtain rfl := told_.2.2.1
    obtain ⟨tcp, table⟩ := table.not_added occupied ran
    exact stands.keeps_udp saw shown rfl tells clock tcp noError (.refl _) table
  | Ok h =>
    obtain ⟨-, -, -, -, -, _, -, rfl⟩ := told_
    obtain ⟨tcp, -, -, table⟩ := table.added occupied ran
    exact stands.keeps_udp saw shown rfl tells clock tcp noError { Program.SameTcp.refl g with } table

#print axioms keepsProgram_addUdp

end StackAccept
