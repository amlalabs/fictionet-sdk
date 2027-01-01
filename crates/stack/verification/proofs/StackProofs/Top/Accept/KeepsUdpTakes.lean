import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.UdpEntryWrittenOf

/-! # The step law for `take_error` and `set_options` of a UDP socket

`KeepsProgram` for the two calls: the ledger the text names after the call is true of the table the
call left. Two of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- The rows after an entry is written in the table, where UDP itself is as it was. -/
private theorem rows_same {next : p.UdpTable} {slot : Usize} {entry entry' : sockets.UdpEntry}
    (written : UdpEntryWritten p.udp before.sockets.udp.entries next.entries slot entry entry')
    (layer : next.udp = before.sockets.udp.udp) (tag : entry'.tag = entry.tag)
    (generation : entry'.generation = entry.generation) :
    SameUdpRows before.sockets (before.withUdp next).sockets :=
  sameUdpRows_of_written written tag generation fun _ row read =>
    ⟨row, (congrArg (fun u => (udpRowsOf p.udp).row u.rows _) layer).trans read, .refl _⟩

theorem keepsProgram_takeUdpError (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle) (next : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next)) :
    KeepsProgram o s (PublicCall.takeUdpError (p := p) (before := before) handle minted answer next ran) := by
  rw [StackEffect.udp_view_take_error] at ran
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have told_ := tells.2.1
  rw [shown.said] at told_
  have table : UdpTableOf before.sockets g (r.and {}) := by rw [Records.and_nothing]; exact stands.program.udpTable
  obtain ⟨taken, fields⟩ := udp_take_error_of_run p.storage.udpEntries ran
  cases taken with
  | stale _ same_ =>
    obtain rfl := same_
    obtain rfl := told_.2.2.2
    exact stands.keeps_udp saw shown rfl tells clock rfl (fun _ => rfl) (.refl _) table
  | taken slot entry selected _ written =>
    obtain rfl := told_.2.2.2.2
    exact stands.keeps_udp saw shown rfl tells clock rfl (fun _ => rfl)
      (Program.SameButUdpSockets.set g _ _ _ _).toSameTcp
      (table.written selected written rfl (rows_same written (congrArg (·.udp) fields) rfl rfl)
        (.set g _ _ _ _)
        (fun named => { table.udp handle entry named with error := by simp [put] })
        (fun _ ne => ⟨rfl, by simp [put, ne], rfl⟩) table.drafted)

theorem keepsProgram_setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.udp.UdpOptions) (made : MadeByNew options.ip_options)
    (answer : core.result.Result Unit sockets.udp.UdpOptionsError) (next : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.set_options p.udp before.sockets.udp handle options = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setUdpOptions (p := p) (before := before) handle minted options made answer next ran) := by
  rw [StackEffect.udp_view_set_options] at ran
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have told_ := tells.2.1
  rw [shown.said] at told_
  have table : UdpTableOf before.sockets g (r.and {}) := by rw [Records.and_nothing]; exact stands.program.udpTable
  obtain ⟨set, fields⟩ := udp_set_options_of_run p.storage.udpEntries ran
  cases set with
  | stale _ same_ | zeroHop _ _ _ same_ =>
    obtain rfl := same_
    obtain rfl := told_.2.2.1
    exact stands.keeps_udp saw shown rfl tells clock rfl (fun _ => rfl) (.refl _) table
  | set slot entry selected nonzero _ written =>
    obtain rfl := told_.2.2.2.2
    exact stands.keeps_udp saw shown rfl tells clock rfl (fun _ => rfl)
      (Program.SameButUdpSockets.set g _ _ _ _).toSameTcp
      (table.written selected written rfl (rows_same written (congrArg (·.udp) fields) rfl rfl)
        (.set g _ _ _ _)
        (fun named => { table.udp handle entry named with options := by simp [put] })
        (fun _ ne => ⟨by simp [put, ne], rfl, rfl⟩) table.drafted)

#print axioms keepsProgram_takeUdpError
#print axioms keepsProgram_setUdpOptions

end StackAccept
