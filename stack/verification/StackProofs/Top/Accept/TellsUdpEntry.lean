import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.ReadsOptions
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.UdpNamedLookup
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # The whole-stack statement, `TellsUdp`: the calls that reach no layer

`TellsUdp` (Acceptance/Tells.lean) for `set_options` and `take_error` of a UDP socket, taken and refused, and for every
call that is on no UDP socket. Each at the ledger the native state holds before the call (`ProgramOf`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- The lookup refuses no UDP handle the program holds. -/
theorem ProgramOf.udp_not_refused (program : ProgramOf o s before g r) {handle : sockets.UdpHandle}
    (held : handle ∈ g.udps)
    (refused : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Err ())) : False := by
  obtain ⟨e, -, ⟨es, read, here⟩, tag⟩ := (program.udps handle).mp held
  exact udp_named_not_refused read here tag refused

/-- `set_options` of a UDP socket: set for a socket the program holds and a hop limit that is not 0,
and refused for a handle it does not hold or for the hop limit 0. -/
theorem tellsUdp_options (program : ProgramOf o s before g r) {handle : sockets.UdpHandle}
    (minted : handle.tag ≠ 0#u64) {asked : sockets.udp.UdpOptions}
    {answer : core.result.Result Unit sockets.udp.UdpOptionsError} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle asked = ok (answer, next))
    (r' : Records) (addressing : iface.Addressing) :
    TellsUdp s r' addressing [] [] g
      (match (generalizing := false) answer with
        | .Ok _ => { g with udpOptions := put g.udpOptions handle asked }
        | .Err _ => g)
      (.udpOptions handle asked answer) := by
  obtain ⟨set, -⟩ := udp_set_options_of_run p.storage.udpEntries ran
  cases set with
  | stale refused _ => exact ⟨rfl, rfl, rfl, fun held => program.udp_not_refused held refused⟩
  | zeroHop slot selected zero _ => exact ⟨rfl, rfl, rfl, zero⟩
  | set slot entry selected nonzero _ _ =>
    obtain ⟨_, e, _, _, _, named⟩ := udp_selected_named minted selected
    exact ⟨rfl, rfl, (program.udps handle).mpr ⟨e, named⟩, nonzero, rfl⟩

/-- `take_error` of a UDP socket: it hands over the error the ledger has for a socket the program
holds, and is refused for a handle it does not hold. -/
theorem tellsUdp_error (program : ProgramOf o s before g r) {handle : sockets.UdpHandle}
    (minted : handle.tag ≠ 0#u64)
    {answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next))
    (r' : Records) (addressing : iface.Addressing) :
    TellsUdp s r' addressing [] [] g
      (match (generalizing := false) answer with
        | .Ok _ => { g with udpError := put g.udpError handle none }
        | .Err _ => g)
      (.udpError handle answer) := by
  obtain ⟨taken, -⟩ := udp_take_error_of_run p.storage.udpEntries ran
  cases taken with
  | stale refused _ => exact ⟨rfl, rfl, fun held => program.udp_not_refused held refused, rfl⟩
  | taken slot entry selected _ written =>
    obtain ⟨entries, e, read, here, -, named⟩ := udp_selected_named minted selected
    obtain ⟨old, new, readOld, -, hereOld, -⟩ := written
    cases Library.ok_inj (read.symm.trans readOld)
    obtain rfl : e = entry := Option.some.inj (here.symm.trans hereOld)
    exact ⟨rfl, rfl, (program.udps handle).mpr ⟨e, named⟩, (program.udp handle e named).error.symm, rfl⟩

/-- A call on a UDP socket: one `TellsUdp` has an arm for. -/
def onUdpSocket : ProgramCall → Bool
  | .udpAdd .. | .udpBind .. | .udpClose .. | .udpOptions .. | .udpSend .. | .udpRoom .. | .udpWritten ..
  | .udpShown .. | .udpTaken .. | .udpError .. | .udpPermission .. => true
  | _ => false

/-- A call on no UDP socket, in which UDP's record gained no datagram and no call. -/
theorem tellsUdp_elsewhere (s : Settings) (r' : Records) (addressing : iface.Addressing) (g told : Program)
    {call : ProgramCall} (other : onUdpSocket call = false) : TellsUdp s r' addressing [] [] g told call := by
  cases call <;> first | exact ⟨rfl, rfl⟩ | cases other

#print axioms tellsUdp_options
#print axioms tellsUdp_error
#print axioms tellsUdp_elsewhere

end StackAccept
