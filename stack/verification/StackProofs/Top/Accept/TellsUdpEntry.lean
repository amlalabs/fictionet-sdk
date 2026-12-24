import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.ReadsOptions
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # The whole-stack statement, `TellsUdp`: the calls that reach no layer

`TellsUdp` (Acceptance/Tells.lean) for the calls whose native code calls no layer, each at the step
its native code made (`PublicCall.Saw`), with the records that step added and the ledger the native
state holds before the call (`ProgramOf`):

* `set_options` of a UDP socket (`udpOptions`), set and refused: `tellsUdp_setUdpOptions`.
* `take_error` of a UDP socket (`udpError`), taken and refused: `tellsUdp_takeUdpError`.
* every call that is on no UDP socket and logged nothing of UDP (`tellsUdp_elsewhere_step`): the arm
  says that UDP's record gained no datagram and no call. On this base every step `Saw` states logged
  nothing of UDP (`saw_no_udp`).

Arms of the clause, not the clause. NOT here: `udpPeek` and `udpPeekSlice` (`udpShown`: that the datagram
shown is one a RECEIVE may give), and every UDP call that reaches the UDP layer, for which `Saw` has no
case on this base. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- The entry the lookup selects for a minted UDP handle is the one the handle names. -/
theorem udp_selected_named {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot)) :
    ∃ entries entry, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.sockets.udp.entries = ok entries ∧
      entries.val[slot.val]? = some entry ∧ UdpNamed before.sockets handle entry := by
  obtain ⟨entries, read, found⟩ := udpSockets_lookup p.storage.udpEntries before.sockets.udp handle
  rcases found with ⟨refused, -⟩ | ⟨slot', entry, selected', place, here, tag⟩
  · cases Library.ok_inj (refused.symm.trans selected)
  · cases Library.ok_inj (selected'.symm.trans selected)
    exact ⟨entries, entry, read, here, minted, ⟨entries, read, by rw [← place]; exact here⟩, tag⟩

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
      (match answer with
        | .Ok _ => { g with udpOptions := put g.udpOptions handle asked }
        | .Err _ => g)
      (.udpOptions handle asked answer) := by
  obtain ⟨set, -⟩ := udp_set_options_of_run p.storage.udpEntries ran
  cases set with
  | stale refused _ => exact ⟨rfl, rfl, rfl, fun held => program.udp_not_refused held refused⟩
  | zeroHop slot selected zero _ => exact ⟨rfl, rfl, rfl, zero⟩
  | set slot entry selected nonzero _ _ =>
    obtain ⟨_, e, _, _, named⟩ := udp_selected_named minted selected
    exact ⟨rfl, rfl, (program.udps handle).mpr ⟨e, named⟩, nonzero, rfl⟩

/-- `take_error` of a UDP socket: it hands over the error the ledger has for a socket the program
holds, and is refused for a handle it does not hold. -/
theorem tellsUdp_error (program : ProgramOf o s before g r) {handle : sockets.UdpHandle}
    (minted : handle.tag ≠ 0#u64)
    {answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next))
    (r' : Records) (addressing : iface.Addressing) :
    TellsUdp s r' addressing [] [] g
      (match answer with
        | .Ok _ => { g with udpError := put g.udpError handle none }
        | .Err _ => g)
      (.udpError handle answer) := by
  obtain ⟨taken, -⟩ := udp_take_error_of_run p.storage.udpEntries ran
  cases taken with
  | stale refused _ => exact ⟨rfl, rfl, fun held => program.udp_not_refused held refused, rfl⟩
  | taken slot entry selected _ written =>
    obtain ⟨entries, e, read, here, named⟩ := udp_selected_named minted selected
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

/-! ## At the step the native code made -/

variable {after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem}
  {step : Step}

/-- Every step `Saw` states logged nothing of UDP. -/
theorem saw_no_udp {call : PublicCall p before after} (saw : call.Saw m next seen) :
    PublicObservation.udps seen = [] := by
  rcases saw.cases with ⟨-, rfl, -⟩ | ⟨calls, steps, -, -, -, rfl⟩
  · rfl
  · simp [tcpRanSeen, PublicObservation.udps]

/-- **`TellsUdp` at a call on no UDP socket** whose step logged nothing of UDP, with the records the
step added, for every ledger after it: the text asks nothing of the ledger here. -/
theorem tellsUdp_elsewhere_step {call : PublicCall p before after} (quiet : PublicObservation.udps seen = [])
    (read : UdpItemsOf (PublicObservation.udps seen) items) (shown : StepOf call step)
    (other : onUdpSocket (shownBy call) = false) (s : Settings) (r : Records) (g told : Program) :
    TellsUdp s (r.and (recordsSeen seen items)) step.addressing (acceptedIn (recordsSeen seen items).udpLog)
      (udpCalls (ordinaryIn (recordsSeen seen items).udpLog)) g told step.call := by
  obtain rfl := no_items read quiet
  rw [shown.said]
  exact tellsUdp_elsewhere _ _ _ _ _ other

/-- **`TellsUdp` at `setUdpOptions`**, at the step its native code made. -/
theorem tellsUdp_setUdpOptions (program : ProgramOf o s before g r) {handle : sockets.UdpHandle}
    {minted : handle.tag ≠ 0#u64} {asked : sockets.udp.UdpOptions}
    {answer : core.result.Result Unit sockets.udp.UdpOptionsError} {table : p.UdpTable}
    {ran : sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle asked = ok (answer, table)}
    (saw : (PublicCall.setUdpOptions (p := p) (before := before) handle minted asked answer table ran).Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (shown : StepOf (PublicCall.setUdpOptions (p := p) (before := before) handle minted asked answer table ran) step) :
    TellsUdp s (r.and (recordsSeen seen items)) step.addressing (acceptedIn (recordsSeen seen items).udpLog)
      (udpCalls (ordinaryIn (recordsSeen seen items).udpLog)) g
      (match answer with
        | .Ok _ => { g with udpOptions := put g.udpOptions handle asked }
        | .Err _ => g)
      step.call := by
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  rw [shown.said]
  exact tellsUdp_options program minted ran _ _

/-- **`TellsUdp` at `takeUdpError`**, at the step its native code made. -/
theorem tellsUdp_takeUdpError (program : ProgramOf o s before g r) {handle : sockets.UdpHandle}
    {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle} {table : p.UdpTable}
    {ran : sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, table)}
    (saw : (PublicCall.takeUdpError (p := p) (before := before) handle minted answer table ran).Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (shown : StepOf (PublicCall.takeUdpError (p := p) (before := before) handle minted answer table ran) step) :
    TellsUdp s (r.and (recordsSeen seen items)) step.addressing (acceptedIn (recordsSeen seen items).udpLog)
      (udpCalls (ordinaryIn (recordsSeen seen items).udpLog)) g
      (match answer with
        | .Ok _ => { g with udpError := put g.udpError handle none }
        | .Err _ => g)
      step.call := by
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  rw [shown.said]
  exact tellsUdp_error program minted ran _ _

#print axioms tellsUdp_options
#print axioms tellsUdp_error
#print axioms tellsUdp_elsewhere
#print axioms saw_no_udp
#print axioms tellsUdp_elsewhere_step
#print axioms tellsUdp_setUdpOptions
#print axioms tellsUdp_takeUdpError

end StackAccept
