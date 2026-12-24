import StackProofs.Top.Accept.ProgramOfRecords
import StackProofs.Top.Accept.ReceiveWaits

/-! # The ledger over records that grew where nothing passed

`ProgramOf.and_silent`: UDP's run may go on, as at a sync, while nothing passes the sides of either transport. The
clause that takes work is `next`: the datagram shown to the program and not taken is still one that a RECEIVE may give
(`ReceivableDatagram.later`), by UDP's `receive_stays`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls UdpLayerTop UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- **A datagram that a RECEIVE may give stays one** while nothing passes UDP's sides. -/
theorem ReceivableDatagram.later {s : Settings} {r more : Records} {slot : Usize} {octets : List U8}
    {from_ : sockets.udp.UdpTo} (may : ReceivableDatagram s r slot octets from_) (silent : more.udpLog = [])
    (past : Kept (udpRules s) udpReading r.udpRun (ordinaryIn r.udpLog))
    (grown : Kept (udpRules s) udpReading (r.and more).udpRun (ordinaryIn (r.and more).udpLog)) :
    ReceivableDatagram s (r.and more) slot octets from_ := by
  obtain ⟨steps, items, held, calls, two, src, port, dst, length, kept⟩ := may
  obtain ⟨_, out, out', rfl, -⟩ := receive_items calls two
  have same : (r.and more).udpLog = r.udpLog := by simp [Records.and, silent]
  rw [same] at grown
  obtain ⟨sent, asked, given, _⟩ := past.step kept
  obtain ⟨_, reports, _, _⟩ := past.step (run' := more.udpRun) (log' := []) (by simpa [Records.and] using grown)
  have gives := receive_given past kept
  rw [gives] at given
  obtain ⟨event, is, again⟩ : ∃ event, event = _ ∧ (udpRules s).Allowed (r.udpRun ++ more.udpRun ++ [event]) :=
    ⟨_, rfl, receive_stays kept.allowed asked gives sent grown.allowed fun call here =>
      nomatch (Eq.mp (congrArg (call ∈ ·) reports) here : call ∈ [])⟩
  refine ⟨[event], _, held, calls, two, src, port, dst, length, ?_⟩
  subst is
  rw [same]
  change Kept (udpRules s) udpReading (r.udpRun ++ more.udpRun ++ [_]) _
  exact
    { allowed := again
      below := by rw [List.flatMap_append, grown.below, tookBelow_append [] (ordinaryIn _)]; rfl
      above := by rw [List.flatMap_append, grown.above, tookAbove_append [] (ordinaryIn _)]; rfl
      up := by rw [ups_append]; unfold Rfc.madeUp; rw [List.flatMap_append]; exact List.rel_append grown.up given
      down := by
        rw [downs_append]; unfold Rfc.madeDown; rw [List.flatMap_append]; exact List.rel_append grown.down .nil }

/-- **The ledger over records that grew so.** -/
theorem ProgramOf.and_silent {p : PublicProfile} {o : Offsets} {s : Settings} {state : p.State} {g : Program}
    {r more : Records} (before : ProgramOf o s state g r) (tcpLog : more.tcpLog = []) (tcpEvents : more.tcpEvents = [])
    (silent : more.udpLog = []) (past : Kept (udpRules s) udpReading r.udpRun (ordinaryIn r.udpLog))
    (grown : Kept (udpRules s) udpReading (r.and more).udpRun (ordinaryIn (r.and more).udpLog)) :
    ProgramOf o s state g (r.and more) :=
  have same : (r.and more).udpLog = r.udpLog := by simp [Records.and, silent]
  before.with_udp_records (by simp [Records.and, tcpLog]) (by simp [Records.and, tcpEvents])
    (fun h mem slot at_ => by rw [same]; exact before.bound h mem slot at_)
    (fun h mem slot at_ => by rw [same]; exact before.permitted h mem slot at_)
    (fun h octets from_ shown =>
      have ⟨slot, port, bound, may⟩ := before.next h octets from_ shown
      ⟨slot, port, bound, may.later silent past grown⟩)
    (fun h => (before.drafted h).trans (by simp [Records.and]))

#print axioms ReceivableDatagram.later
#print axioms ProgramOf.and_silent

end StackAccept
