import StackProofs.Top.Accept.ProgramOfRecords
import StackProofs.Top.Accept.UdpUnfitItems
import UdpLayer.Top.ReceiveStays

/-! # The ledger over records that grew by reports of datagrams that no longer fit

`ProgramOf.and_unfit`. The clause that takes work is `next`: the datagram shown to the program and not taken is still
one that a RECEIVE may give (`ReceivableDatagram.later`), by UDP's `receive_stays`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls UdpLayerTop UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- Two items that are read as a RECEIVE that gave a datagram are its call and its answer. -/
private theorem receive_items {items : List UdpEv} {slot : Usize}
    {held : fictionet_interface_datagrams_with_ports.Held Usize} {octets : List U8}
    (calls : udpCalls items = [.received slot held octets]) (two : items.length = 2) :
    ∃ handle out out', items = [.above (.call (.inl (.inl (.Receive handle, out)))),
      .up (.answer (.inl (.inl (some (.Received slot (some held)), out'))))] := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp two
  unfold udpCalls at calls
  split at calls
  · rename_i call answer rest is
    cases is
    simp only [udpCalls, List.append_nil] at calls
    unfold udpCallOf at calls
    split at calls <;> simp at calls
    obtain ⟨rfl, rfl, _⟩ := calls
    exact ⟨_, _, _, rfl⟩
  · rename_i is
    cases is
    simp [udpCalls] at calls
  · cases calls

/-- Such an item asks for a report or for nothing. -/
private theorem unfit_asks {more : List UdpEv} (unfit : ∀ e ∈ more, UdpUnfitItem e) :
    ∀ done, ∀ call ∈ tookAbove udpReading done more, call = .inr () := by
  induction more with
  | nil => intro _ _ here; cases here
  | cons e rest ih =>
    intro done call here
    have later := ih fun e here => unfit e (.tail _ here)
    rcases List.mem_append.mp here with first | here
    · cases unfit e (.head _) with
      | pull => exact List.mem_singleton.mp first
      | told | pulled => cases first
    · exact later _ _ here

/-- It leaves the port that each handle names. -/
private theorem unfit_port {more : List UdpEv} (unfit : ∀ e ∈ more, UdpUnfitItem e) (handle : Usize) (out : Slice U8) :
    ∀ log : List UdpEv, udpReading.above (ups (log ++ more)) (.call (.inl (.inl (.Receive handle, out)))) =
      udpReading.above (ups log) (.call (.inl (.inl (.Receive handle, out)))) := by
  induction more with
  | nil => intro log; rw [List.append_nil]
  | cons e rest ih =>
    intro log
    rw [List.append_cons, ih fun e here => unfit e (.tail _ here), ups_append]
    cases unfit e (.head _) with
    | pull => exact congrArg (udpReading.above · _) (List.append_nil _)
    | told | pulled =>
      refine congrArg (fun port => Sum.inl (Udp.Host.Call.receive port (some out.length))) ?_
      simp only [Udp.Host.udpHandlePort, List.filterMap_append, List.foldl_append]
      rfl

/-- **A datagram that a RECEIVE may give stays one** after such items. -/
theorem ReceivableDatagram.later {s : Settings} {r more : Records} {slot : Usize} {octets : List U8}
    {from_ : sockets.udp.UdpTo} (may : ReceivableDatagram s r slot octets from_) (unfit : UnfitItems more.udpLog)
    (past : Kept (udpRules s) udpReading r.udpRun (ordinaryIn r.udpLog))
    (grown : Kept (udpRules s) udpReading (r.and more).udpRun (ordinaryIn (r.and more).udpLog)) :
    ReceivableDatagram s (r.and more) slot octets from_ := by
  obtain ⟨steps, items, held, calls, two, src, port, dst, length, kept⟩ := may
  obtain ⟨handle, out, out', rfl⟩ := receive_items calls two
  have both : ordinaryIn (r.and more).udpLog = ordinaryIn r.udpLog ++ ordinaryIn more.udpLog := List.filterMap_append
  have grown : Kept (udpRules s) udpReading (r.udpRun ++ more.udpRun)
      (ordinaryIn r.udpLog ++ ordinaryIn more.udpLog) := by rw [← both]; exact grown
  obtain ⟨silent, asked, given, _⟩ := past.step kept
  obtain ⟨_, reports, _, _⟩ := past.step grown
  -- What the events of the RECEIVE hand up is the datagram.
  obtain ⟨d, gives⟩ : ∃ d, steps.flatMap (udpRules s).up = [.inl (.result (.received (some d)))] := by
    generalize steps.flatMap (udpRules s).up = made at given
    change List.Forall₂ udpReading.up [.answer (.inl (.inl (some (.Received slot (some held)), out')))] made at given
    cases given with
    | @cons _ up _ _ is none_ =>
      cases none_
      cases up with
      | inl up => exact ⟨_, congrArg (fun up => [Sum.inl up]) ((udpReading_up_iff (.answer (some (.Received slot (some held)), out')) up).mp is)⟩
      | inr _ => exact (show False from is).elim
  rw [gives] at given
  obtain ⟨event, is, again⟩ : ∃ event, event = _ ∧ (udpRules s).Allowed (r.udpRun ++ more.udpRun ++ [event]) :=
    ⟨_, rfl, receive_stays kept.allowed asked gives silent grown.allowed fun call here =>
      unfit_asks unfit.ordinary _ call (Eq.mp (congrArg (call ∈ ·) reports) here)⟩
  refine ⟨[event], _, held, calls, two, src, port, dst, length, ?_⟩
  subst is
  rw [both]
  change Kept (udpRules s) udpReading (r.udpRun ++ more.udpRun ++ [_]) _
  exact
    { allowed := again
      below := by rw [List.flatMap_append, grown.below, tookBelow_append [] (_ ++ _)]; rfl
      above := by
        rw [List.flatMap_append, grown.above, tookAbove_append [] (_ ++ _)]
        exact congrArg (_ ++ [·]) (unfit_port unfit.ordinary handle out _).symm
      up := by rw [ups_append]; unfold Rfc.madeUp; rw [List.flatMap_append]; exact List.rel_append grown.up given
      down := by
        rw [downs_append]; unfold Rfc.madeDown; rw [List.flatMap_append]; exact List.rel_append grown.down .nil }

/-- **The ledger over records that grew so**, with nothing of TCP. -/
theorem ProgramOf.and_unfit {p : PublicProfile} {o : Offsets} {s : Settings} {state : p.State} {g : Program}
    {r more : Records} (before : ProgramOf o s state g r) (tcpLog : more.tcpLog = []) (tcpEvents : more.tcpEvents = [])
    (unfit : UnfitItems more.udpLog) (past : Kept (udpRules s) udpReading r.udpRun (ordinaryIn r.udpLog))
    (grown : Kept (udpRules s) udpReading (r.and more).udpRun (ordinaryIn (r.and more).udpLog)) :
    ProgramOf o s state g (r.and more) :=
  before.with_udp_records (by simp [Records.and, tcpLog]) (by simp [Records.and, tcpEvents])
    (fun h mem slot at_ => (congrArg (boundAt slot) (unfit.udpCalls_append _)).trans (before.bound h mem slot at_))
    (fun h mem slot at_ => (before.permitted h mem slot at_).trans (unfit.permittedAt_append slot _ _).symm)
    (fun h octets from_ shown =>
      have ⟨slot, port, bound, may⟩ := before.next h octets from_ shown
      ⟨slot, port, bound, may.later unfit past grown⟩)
    (fun h => (before.drafted h).trans (by simp [Records.and]))

#print axioms ReceivableDatagram.later
#print axioms ProgramOf.and_unfit

end StackAccept
