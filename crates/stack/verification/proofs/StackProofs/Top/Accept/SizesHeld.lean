import LinkLayer.Top.Constants
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.TellsNames
import StackProofs.Top.Accept.UdpSocketThere
import StackProofs.Top.Glue.PollLinkPlacesKept
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import StackProofs.Top.Glue.PollPublicUdpRefitTold
import StackProofs.Top.Glue.PollPublicUdpSizesStayCalls
import UdpLayer.Top.NewRowsUnbound
import UdpLayer.Top.SocketsRead

/-! # The network has the sizes it was made with, and its UDP sockets the queues they were opened on

Link's tables have the places of the memory they were given. Where places for UDP sockets keep their queues, each has those
it came with, and a UDP socket has the queues of the sizes that the program knows of.

`SizesHeld` holds when the network is made, and every public call keeps it.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (UdpHasQueues)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g g' : Program} {r r' : Records}

structure SizesHeld (s : Settings) (g : Program) (state : p.State) : Prop where
  atOpen : p.udp.AT_OPEN = ok s.udpAtOpen
  udpPlaces : s.udpAtOpen = false → ∀ slot row, (udpRowsOf p.udp).row state.sockets.udp.udp.rows slot = ok (some row) →
    UdpHasQueues p.udp row (s.udpQueues slot.val)
  udpSockets : ∀ h ∈ g.udps, ∀ slot row, slot.val = h.row.val →
    (udpRowsOf p.udp).row state.sockets.udp.udp.rows slot = ok (some row) → UdpHasQueues p.udp row (g.udpQueues h)
  /-- The queues of a UDP socket have room for an entry and for an octet. -/
  udpRoom : ∀ h ∈ g.udps, 0 < (g.udpQueues h).entries.val ∧ 0 < (g.udpQueues h).payload_bytes.val
  neighbours : (LinkLayerTop.reading state.ifaceState.stack.link).places.neighbours = s.neighbours
  neighbours6 : (LinkLayerTop.reading state.ifaceState.stack.link).places.neighbours6 = s.neighbours6
  /-- There is a place for a neighbour. -/
  neighbour : 0 < s.neighbours
  /-- There are more places for IPv6 neighbours than for default routers. -/
  neighbour6 : 2 < s.neighbours6

theorem SizesHeld.start {start : PublicNetStart p before} (made : MadeAsRun o start s) (none_ : g.udps = []) :
    SizesHeld s g before := by
  obtain ⟨neighbours, neighbours6⟩ := LinkLayerTop.TablePlaces.mk.inj start.link_places
  have ⟨neighbour, neighbour6, _⟩ := (interface_new_some start.ifaceNew).1
  rw [LinkConstants.routers6_val] at neighbour6
  refine ⟨made.asked.udpAtOpen, fun _ slot row read => ?_, by simp [none_], by simp [none_], neighbours.trans made.asked.neighbours.symm,
    neighbours6.trans made.asked.neighbours6.symm, made.asked.neighbours ▸ neighbour,
    made.asked.neighbours6 ▸ neighbour6⟩
  rw [(socket_set_new_fields start.socketsNew).udpLayerEq] at read
  obtain ⟨old, was, sizes⟩ := UdpLayerTop.udp_new_rows_sizes _ p.storage.udpLayer.rows start.udpNew read
  obtain ⟨rows, counted, places, -⟩ := made.asked.udpPlaces
  have inside : slot.val < s.udpPlaces := places ▸ Nat.lt_of_not_le fun past =>
    nomatch Library.ok_inj ((p.storage.udpLayer.rows.2.2.1 _ _ _ counted past).symm.trans was)
  obtain ⟨_, again, has⟩ := made.asked.udpQueues slot inside
  cases Library.ok_inj (was.symm.trans again)
  exact sizes _ has

/-- Where places keep their queues, each has those it came with after a call too. -/
theorem SizesHeld.places_after {m : PublicModel p} (held : SizesHeld s g before) (reached : PublicReached p before m)
    (call : PublicCall p before after) (keeps : s.udpAtOpen = false) (slot : Usize) (row : fictionet_layer_udp.Socket p.U p.P)
    (read : (udpRowsOf p.udp).row after.sockets.udp.udp.rows slot = ok (some row)) :
    UdpHasQueues p.udp row (s.udpQueues slot.val) := by
  have stay := reached.udp_sizes_stay call
  have keeps' := keeps ▸ held.atOpen
  obtain ⟨_ | old, _, was, -⟩ := p.storage.udpLayer.rows.1 before.sockets.udp.udp.rows slot
  · cases Library.ok_inj ((stay.none_ keeps' slot was).symm.trans read)
  · obtain ⟨_, now, same_⟩ := stay.some_ slot old was (.inl keeps')
    cases Library.ok_inj (now.symm.trans read)
    exact (held.udpPlaces keeps slot old was).same_ same_

theorem SizesHeld.step {m : PublicModel p} (held : SizesHeld s g before) (reached : PublicReached p before m)
    (call : PublicCall p before after) (program : ProgramOf o s before g r)
    (next : ProgramOf o s after g' r') (queues : ∀ h ∈ g'.udps, h ∈ g.udps ∧ g'.udpQueues h = g.udpQueues h ∨
      ∃ buffers, shownBy call = .udpAdd buffers (.Ok h) ∧ UdpQueuesAt s h.row buffers (g'.udpQueues h)) :
    SizesHeld s g' after := by
  have stay := reached.udp_sizes_stay call
  obtain ⟨neighbours, neighbours6⟩ := LinkLayerTop.TablePlaces.mk.inj call.link_places
  have places := held.places_after reached call
  -- A socket has the queues it had, or it was opened in the call.
  have sockets_ : ∀ h ∈ g'.udps, (∀ slot row, slot.val = h.row.val →
      (udpRowsOf p.udp).row after.sockets.udp.udp.rows slot = ok (some row) → UdpHasQueues p.udp row (g'.udpQueues h)) ∧
        0 < (g'.udpQueues h).entries.val ∧ 0 < (g'.udpQueues h).payload_bytes.val := fun h mine => by
    rcases queues h mine with ⟨was, same_⟩ | ⟨buffers, shown, at_⟩
    · rw [same_]
      refine ⟨fun slot row place read => ?_, held.udpRoom h was⟩
      obtain ⟨_, old⟩ := (program.udps h).mp was
      obtain ⟨_, new⟩ := (next.udps h).mp mine
      obtain ⟨_, _, there⟩ := udp_socket_there reached (old.selects place).selected
      obtain ⟨_, now, same_⟩ := stay.some_ slot _ there.rowAt (.inr ⟨h, _, _, old.1, old.selects place, new.selects place⟩)
      cases Library.ok_inj (now.symm.trans read)
      exact (held.udpSockets h was slot _ place there.rowAt).same_ same_
    · cases call <;> cases shown
      rename_i ran
      obtain ⟨some_, fit, slot, row, place, now, sized⟩ := (socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries
        p.storage.udpMemory reached.udp.carrier.table ran).1.opened p.storage.udpEntries p.storage.udpLayer p.storage.udpMemory
          reached.udp.carrier.table
      have least := fit.size
      have some_ : buffers.datagrams.val ≠ 0 := fun zero => some_ (UScalar.eq_of_val_eq zero)
      simp only [UdpLayerSim.SizeFits, some_, false_and, false_or] at least
      unfold UdpQueuesAt at at_
      cases gives : s.udpAtOpen with
      | true =>
        simp only [gives, ↓reduceIte] at at_
        rw [at_]
        refine ⟨fun slot' row' place' read => ?_, Nat.pos_of_ne_zero some_, Nat.lt_of_lt_of_le (by decide) least.2⟩
        obtain rfl : slot' = slot := UScalar.eq_of_val_eq (place'.trans place.symm)
        cases Library.ok_inj (now.symm.trans read)
        rcases sized with ⟨keeps, -⟩ | ⟨-, sized⟩
        · simp [held.atOpen, gives] at keeps
        · exact sized
      | false =>
        simp only [gives, Bool.false_eq_true, ↓reduceIte] at at_
        obtain ⟨is, entries, octets⟩ := at_
        exact ⟨fun slot' row' place' read => is ▸ place' ▸ places gives slot' row' read,
          (Nat.pos_of_ne_zero some_).trans_le entries, Nat.lt_of_lt_of_le (by decide) (least.2.trans octets)⟩
  exact ⟨held.atOpen, places, fun h mine => (sockets_ h mine).1, fun h mine => (sockets_ h mine).2, neighbours.trans held.neighbours,
    neighbours6.trans held.neighbours6, held.neighbour, held.neighbour6⟩

/-- The octets of a socket's send queue are the ones by which `rfc/udp` judges it. -/
theorem SizesHeld.inForce {m : PublicModel p} {n : Nat} (held : SizesHeld s g before) (reached : PublicReached p before m)
    (records : RecordsOf n m r) (holds : StackAcceptJoin.HoldsSettings s m) (program : ProgramOf o s before g r)
    {h : sockets.UdpHandle} (mine : h ∈ g.udps) : UdpSizesInForce s r h.row (g.udpQueues h) := by
  obtain ⟨_, named⟩ := (program.udps h).mp mine
  have place := handleRow_val h.row
  obtain ⟨_, _, there⟩ := udp_socket_there reached (named.selects place).selected
  obtain ⟨_, _, state, _⟩ := reached.udp.aligned
  obtain ⟨_, at_, reads⟩ := state.body.sockets.at_row there.rowAt
  obtain ⟨_, list, _, read, _, long⟩ := reads _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [place] at at_
  rw [UdpSizesInForce, holds.udpFacts, records.udpRun, ← UdpLayerTop.octets_of_run state.run, List.getElem?_map, at_,
    ← (held.udpSockets h mine _ _ place there.rowAt).octets ⟨list, read, long⟩]
  rfl

#print axioms SizesHeld.start
#print axioms SizesHeld.step

end StackAccept
