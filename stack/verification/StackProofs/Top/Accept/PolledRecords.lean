import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Accept.TcpRecordAfter

/-! # What the program knows of its TCP connections by the record, after a poll

A poll leaves the row of a socket the program holds to its connection (`StandsWith.row_since`): it settles only rows
whose socket left. So a connection that was over on record is so after each of the four polls
(`StandsWith.over_polled`). What waited on one may be received still, where the poll records no call of the program
(`StandsWith.shown_polled`).

NOT PROVED here: that a poll records no call of the program, and the clauses `over` and `shown` for what the program is
told in the poll itself (a reset, new octets).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {s : Settings} {n : Nat}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}
  {h : sockets.TcpHandle} {nm : TcpName}

/-- The row of a connection the program holds is held for it after a poll as at any table since its start. -/
theorem StandsWith.row_since {o : Offsets} (stands : StandsWith o s n before m g r)
    (isPoll : polls (shownBy call) = true) (has : g.nm h = some nm) {table : p.TcpTable} {reads : U64}
    (moved : TcpTablePolled p.tcp p.udp reads table after.sockets) :
    ∃ old row, TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host nm.row old ∧
      TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host nm.row row ∧
      TcpLayerTopJoin.HeldAs old row := by
  have aged := tcp_aged call isPoll
  obtain ⟨held, at_⟩ := stands.program.tcpTable.name_row has
  obtain ⟨e, named⟩ := (stands.program.tcps_polled aged h).mp held
  have inUse := (stands.program.tcp_polled aged named).1
  obtain ⟨-, ⟨es, read, here⟩, -⟩ := named
  rw [← handleRow_val h.row] at here
  rw [at_]
  obtain ⟨row, slot⟩ := (stands.reached.tcpTableKept stands.table call).seated es read _ e here
  obtain ⟨_, _, back⟩ := moved.named_rows p.storage.tcpEntries p.storage.tcpLayer es read
  obtain ⟨old, prior, same⟩ := (back _ e here inUse).2 row slot
  exact ⟨old, row, prior, slot, same⟩

/-- So a connection that was over at a table since the start of a poll is over after it. -/
theorem StandsWith.name_since {o : Offsets} (stands : StandsWith o s n before m g r)
    (isPoll : polls (shownBy call) = true) (has : g.nm h = some nm) {table : p.TcpTable} {reads : U64}
    (moved : TcpTablePolled p.tcp p.udp reads table after.sockets) :
    TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host after.sockets.tcp.host nm :=
      fun row slot same => by
  obtain ⟨old, _, prior, slot', held⟩ := stands.row_since isPoll has moved
  obtain rfl := TcpLayerTopJoin.SlotSome.unique slot' slot
  exact ⟨old, prior, held.generation.symm.trans same, held.shut, held.closed⟩

/-- The end of a connection that the program knew before a poll is on record after it. -/
theorem StandsWith.over_polled (stands : StandsWith codeOffsets s n before m g r)
    (isPoll : polls (shownBy call) = true) (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (read : UdpItemsOf (PublicObservation.udps seen) items) {how : Ending} (over : g.over h = some how)
    (has : g.nm h = some nm) :
    ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) nm fun _ log => OverAs how log := by
  obtain ⟨_, moved⟩ := stands.reached.tcp_polled call isPoll
  exact stands.over_kept (tcpRel_of_reached reached (stands.records.step valid read)
    (stands.holds.follows valid.follows)) rfl over has (stands.name_since isPoll has moved)

/-- What the program was shown before a poll that records no call of the program, and did not take, may be received
after it, or the connection is over and nothing waits. -/
theorem StandsWith.shown_polled (stands : StandsWith codeOffsets s n before m g r)
    (isPoll : polls (shownBy call) = true) (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (quiet : ∀ asked, .above (.call (.inl asked)) ∉ (recordsSeen seen items).tcpEvents) (h : sockets.TcpHandle) :
    ShownWaits codeOffsets s (r.and (recordsSeen seen items)) (g.nm h) (g.shown h) := by
  refine stands.shown_kept (tcpRel_of_reached reached (stands.records.step valid read)
    (stands.holds.follows valid.follows)) rfl rfl (taken := []) (fun nm has was there => ?_)
    fun _ _ => .nothing fun _ _ _ asked => (quiet _ asked).elim
  obtain ⟨_, moved⟩ := stands.reached.tcp_polled call isPoll
  obtain ⟨old, row, prior, slot, held⟩ := stands.row_since isPoll has moved
  obtain rfl := Option.some.inj (Library.ok_inj (prior.choose_spec.2.2.symm.trans there))
  exact ⟨row, slot.choose_spec.2.2, held⟩

#print axioms StandsWith.row_since
#print axioms StandsWith.name_since
#print axioms StandsWith.over_polled
#print axioms StandsWith.shown_polled

end StackAccept
