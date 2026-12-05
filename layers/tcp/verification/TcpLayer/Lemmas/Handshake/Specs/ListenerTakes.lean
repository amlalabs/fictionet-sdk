import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq

/-! # A listener the segment can go to

`ListenerTakes`: the row listens on the segment's destination port and binding,
and no row holds the segment's connection. Several rows may listen on one port
(#307); `find_for` selects the lowest of them, and a passive SYN-RECEIVED row
that returns to LISTEN at the arrival's tick keeps the segment it was taking.
Either way the row that takes the segment is a listener in this sense.

* `listenerTakes_of_find_for`: the listener `find_for` selects.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSpecs

variable {M Bf Rn Rw Ow : Type}

/-- Row `row` listens on the segment's destination port and binding, and no
row of host `s` holds the segment's connection. -/
def ListenerTakes (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop :=
  MatchesPeerListen row net dp ∧
    ∀ j other, SlotSome mem s j other → ¬ MatchesPeerConn other net sp dp

/-- The listener `find_for` selects takes the segment. -/
theorem listenerTakes_of_find_for {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {index : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (find : Tcp.find_for mem s net sp dp = ok (some index)) :
    ListenerTakes mem s row net sp dp := by
  obtain ⟨count, counted, _, oldRead⟩ := selected
  obtain ⟨found, read, present, _⟩ := find_for_spec hRows s count counted net sp dp
  rw [find] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨observed, slot, matching⟩ := present index rfl
  obtain ⟨_, _, _, readRow⟩ := slot
  rw [oldRead] at readRow
  obtain rfl := Option.some.inj (Result.ok_injective readRow)
  rcases matching with active | listening
  · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, listens] at active)
  · exact listening

#print axioms listenerTakes_of_find_for

end TcpLayerTopHandshakeSpecs
