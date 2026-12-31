import TcpLayer.Top.Calls.New

/-! # When the constructor gives a host

The release theorem speaks of the host the constructor gave, if it gave one: a constructor that never
gives a host would meet it. The text here closes that. `Taken` writes out what a program must bring, in
the lengths of its storage, and names no function of the code and no definition of the proofs.

It is this implementation's own rule, the one `memory::row_fits` and `memory::buffers_fit` run and
`Tcp::new` documents, and not one from outside: a wrong rule there would be the same here.

To prove: `GivesHosts startTcp`.

RFC 9293 has no rule on this: what storage a host needs is for this implementation to say. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

section Text

variable {M Bf Rn Rw Ow : Type}

/-- A row the constructor takes: its buffers have any sizes, each its own, and none is longer than half of
`usize::MAX`. -/
structure RowTaken (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop where
  receive : ∃ b, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.recv_buffer.storage = ok b ∧
    b.length ≤ Usize.max / 2
  send : ∃ b, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok b ∧
    b.length ≤ Usize.max / 2

/-- What the constructor must take, and all it may take. -/
structure Taken (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) : Prop where
  /-- A place for each connection, and every place below the count holds a row that is taken. -/
  rows : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n ∧
    config.connections.val ≤ n.val ∧
    ∀ i : Usize, i.val < n.val →
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some row) ∧
        RowTaken mem row
  /-- A place for each reset owed, at least one, and at most half of `usize::MAX`. -/
  resets : ∃ o, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok o ∧
    config.resets.val ≤ o.length ∧ 0 < o.length ∧ o.length ≤ Usize.max / 2

end Text

/-- A constructor, on any storage. -/
abbrev Constructor := ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
  TcpInit M Bf Rn Rw Ow → Result (Option (Tcp M Bf Rn Rw Ow))

/-- `new` returns on every input, and gives a host exactly for what must be taken: the key, the cookie
key and the device's MTU decide nothing. -/
def GivesHosts (new : Constructor) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem) (c : TcpInit M Bf Rn Rw Ow),
    ∃ o, new mem c = ok o ∧ (o.isSome = true ↔ Taken mem c.config c.arenas)

end TcpLayerAcceptance
