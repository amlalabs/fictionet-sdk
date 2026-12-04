import FictionetLayerTcp
import Pool
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin

/-! # TcpLayerTopDataRunsMem: what `hold_early` leaves

`arrive_hold_early_bytes_spec_Post` is the conclusion of
`arrive_hold_early_bytes_spec` about the row `hold_early` returns, so each case of
that proof states it once. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace TcpLayerTopDataRunsMem

open TcpLayerSackInv (boardOf RunsInv)

/-- The row `c'` that `hold_early` returns from `c`: only the ACK flag, the cold
mask, the early-run bookkeeping, the ring and the runs change; the kept FIN is
kept or dropped, its backing run keeps its octets while it stays, the ring keeps
its shape and its octets, the runs keep their invariant, and every octet the runs
hold is one they held before or one of the stored text at its sequence number. -/
def arrive_hold_early_bytes_spec_Post {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat) : Prop :=
  c' = { c with
    incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
    incarnation.recv_cold := { c.recv_cold with
      early_last := c'.recv_cold.early_last
      sack_recent := c'.recv_cold.sack_recent
      sack_recent_len := c'.recv_cold.sack_recent_len
      early_fin := c'.recv_cold.early_fin },
    recv_buffer := c'.recv_buffer, early := c'.early } ∧
  (c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR) ∧
  (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
    c'.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
      inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p) ∧
  RingWf lwB c'.recv_buffer ∧
  (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  c'.recv_buffer.start = c.recv_buffer.start ∧
  c'.recv_buffer.len = c.recv_buffer.len ∧
  ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
  RunsInv lwE c'.early lo hi ∧
  (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
  (let b0 := boardOf (lwE.view c.early.rows) c.early.len
   let b1 := boardOf (lwE.view c'.early.rows) c'.early.len
   let cnt := min text.val (c.recv.edge.val - position.val)
   (∀ p, inBoard b1 p → inBoard b0 p ∨ (position.val ≤ p ∧ p < position.val + cnt ∧
     (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val))) ∧
   (∀ p, inBoard b1 p →
     let k := c.recv_buffer.len.val + (p - c.recv.next.val)
     ringByteAt lwB c'.recv_buffer k =
       if inBoard b0 p then ringByteAt lwB c.recv_buffer k
       else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val))

end TcpLayerTopDataRunsMem
