import TcpWork.Calls.TcpGrowSent
import TcpWork.Calls.TcpWriteChosen
import TcpWork.Keeps.ChosenPackets
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_emit

/-! # Work of the layer's `emit`

The call, `Tcp.write_chosen`, and `Tcp.grow_sent` on a row that the segment gave at most six groups more. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit.work {M Buffer Runs Rows Owed : Type}
    (mem : memory.Memory M Buffer Runs Rows Owed)
    (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (self : Tcp M Buffer Runs Rows Owed) {F R E O : Nat}
    (hF : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.flight.len.val ≤ F)
    (hR : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.sacked.len.val ≤ R)
    (hE : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.early.len.val ≤ E)
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) (out : Slice Std.U8) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem self now out)
      (20041 + Tcp.step_clock.cost + 6 * O + ring.Ring.run_at.cost + flight.Flight.is_short.cost +
        ring.Ring.capacity.cost + flight.flight_runs_for.cost + flight.Flight.more_runs.cost +
        49 * F + 5 * R + 8 * E + 100 * out.length) := by
  unfold Counted.Bounded
  intro r c h
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit at h
  obtain ⟨_, _, _, tick, h, _⟩ := Counted.run_bind_inv_explicit h
  dsimp only at h
  obtain ⟨⟨written, _⟩, _, _, wrote, h, _⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, grew, h, _⟩ := Counted.run_bind_inv_explicit h
  have := Counted.Bounded.tick.run_le tick
  have := (Tcp.write_chosen.work mem laws.rows self hF hR hE hO now out).run_le wrote
  have packets := write_chosen_packets laws.rows hF ((Tcp.write_chosen.erase mem self now out _).mpr ⟨_, wrote⟩)
  have := (Tcp.grow_sent.work laws packets self.prepared).run_le grew
  have := (Counted.run_pure_value_ok h).2
  omega

end fictionet_layer_tcp.Counted
