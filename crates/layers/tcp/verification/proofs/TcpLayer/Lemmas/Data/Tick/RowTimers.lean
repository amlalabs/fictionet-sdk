import TcpLayer.Effect.Output.TickEmpty
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Data.Tick.PathRoom

/-! # What a row's timers leave alone

A segment's row runs its timers twice, once in the take (`TickRun`) and once in `arrive_row_with_mtu` (`rowTick`).
`ticked` and `row_ticked`: each time the timers close the row, or keep its state, its positions, its receive side and
what was agreed (`TimersKept`), and it can run its timers again (`Timed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv (RingWf)
open TcpLayerTickRowForTake (TickRun)
open TcpLayerTopDataGeneralRowWith (rowTick)

set_option autoImplicit false

namespace TcpLayerRowTimers

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lawful : PoolProofs.Lawful iR iM} {row next : conn.Conn B E} {now : U64}

/-- A row whose timers run: `output_tick_spec`'s premises. -/
structure Timed (lawful : PoolProofs.Lawful iR iM) (row : conn.Conn B E) : Prop where
  sent : row.incarnation.state ≠ .SynReceived
  send_ring : RingWf lawful row.send_buffer
  recv_ring : RingWf lawful row.recv_buffer
  mss : row.incarnation.congestion.mss.val ≤ 65535
  rtt_config : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded

/-- What the timers of a row that stays open leave alone. -/
structure TimersKept (row next : conn.Conn B E) : Prop where
  state : next.incarnation.state = row.incarnation.state
  iss : next.incarnation.send.iss = row.incarnation.send.iss
  una : next.incarnation.send.una = row.incarnation.send.una
  max : next.incarnation.send.max = row.incarnation.send.max
  recv : next.incarnation.recv = row.incarnation.recv
  recv_buffer : next.recv_buffer = row.recv_buffer
  early : next.early = row.early
  agreed : next.incarnation.agreed = row.incarnation.agreed
  path : TcpEffect.PathRoom row → TcpEffect.PathRoom next

private theorem timed (lwE : PoolProofs.Lawful eR eM) {at_ : U64} (ready : Timed lawful row)
    (run : output.Conn.tick iR iM eR eM { row with now := at_ } now = ok next) :
    next.incarnation.state = .Closed ∨ Timed lawful next ∧ TimersKept row next := by
  obtain ⟨_, again, send, recv, _, _, _, _, config, rtt, _, _, _, kept⟩ :=
    TcpLayerTopDataTick.output_tick_spec lawful lwE
      { row with now := at_ } now ready.sent ready.send_ring ready.recv_ring ready.mss ready.rtt_config ready.rtt
  obtain rfl := Library.ok_inj (run.symm.trans again)
  rcases kept with closed | ⟨state, iss, una, max, _, _, _, _, received, buffer, early, agreed, _, _, _, _, _, mss, _⟩
  · exact .inl closed
  · exact .inr ⟨⟨by rw [state]; exact ready.sent, send, recv, by rw [mss]; exact ready.mss, config, rtt⟩,
      ⟨state, iss, una, max, received, buffer, early, agreed, fun room => .of_tick run room⟩⟩

/-- The timers of the take. -/
theorem ticked (lwE : PoolProofs.Lawful eR eM) (ready : Timed lawful row) (run : TickRun iR iM eR eM row now next) :
    next.incarnation.state = .Closed ∨ Timed lawful next ∧ TimersKept row next := by
  unfold TickRun at run
  dsimp only at run
  split at run
  · exact timed lwE ready run
  · subst run
    exact .inr ⟨⟨ready.sent, ready.send_ring, ready.recv_ring, ready.mss, ready.rtt_config, ready.rtt⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩⟩

/-- The timers in the row's own arrival. -/
theorem row_ticked (lwE : PoolProofs.Lawful eR eM) (ready : Timed lawful row)
    (run : rowTick iR iM eR eM row now = ok next) :
    next.incarnation.state = .Closed ∨ Timed lawful next ∧ TimersKept row next := by
  unfold rowTick at run
  dsimp only at run
  split at run
  · exact timed lwE ready run
  · obtain rfl := Library.ok_inj run
    exact .inr ⟨⟨ready.sent, ready.send_ring, ready.recv_ring, ready.mss, ready.rtt_config, ready.rtt⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩⟩

/-- The timers of the take bring nothing to read, and leave the sockets of the row. -/
theorem ticked_leaves (run : TickRun iR iM eR eM row now next) : TcpEffect.TimersLeave row next := by
  unfold TickRun at run
  dsimp only at run
  split at run
  · have kept := TcpEffect.tick_leaves run
    exact kept
  · subst run
    exact ⟨id, rfl⟩

/-- The timers in the row's own arrival bring nothing to read either. -/
theorem row_ticked_empty (run : rowTick iR iM eR eM row now = ok next) : TcpEffect.StaysEmpty row next := by
  unfold rowTick at run
  dsimp only at run
  split at run
  · have kept := (TcpEffect.tick_leaves run).empty
    exact kept
  · obtain rfl := Library.ok_inj run
    exact id

/-- A segment's row runs its timers first, and last what it has waiting starts to wait. If the timers close it, the segment
changes nothing about it; if it still waits in SYN-SENT, a segment with ACK goes to `arrive_syn_sent`. -/
theorem ticks_first {key : Std.Array U8 32#usize} {micros : Std.U64} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg}
    {bytes : Slice U8} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {ce offers : Bool} {mtu : U32}
    {reply : arrive.Reply}
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded sg bytes net sp dp ce offers now mtu =
        ok (reply, next)) :
    ∃ ticked handled, rowTick iR iM eR eM row now = ok ticked ∧ next = TcpEffect.waitedRow handled ∧
      (ticked.incarnation.state = .Closed → handled = ticked) ∧
      (ticked.incarnation.state = .SynSent → arrive.has sg.flags arrive.ACK = ok true →
        arrive.Conn.arrive_syn_sent iR iM eR eM ticked decoded.options.mss decoded.options.window_scale
          decoded.options.sack_permitted sg bytes ticked.incarnation.agreed.receive_shift = ok (reply, handled)) := by
  obtain ⟨handled, run, waited⟩ :=
    TcpEffect.thenWaits_inv ((TcpEffect.arrive_row_with_mtu_eq ..).symm.trans run)
  rw [show (if now > row.now then ok now else ok row.now) =
      (ok (if now > row.now then now else row.now) : Result U64) by split <;> rfl, bind_ok,
    TcpLayerTier1.reached_eq_le_lt, bind_ok] at run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  refine ⟨ticked, handled, tick, waited, fun closed => ?_, fun opening ack => ?_⟩
  · rw [closed] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact (Library.ok_pair_inj run).2.symm
  · rw [opening] at run
    dsimp only at run
    rw [ack, TcpEffect.syn_unsent_eq] at run
    simpa [TcpLayerHas.has_eq] using run

end TcpLayerRowTimers
