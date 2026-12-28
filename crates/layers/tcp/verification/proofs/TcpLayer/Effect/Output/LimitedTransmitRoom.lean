import FictionetLayerTcp.Groups.output_Conn_limited_transmit_room
import Library
import TcpLayer.Effect.Assemble.HolePipe
import TcpLayer.Effect.Assemble.Pipe
import TcpLayer.Effect.Assemble.RunsLostEdge
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.RunsPipe
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Sub0

/-! # `Conn::limited_transmit_room`, the one place proofs read it

Without SACK there is always room. With SACK, a whole segment must fit between the pipe, read with
HighRxt = SND.UNA, and the congestion window. `limited_transmit_room_effect` states both outcomes as
`LimitedTransmitRoomRun`. This is the only file that unfolds `output.Conn.limited_transmit_room`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `limited_transmit_room` answers. -/
inductive LimitedTransmitRoomRun (self : conn.Conn B E) : Bool → Prop
  | no_sack (off : self.incarnation.agreed.sack = .Off) : LimitedTransmitRoomRun self true
  | pipe {edge pipe room : U64}
      (on : self.incarnation.agreed.sack = .On)
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss = ok edge)
      (pipe_ok : assemble.Runs.pipe eR eM self.sacked self.incarnation.send.una self.incarnation.send.max edge
        self.incarnation.send.una = ok pipe)
      (room_ok : seq.sub0 self.incarnation.congestion.cwnd pipe = ok room) :
      LimitedTransmitRoomRun self (decide (room ≥ self.incarnation.congestion.mss))

/-- The room reads neither the clock nor the CUBIC state. -/
theorem LimitedTransmitRoomRun.at_clock {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {self : conn.Conn B E} {out : Bool}
    (run : LimitedTransmitRoomRun eR eM self out) (cc : conn.Cc) (now : U64) :
    LimitedTransmitRoomRun eR eM { self with incarnation.cc := cc, now := now } out := by
  cases run with
  | no_sack off => exact .no_sack off
  | pipe on edge pipe room => exact .pipe on edge pipe room

/-- The effect lemma of `limited_transmit_room`, the only proof that unfolds it. -/
theorem limited_transmit_room_effect (self : conn.Conn B E) (out : Bool) :
    output.Conn.limited_transmit_room iR iM eR eM self = ok out ↔ LimitedTransmitRoomRun eR eM self out := by
  unfold output.Conn.limited_transmit_room
  constructor
  · intro h
    cases sack : self.incarnation.agreed.sack <;>
      simp only [sack, bind_ok, ↓reduceIte, Bool.false_eq_true] at h
    · obtain rfl := Library.ok_inj h
      exact .no_sack sack
    · obtain ⟨_, edge, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, pipe, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, room, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h
      exact .pipe sack edge pipe room
  · intro run
    cases run with
    | no_sack off => simp only [off, bind_ok, ↓reduceIte]
    | pipe on edge pipe room => simp only [on, bind_ok, Bool.false_eq_true, ↓reduceIte, edge, pipe, room]

/-- With nothing SACKed and nothing outstanding, `limited_transmit_room` answers. -/
theorem limited_transmit_room_idle (self : conn.Conn B E) {runs : Slice assemble.Run}
    (read : eR.as_ref self.sacked.rows = ok runs) (empty : self.sacked.len = 0#usize)
    (idle : self.incarnation.send.max = self.incarnation.send.una) :
    ∃ room, output.Conn.limited_transmit_room iR iM eR eM self = ok room := by
  cases sack : self.incarnation.agreed.sack with
  | Off => exact ⟨_, (limited_transmit_room_effect iR iM eR eM self _).mpr (.no_sack sack)⟩
  | On =>
    have edge := (runs_lost_edge_effect eR eM self.sacked self.incarnation.congestion.mss 0#u64).mpr
      (.mk read ((lost_edge_effect _ _ _ _ _).mpr (.done (.none (by rw [empty]; decide)))))
    obtain ⟨low, lowRun, -⟩ := max64_exists self.incarnation.send.una 0#u64
    obtain ⟨live, liveRun, liveVal⟩ := sub0_exists self.incarnation.send.una low
    obtain ⟨high, highRun, highVal⟩ := min64_exists self.incarnation.send.una self.incarnation.send.una
    obtain ⟨again, againRun, againVal⟩ := sub0_exists high self.incarnation.send.una
    obtain ⟨tail, tailRun, tailVal⟩ := Library.ok_of_spec
      (U64.add_spec (x := live) (y := again) (by scalar_tac))
    obtain ⟨pipe, pipeRun, -⟩ := Library.ok_of_spec
      (U64.add_spec (x := 0#u64) (y := tail) (by scalar_tac))
    obtain ⟨room, roomRun, -⟩ := sub0_exists self.incarnation.congestion.cwnd pipe
    refine ⟨_, (limited_transmit_room_effect iR iM eR eM self _).mpr (.pipe sack edge ?_ roomRun)⟩
    rw [idle]
    exact (runs_pipe_effect eR eM _ _ _ _ _ _).mpr (.mk read ((pipe_effect _ _ _ _ _ _ _).mpr
      (.mk (.done (by rw [empty]; decide))
        ((hole_pipe_effect _ _ _ _ _).mpr (.mk lowRun liveRun highRun againRun tailRun)) pipeRun)))

end TcpEffect
