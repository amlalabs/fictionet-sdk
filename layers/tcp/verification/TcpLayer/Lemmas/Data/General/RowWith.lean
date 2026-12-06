import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Reached

/-! # `arrive_row_with` on a synchronized row (`TcpLayerTopDataGeneralRowWith`)

Spec lemmas, each the only place its function's body is unfolded:

* `arrive_row_with_open_spec`: `arrive_row_with` steps the row's clock to
  `now`, ticks it when a timer is due (`row1`), and when `row1` is in
  SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or
  LAST-ACK it runs `arrive_open_with` on `row1`.
* `arrive_open_with_open_spec`: on a row that is not in TIME-WAIT,
  `arrive_open_with` never reopens; it runs `arrive_open_general_with` when
  SACK is on and the segment carries SACK blocks and <ACK>, or when the IP
  header carried CE and ECN is on, and `arrive_open` otherwise.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralRowWith

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `arrive_row_with` works on: its clock stepped to `now`, ticked
when a timer is due. -/
def rowTick (row : conn.Conn B E) (now : U64) : Result (conn.Conn B E) :=
  let i := if now > row.now then now else row.now
  if ((row.incarnation.timers.wake <= now) && (row.incarnation.timers.wake < seq.FAR)) = true then
    output.Conn.tick bR bM eR eM { row with now := i } now
  else ok { row with now := i }

/-- A state in which `arrive_row_with` hands the segment to `arrive_open_with`. -/
def OpenWithState (st : conn.State) : Prop :=
  st = .SynReceived ∨ st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨
    st = .CloseWait ∨ st = .Closing ∨ st = .LastAck

theorem arrive_row_with_open_spec (row row1 : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (ends : conn.Ends)
    (htick : rowTick bR bM eR eM row now = ok row1)
    (hst : OpenWithState row1.incarnation.state)
    (hends : ends_of net sp dp = ok ends) :
    arrive_row_with bR bM eR eM row key decoded seg bytes net sp dp ce now =
      arrive.Conn.arrive_open_with bR bM eR eM row1 decoded seg bytes ends ce now := by
  unfold arrive_row_with
  have hi : (if now > row.now then ok now else ok row.now) =
      (ok (if now > row.now then now else row.now) : Result U64) := by
    by_cases h : now > row.now <;> simp only [h, ↓reduceIte]
  rw [hi, bind_ok, TcpLayerTier1.reached_eq_le_lt, bind_ok]
  unfold rowTick at htick
  dsimp only at htick
  rw [htick, bind_ok]
  rcases hst with h | h | h | h | h | h | h <;> simp only [h, hends, bind_ok]

/-- The native row arrival uses the state left by the timer check. A row
closed by the check has only the closed-port response. A listener goes to
the listener handler, and TIME-WAIT keeps its separate saturated deadline
check before the ordinary receive route. -/
theorem arrive_row_with_timer_return_spec (row ready : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (ends : conn.Ends)
    (tick : rowTick bR bM eR eM row now = ok ready)
    (endpoints : ends_of net sp dp = ok ends) :
    let run := arrive_row_with bR bM eR eM row key decoded seg bytes net sp dp ce now
    (ready.incarnation.state = .Closed → run = (do let reply ← arrive.reset_for seg; ok (reply, ready))) ∧
    (ready.incarnation.state = .Listen → run = listen bR bM eR eM ready key
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends now) ∧
    (ready.incarnation.state = .TimeWait → run =
      if (now = seq.FAR) && ready.incarnation.tw_at_far then
        (do let expired ← output.Conn.tick bR bM eR eM ready now
            let reply ← arrive.reset_for seg
            ok (reply, expired))
      else arrive.Conn.arrive_open_with bR bM eR eM ready decoded seg bytes ends ce now) := by
  dsimp only
  unfold arrive_row_with
  have clock : (if now > row.now then ok now else ok row.now) =
      (ok (if now > row.now then now else row.now) : Result U64) := by
    split <;> rfl
  rw [clock, bind_ok, TcpLayerTier1.reached_eq_le_lt, bind_ok]
  unfold rowTick at tick
  dsimp only at tick
  rw [tick, bind_ok]
  exact ⟨fun state => by rw [state],
    fun state => by simp only [state, endpoints, bind_ok],
    fun state => by simp only [state, endpoints, bind_ok]⟩

#print axioms arrive_row_with_timer_return_spec

/-- The post-receive option application is armed only for a row awaiting a crossed SYN,ACK. -/
theorem crossing_awaited_read (c : conn.Conn B E) :
    arrive.Conn.crossing_awaited bR bM eR eM c =
      ok (match c.incarnation.state, c.incarnation.send_cold.crossing with
        | .SynReceived, .Awaited => true
        | _, _ => false) := by
  unfold arrive.Conn.crossing_awaited
  cases state : c.incarnation.state <;> cases cross : c.incarnation.send_cold.crossing <;>
    simp [state, cross]

private theorem restore_arrive_pair_order (run : Result (arrive.Reply × conn.Conn B E)) :
    (do
      let (row, reply) ← (do let (reply, row) ← run; ok (row, reply))
      ok (reply, row)) = run := by
  rw [Std.bind_assoc]
  calc
    _ = Std.bind run Result.ok := by
      congr 1
      funext value
      cases value
      simp only [bind_ok, uncurry_apply_pair]
    _ = run := Std.bind_pure run

theorem arrive_open_with_open_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64) (hne : c.incarnation.state ≠ .TimeWait)
    (inactive : c.incarnation.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited) :
    arrive.Conn.arrive_open_with bR bM eR eM c decoded seg bytes ends ce now =
      if ((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((seg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false)) then
        arrive.Conn.arrive_open_general_with bR bM eR eM c seg bytes
          decoded.options.sack decoded.options.sack_len ce
      else arrive.Conn.arrive_open bR bM eR eM c seg bytes := by
  unfold arrive.Conn.arrive_open_with
  rw [TcpLayerTopDataArriveAck.arrive_time_wait_syn_freshness_ne bR bM eR eM c seg hne, bind_ok]
  have quiet : (match c.incarnation.state, c.incarnation.send_cold.crossing with
      | .SynReceived, .Awaited => true
      | _, _ => false) = false := by
    rcases inactive with state | crossing
    · cases current : c.incarnation.state <;> first | rfl | exact (state current).elim
    · cases tag : c.incarnation.send_cold.crossing
      case Awaited => exact (crossing tag).elim
      all_goals cases c.incarnation.state <;> rfl
  simp only [crossing_awaited_read, quiet,
    TcpLayerHas.has_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
  have heta : ∀ (s : conn.Sack) (e : conn.Ecn), s = c.incarnation.agreed.sack →
      e = c.incarnation.agreed.ecn →
      ({ c with incarnation := { c.incarnation with
          agreed := { c.incarnation.agreed with sack := s, ecn := e } } } : conn.Conn B E) = c := by
    intro s e hs he; subst hs; subst he; rfl
  cases he : c.incarnation.agreed.ecn <;> cases hsk : c.incarnation.agreed.sack <;>
    simp only [bind_ok, uncurry_apply_pair, heta _ _ hsk.symm he.symm] <;>
    split <;> exact restore_arrive_pair_order _

end TcpLayerTopDataGeneralRowWith
