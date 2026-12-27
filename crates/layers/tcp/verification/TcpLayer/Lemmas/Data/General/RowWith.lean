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
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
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

/-- `arrive_row_with_mtu` at any device MTU on a row whose tick leaves it in a
state `arrive_open_with` takes: the MTU is read only in LISTEN. -/
theorem arrive_row_with_mtu_open_spec (row row1 : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (mtu : U32)
    (htick : rowTick bR bM eR eM row now = ok row1)
    (hst : OpenWithState row1.incarnation.state) :
    arrive_row_with_mtu bR bM eR eM row key micros decoded seg bytes net sp dp ce twOffers now mtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_open_with bR bM eR eM row1 decoded seg bytes ce twOffers) := by
  rw [TcpEffect.arrive_row_with_mtu_eq]
  have hi : (if now > row.now then ok now else ok row.now) =
      (ok (if now > row.now then now else row.now) : Result U64) := by
    by_cases h : now > row.now <;> simp only [h, ↓reduceIte]
  rw [hi, bind_ok, TcpLayerTier1.reached_eq_le_lt, bind_ok]
  unfold rowTick at htick
  dsimp only at htick
  rw [htick, bind_ok]
  rcases hst with h | h | h | h | h | h | h <;> rw [h]

/-- `arrive_row_with_mtu_open_spec` at MTU 0. -/
theorem arrive_row_with_open_spec (row row1 : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (htick : rowTick bR bM eR eM row now = ok row1)
    (hst : OpenWithState row1.incarnation.state) :
    arrive_row_with bR bM eR eM row key micros decoded seg bytes net sp dp ce twOffers now =
      TcpEffect.thenWaits (arrive.Conn.arrive_open_with bR bM eR eM row1 decoded seg bytes ce twOffers) :=
  arrive_row_with_mtu_open_spec bR bM eR eM row row1 key decoded seg bytes net sp dp ce twOffers now
    0#u32 htick hst

theorem arrive_open_with_open_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) (hne : c.incarnation.state ≠ .TimeWait)
    (inactive : c.incarnation.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited) :
    arrive.Conn.arrive_open_with bR bM eR eM c decoded seg bytes ce twOffers =
      if ((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((seg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false)) then
        arrive.Conn.arrive_open_general_with bR bM eR eM c seg bytes
          decoded.options.sack decoded.options.sack_len ce
      else arrive.Conn.arrive_open bR bM eR eM c seg bytes := by
  have quiet : (match c.incarnation.state, c.incarnation.send_cold.crossing with
      | .SynReceived, .Awaited => true
      | _, _ => false) = false := by
    rcases inactive with state | crossing
    · cases current : c.incarnation.state <;> first | rfl | exact (state current).elim
    · cases tag : c.incarnation.send_cold.crossing
      case Awaited => exact (crossing tag).elim
      all_goals cases c.incarnation.state <;> rfl
  have fresh := TcpLayerTopDataArriveAck.arrive_time_wait_syn_freshness_ne bR bM eR eM c seg twOffers hne
  have crossed : arrive.Conn.crossing_awaited bR bM eR eM c = ok false :=
    (TcpEffect.crossing_awaited_read bR bM eR eM c).trans (congrArg ok quiet)
  rw [TcpEffect.arrive_open_with_open_eq bR bM eR eM c decoded seg bytes ce twOffers fresh rfl crossed]
  have options :
      TcpEffect.withOptions c decoded seg ce =
        (((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
            decide (decoded.options.sack_len > 0#u8) &&
            ((seg.flags &&& arrive.ACK) != 0#u8)) ||
          (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))) := by
    cases sack : c.incarnation.agreed.sack <;> cases ecn : c.incarnation.agreed.ecn <;>
      simp only [TcpEffect.withOptions, TcpEffect.openWithSackOn, TcpEffect.openWithEcnOn, sack, ecn]
  simp only [options, Bool.false_eq_true, ↓reduceIte]
  refine (congrArg (fun k => Std.bind _ k) (funext fun pair => ?_)).trans (Std.bind_pure _)
  cases pair
  rfl


end TcpLayerTopDataGeneralRowWith
