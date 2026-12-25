import FictionetLayerTcp
import Library
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Conn.RecvColdEmpty
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # `Conn::start_sending`, the one place proofs read it

`start_sending` readies a row's send side for a new connection. It seats the
ISN at zero (`seat_iss`), empties the SACK scoreboard, both queues and the
early-arrival runs, takes the receive window shift for the receive queue's
capacity (`shift_for`), starts a fresh RTT estimator, a congestion state
opened with the IPv4 default MSS, and clears every negotiated option, timer,
retransmission count and the cold state (the deferred bit of the cold mask
cleared). Then the idle timer is settled (`settle_idle`) and started
(`start_idle`) and the cold mask refreshed (`refresh_cold_mask`).

`start_sending_effect` states a run as `StartSendingRun`. It is the only
proof that unfolds `user.Conn.start_sending`. Read a run with
`cases (start_sending_effect …).mp h with | started seatIss … refreshColdMask => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `settle_idle` gets: the seated row with its scoreboard, queues and runs
cleared (`sacked`, `sendBuffer`, `recvBuffer`, `early`, `flight`), the receive shift
`shift`, the estimator `rtt` built from `seated.next_rtt_config`, the congestion
state `cg`, and every option, timer and count of the last connection cleared. -/
def initializedSendRow (seated : conn.Conn B E) (sacked : assemble.Runs E) (sendBuffer : ring.Ring B) (clearedFlight : flight.Flight E) (recvBuffer : ring.Ring B)
    (early : assemble.Runs E) (shift : U8)
    (rtt : fictionet_core.rtt.Tcp) (cg : congestion.Congestion) (cold : U8) : conn.Conn B E :=
  { seated with
    incarnation :=
      { seated.incarnation with
        ack_owed := false,
        cold_mask := cold,
        has_rx_ack_window := false,
        last_rx_ack_window := 0#u16,
        agreed :=
          { seated.incarnation.agreed with
            send_shift := 0#u8, receive_shift := shift, stamps := conn.Stamps.Off,
            scaling := conn.Scaling.Off, sack := conn.Sack.Off, ecn := conn.Ecn.Off },
        timers := conn.Timers.NONE,
        send := { seated.incarnation.send with
          window := 0#u64, max_window := 0#u64, taken := 0#u64, edge := seated.incarnation.send.una,
          fin := conn.Fin.None },
        recv := { seated.incarnation.recv with unacknowledged := 0#u8, fin := false },
        congestion := cg,
        rtt := rtt,
        min_rtt_sample := none,
        rtt_config := seated.next_rtt_config,
        isn := conn.Isn.Due,
        ended := none,
        soft_error := none,
        retrans :=
          { seated.incarnation.retrans with
            una_since := seated.now, retry_since := seated.now, probe_since := seq.FAR,
            retransmissions := 0#u8, r1_advised := false, probe_seen := false, probe_at := seq.FAR,
            negative_advice_owed := false },
        karn := { seated.incarnation.karn with active := false },
        ecn := { conn.EcnState.OFF with enabled := seated.settings.offer_ecn },
        send_cold := conn.SendCold.EMPTY,
        recv_cold := conn.RecvCold.EMPTY,
        cc := { cubic := congestion.Cubic.INITIAL } },
    sacked, flight := clearedFlight, send_buffer := sendBuffer, recv_buffer := recvBuffer, early }

/-- What a run of `start_sending` answered: the one outcome, with the calls it made. -/
inductive StartSendingRun (self : conn.Conn B E) : conn.Conn B E → Prop
  | started {seated : conn.Conn B E} {sacked early : assemble.Runs E} {sendBuffer recvBuffer : ring.Ring B}
      {clearedFlight : flight.Flight E} {cap : Usize} {shift : U8} {rtt : fictionet_core.rtt.Tcp}
      {cg : congestion.Congestion} {settled idled r : conn.Conn B E}
      (seatIss : user.Conn.seat_iss iR iM eR eM self 0#u32 = ok seated)
      (clearSacked : assemble.Runs.clear eR eM seated.sacked = ok sacked)
      (clearSend : ring.Ring.clear iR iM seated.send_buffer = ok sendBuffer)
      (clearFlight : flight.Flight.clear seated.flight = ok clearedFlight)
      (clearRecv : ring.Ring.clear iR iM seated.recv_buffer = ok recvBuffer)
      (clearEarly : assemble.Runs.clear eR eM seated.early = ok early)
      (capacity : ring.Ring.capacity iR iM recvBuffer = ok cap)
      (shiftFor : output.shift_for cap = ok shift)
      (rttNew : fictionet_core.rtt.Tcp.new seated.next_rtt_config = ok rtt)
      (congestionOpened : congestion.Congestion.opened conn.DEFAULT_MSS_V4
        seated.incarnation.send.iss congestion.Repair.Partial = ok cg)
      (settleIdle : alive.Conn.settle_idle iR iM eR eM
        (initializedSendRow seated sacked sendBuffer clearedFlight recvBuffer early shift rtt cg
          (seated.incarnation.cold_mask &&& (~~~ conn.COLD_DEFERRED))) = ok settled)
      (startIdle : alive.Conn.start_idle iR iM eR eM settled = ok idled)
      (refreshColdMask : conn.Conn.refresh_cold_mask iR iM eR eM idled = ok r) :
      StartSendingRun self r

theorem start_sending_eq (row : conn.Conn B E) :
    user.Conn.start_sending iR iM eR eM row =
      (do
        let seated ← user.Conn.seat_iss iR iM eR eM row 0#u32
        let sacked ← assemble.Runs.clear eR eM seated.sacked
        let sendBuffer ← ring.Ring.clear iR iM seated.send_buffer
        let clearedFlight ← flight.Flight.clear seated.flight
        let recvBuffer ← ring.Ring.clear iR iM seated.recv_buffer
        let early ← assemble.Runs.clear eR eM seated.early
        let cap ← ring.Ring.capacity iR iM recvBuffer
        let shift ← output.shift_for cap
        let rtt ← fictionet_core.rtt.Tcp.new seated.next_rtt_config
        let congestion ← congestion.Congestion.opened conn.DEFAULT_MSS_V4
          seated.incarnation.send.iss .Partial
        let keptMask ← lift (~~~ conn.COLD_DEFERRED)
        let cold ← lift (seated.incarnation.cold_mask &&& keptMask)
        let settled ← alive.Conn.settle_idle iR iM eR eM
          (initializedSendRow seated sacked sendBuffer clearedFlight recvBuffer early shift rtt congestion cold)
        let idled ← alive.Conn.start_idle iR iM eR eM settled
        conn.Conn.refresh_cold_mask iR iM eR eM idled) := by
  simp only [user.Conn.start_sending, initializedSendRow, lift, bind_ok]

theorem start_sending_to_run {self r : conn.Conn B E}
    (h : user.Conn.start_sending iR iM eR eM self = ok r) : StartSendingRun iR iM eR eM self r := by
  rw [start_sending_eq] at h
  simp only [lift, bind_ok] at h
  obtain ⟨seated, seatIss, h⟩ := bind_ok_inv h
  obtain ⟨sacked, clearSacked, h⟩ := bind_ok_inv h
  obtain ⟨sendBuffer, clearSend, h⟩ := bind_ok_inv h
  obtain ⟨clearedFlight, clearFlight, h⟩ := bind_ok_inv h
  obtain ⟨recvBuffer, clearRecv, h⟩ := bind_ok_inv h
  obtain ⟨early, clearEarly, h⟩ := bind_ok_inv h
  obtain ⟨cap, capacity, h⟩ := bind_ok_inv h
  obtain ⟨shift, shiftFor, h⟩ := bind_ok_inv h
  obtain ⟨rtt, rttNew, h⟩ := bind_ok_inv h
  obtain ⟨cg, congestionOpened, h⟩ := bind_ok_inv h
  obtain ⟨settled, settleIdle, h⟩ := bind_ok_inv h
  obtain ⟨idled, startIdle, h⟩ := bind_ok_inv h
  exact .started seatIss clearSacked clearSend clearFlight clearRecv clearEarly capacity shiftFor rttNew
    congestionOpened settleIdle startIdle h

theorem start_sending_of_run {self r : conn.Conn B E} (run : StartSendingRun iR iM eR eM self r) :
    user.Conn.start_sending iR iM eR eM self = ok r := by
  rw [start_sending_eq]
  match run with
  | .started (seatIss := seatIss) (clearSacked := clearSacked) (clearSend := clearSend)
      (clearFlight := clearFlight) (clearRecv := clearRecv) (clearEarly := clearEarly)
      (capacity := capacity) (shiftFor := shiftFor) (rttNew := rttNew)
      (congestionOpened := congestionOpened) (settleIdle := settleIdle)
      (startIdle := startIdle) (refreshColdMask := refreshColdMask) =>
    simp only [lift, bind_ok, seatIss, clearSacked, clearSend, clearFlight, clearRecv, clearEarly, capacity, shiftFor,
      rttNew, congestionOpened, settleIdle, startIdle, refreshColdMask]

/-- `start_sending`, stated once: a run answers `r` exactly when `StartSendingRun` says so. -/
theorem start_sending_effect (self r : conn.Conn B E) :
    user.Conn.start_sending iR iM eR eM self = ok r ↔ StartSendingRun iR iM eR eM self r :=
  ⟨start_sending_to_run iR iM eR eM, start_sending_of_run iR iM eR eM⟩

/-- A new incarnation starts without an invalid ACK timestamp. -/
theorem start_sending_invalid_ack_at {row row' : conn.Conn B E}
    (run : user.Conn.start_sending iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = seq.FAR := by
  match start_sending_to_run iR iM eR eM run with
  | .started (settleIdle := settle) (startIdle := idle) (refreshColdMask := refresh) .. =>
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    rw [mask] at refresh
    obtain rfl := Result.ok_injective refresh
    rw [start_idle_eq] at idle
    obtain rfl := Result.ok_injective idle
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Result.ok_injective settle
    change conn.RecvCold.EMPTY.invalid_ack_at = seq.FAR
    rw [conn.RecvCold.EMPTY_eq]

end TcpEffect
