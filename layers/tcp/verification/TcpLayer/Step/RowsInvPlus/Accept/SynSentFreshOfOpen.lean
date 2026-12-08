import TcpLayer.Effect.Arrive.ReopenFromTimeWait
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Row.Reads.Awaited.AwaitedOpenOfCrossing
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Accept.CrossingSynSentExtraOfFresh
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.EcnStateOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusAccept

/-- **The TIME-WAIT reopen.** The row `reopen_from_time_wait` makes has the two
unsent reads: `accept_syn`'s row with the saved timestamp offset, the active open
marker, the saved incarnation and a refreshed cold mask. -/
theorem reopen_unsent {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait bR bM eR eM c decoded seg ends now = ok c') :
    UnsentWnd c' ∧ UnsentCrossing c' := by
  rw [TcpEffect.reopen_from_time_wait_eq, TcpEffect.reopen_from_time_wait_with_mtu_eq] at run
  obtain ⟨fresh, -, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨row1, accepted, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨actual, ⟨selected, -⟩, edge, cold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec bR bM eR eM lw { c with incarnation := fresh, recovery_exit := none }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends now
  have selected' : user.Conn.accept_syn_with_mtu bR bM eR eM
      { c with incarnation := fresh, recovery_exit := none }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends now
      0#u32 = ok actual := selected
  rw [accepted] at selected'
  have same : row1 = actual := Result.ok_injective selected'
  rw [← same] at edge cold
  change row1.incarnation.send_cold = conn.SendCold.EMPTY at cold
  obtain ⟨mask, refreshed, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [refreshed] at run
  have final := Result.ok_injective run
  rw [← final]
  exact unsent_of_empty edge (by
    show row1.incarnation.send_cold.crossing = _
    rw [cold])

section ourSyn
variable {Bf Rn : Type}

/-- A log with no initial SYN of ours (OPEN's) has `OurSynIss` for any row. -/
theorem ourSynIss_of_noInitialSyn {row : conn.Conn Bf Rn} {p : List Event}
    (h : ∀ t ∈ txs p, t.seg.isInitialSyn = false) : OurSynIss row p := by
  intro ours found
  have hnone : (txs p).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro t ht
    simp [h t ht]
  rw [hnone] at found
  cases found

/-- `awaitedSyns_of_crossing` with its `OurSynIss` premise from the SYN-SENT row's
`SynSentFresh` (`our_syn`). -/
theorem awaitedSyns_of_crossing_fresh {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {sg : arrive.Seg}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hact : x.d.action = .process) (hinit : x.seg.isInitialSyn = true)
    (hseq : x.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hirs : after.incarnation.recv.irs.val = seq.CYCLE.val + sg.seq.val)
    (hiss : after.incarnation.send.iss = row.incarnation.send.iss)
    (hmax : after.incarnation.send.max = row.incarnation.send.max)
    (fresh : SynSentFresh row inc) : AwaitedSyns after inc' :=
  TcpLayerTopRowReadsAwaited.awaitedSyns_of_crossing hnp hproto hact hinit hseq hirs hiss hmax
    fresh.our_syn

/-- **`SynSentFresh` at OPEN** (`user.Conn.open_active`, RFC 9293 section 3.10.1): the
row OPEN leaves against its record's first log, whose protocol log is empty. The row
facts are what `open_active` sets (`TcpLayerTopHandshakeConnOps.open_active_full_spec`,
`open_active_ecn_spec`, `TcpLayerTopHandshakeOpen.open_active_extra_spec`, and the cold
send and receive fields `start_sending` clears). -/
theorem synSentFresh_of_open {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (proto : inc.proto = [])
    (ack : row.timers.ack = seq.FAR) (unacked : row.recv.unacknowledged = 0#u8)
    (urgent : row.recv_cold.urgent_signaled = false) (earlyFin : row.recv_cold.early_fin = seq.FAR)
    (tsBytes : row.send_cold.ts_bytes.val = 0) (tsAt : row.send_cold.ts_bytes_at = row.now)
    (prevLoss : row.send_cold.prev_loss_end = 0#u64) (ecnState : row.ecn = conn.EcnState.OFF)
    (stamps : row.agreed.stamps = .Off) (probeSince : row.retrans.probe_since = seq.FAR)
    (agreedEcn : row.agreed.ecn = .Off) (opened : row.opened = .Active)
    (recover : row.congestion.recover = row.send.iss) (unsent : row.send.max = row.send.iss)
    (recovery : row.congestion.recovery = .None)
    (tsOffer : row.send_cold.active_ts_offer = .Current)
    (credit : row.send_cold.limited_credit = 0#u8) :
    SynSentFresh row inc where
  ack_far := ack
  unacked_zero := unacked
  urgent_clear := urgent
  no_kept_fin := TcpLayerTopRowReads.noKeptFin_of_far earlyFin
  no_owed := by rw [proto]; rfl
  ts_bytes_small := by rw [tsBytes]; decide
  ts_bytes_at_le := Nat.le_of_eq (congrArg (fun x : U64 => x.val) tsAt)
  prev_loss_zero := prevLoss
  ece_clear := by rw [ecnState]; simp [conn.EcnState.OFF_eq]
  hold_clear := by rw [ecnState]; simp [conn.EcnState.OFF_eq]
  early_far := earlyFin
  bytes_zero := fun _ => by rw [proto]; rfl
  stamps_off := stamps
  probe_far := probeSince
  our_syn := ourSynIss_of_noInitialSyn (by rw [proto]; intro t ht; simp [txs] at ht)
  ecn_off := agreedEcn
  active := opened
  recover_iss := recover
  handoff_sent := fun hlt => by rw [unsent] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  not_fast := by rw [recovery]; exact fun e => nomatch e
  unsent_ts_offer := fun _ => tsOffer
  rewound_timeout := fun hlt => by rw [unsent] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  limited_credit_zero := credit

end ourSyn

end TcpLayerTopRowsInvPlusAccept

#print axioms TcpLayerTopRowsInvPlusAccept.reopen_unsent
#print axioms TcpLayerTopRowsInvPlusAccept.ourSynIss_of_noInitialSyn
#print axioms TcpLayerTopRowsInvPlusAccept.awaitedSyns_of_crossing_fresh
#print axioms TcpLayerTopRowsInvPlusAccept.synSentFresh_of_open
