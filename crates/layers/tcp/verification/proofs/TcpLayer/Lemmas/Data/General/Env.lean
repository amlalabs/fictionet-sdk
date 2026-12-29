import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The classifier's facts from the invariant (`TcpLayerTopDataGeneralEnv`)

`openEnv_of_slot`: a row in ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
CLOSING or LAST-ACK in a slot of a host meeting `RowsInv`, whose record's last
log `inc` it matches (`RowMatchesInc`), meets `OpenEnv` for that log, given the
facts that come from the log's endpoint trace rather than from the row
(`EnvTrace`: Timestamps settled at the handshake, the window-scale shift in
force, the announced windows, the last-record time, SND.NXT past the ISS).

`OpenEnv.stepped`: the row with its clock moved forward meets it too.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralEnv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The facts of the log of an open row that its endpoint trace gives. -/
structure EnvTrace {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful iR iM) (row : conn.Conn B E) (a : Agreed) (p : List Event) : Prop where
  ts_now : tsOkNow a p = rxTsOn row
  lr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs
  in_window : ∀ s, InWindowOkFlags true true { rcvNxt := rxRcvNxt row, rcvWnd := rxRcvWnd row, sentAcks := sentAcks a p }
    s (rxInWin row s)
  eff_wnd : ∀ x : Rx, x.d.rcvNxt = rxRcvNxt row → x.d.rcvWnd = rxRcvWnd row →
    effectiveRcvWnd a p x = rxRcvWnd row
  rcv_shift : rcvShiftNow a p = row.agreed.receive_shift.val
  iss_lt_max : row.send.iss.val < row.send.max.val
  /-- The log counts SND.UNA - ISS - 1 octets acknowledged after our SYN, none before the SYN is. -/
  acked : ackedStreamOffset a p = row.send.una.val - (row.send.iss.val + 1)

private theorem phase_sync_of {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck) :
    rowPhase row = .synchronized := by
  unfold rowPhase
  rcases hst with h | h | h | h | h | h <;> rw [h]

private theorem four_of {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck) :
    HasFourTuple row.state ∧ row.state ≠ .SynSent ∧ row.state ≠ .TimeWait := by
  rcases hst with h | h | h | h | h | h <;> rw [h] <;>
    exact ⟨trivial, (by intro hh; cases hh), (by intro hh; cases hh)⟩

private theorem stamps_on_of {Bf Rn : Type} {row : conn.Conn Bf Rn} (h : rxTsOn row = true) :
    row.agreed.stamps = .On := by
  unfold rxTsOn at h
  cases hs : row.agreed.stamps
  · rw [hs] at h; cases h
  · rfl

theorem peerSyn_of_sync (a : Agreed) (p : List Event) (h : phase a p = .synchronized) :
    (peerSyn p).isSome = true := by
  unfold phase at h
  cases hps : (peerSyn p).isSome
  · have he : established a p = false := by unfold established; rw [hps]; rfl
    rw [he, hps] at h
    simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h
  · rfl

variable {M Bf Rn Rw Ow : Type}

theorem openEnv_of_slot
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s i row)
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (htr : EnvTrace (bufLaw laws) row inc.agreed inc.proto)
    (hfar : row.now.val < seq.FAR.val) (late : row.retrans.probe_owed = .Owed → 0 < row.now.val) :
    ∃ rs, OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) row inc.agreed inc.proto rs := by
  obtain ⟨hft, hnss, hntw⟩ := four_of hst
  have hwf := hRows.slot_wf i row hslot
  have hsend_wf := hwf.send_ring
  have hsack := hwf.sack_board
  have hchal := hwf.challenge_le
  have hY := hwf.connected
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, hflight, -, hmaxw, hsh, -,
    hirs_lo, hirs_nxt, hnxt_edge, hW_le, hW_sh, hedge_lim, hrtt_v, hrtt_b, -, -, -, -, -, -, -,
    hcong, -⟩ := hY hft
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; exact phase_sync_of hst
  have htw : timeWait inc.agreed inc.proto = false := by
    have := (hm.state_sync hft).1
    rw [this]
    rcases hst with h | h | h | h | h | h <;> rw [h]
  obtain ⟨rs, hrs, hrs_nxt, -, -, -, -, -, -⟩ := hm.rcv_sync hft hnss
  obtain ⟨hs_iss, hs_una, hs_nxt, hs_acked, hs_mw, -⟩ := hm.snd_sync hft htr.iss_lt_max
  obtain ⟨-, hrcv_sh, -, -, hpaws, -⟩ := hm.agreed_sync hft hnss
  have hts_some : rxTsOn row = true → (tsState inc.agreed inc.proto).isSome = true := by
    intro hon
    have hon' : row.agreed.stamps = .On := stamps_on_of hon
    exact (hm.ts_sync hft hon').1 hnss
  have hts_sync : rxTsOn row = true → ∀ tc, tsState inc.agreed inc.proto = some tc → TsSync row tc := by
    intro hon tc htc
    have hon' : row.agreed.stamps = .On := stamps_on_of hon
    obtain ⟨h1, h2, h3, h4, -, -⟩ := (hm.ts_sync hft hon').2.2.2.2.2.2 tc htc
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨rs, ?_⟩
  exact
    { state := hst
      next_lo := by omega
      next_lim := by omega
      wnd_le := hW_le
      cold := hRows.cold_mask_sound i row hslot
      send_buf := hsend_wf
      sacked := hsack
      iss_lo := hiss_lo
      iss_le_una := hiss_una
      una_le_max := by omega
      una_le_next := huna_nxt
      next_le_max := hnxt_max
      max_lim := hmax_lim
      flight_le := span_of_room hflight
      max_window_le := hmaxw
      send_shift := hsh
      cong := hcong
      rtt_valid := hrtt_v
      rtt_bounded := hrtt_b
      challenge_le := hchal
      phase := hph
      time_wait := htw
      peer_syn := peerSyn_of_sync _ _ hph
      paws := hpaws
      ts_now := htr.ts_now
      ts_some := hts_some
      ts_sync := hts_sync
      lr_le := htr.lr_le
      rcv := hrs
      rcv_next := hrs_nxt
      in_window := htr.in_window
      eff_wnd := htr.eff_wnd
      wnd_bound := by
        rw [htr.rcv_shift]
        unfold rxRcvWnd
        have : 65535 * 2 ^ row.agreed.receive_shift.val < 65536 * 2 ^ row.agreed.receive_shift.val :=
          Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
        omega
      snd_una := hs_una
      snd_nxt := hs_nxt
      snd_max_wnd := hs_mw
      syn_acked := hs_acked
      acked := htr.acked
      our_syns := by
        cases hnil : ourSyns inc.proto with
        | nil =>
          have h0 := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
          rw [hs_iss] at h0; cases h0
        | cons _ _ => rfl
      invalid_ack_sync := hm.invalid_ack_sync hft
      clock_far := hfar
      probe_late := late }

end TcpLayerTopDataGeneralEnv
