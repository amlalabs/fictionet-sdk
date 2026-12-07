import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.SetRetransmit

/-! # TcpLayerTopDataGeneralGoReactCong: the congestion state through the steps of the ACK check -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

/-! ## The congestion state after the ACK check on the same-ACK slice -/

section AckCongestion

open TcpLayerArrive (bind_ok_inv ok_inj)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem refresh_cold_mask_cong {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : d.congestion = x.congestion := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]

/-- `handle_ece` (RFC 3168 section 6.1.2) keeps the cold send state and SND.MAX,
and leaves `round_end` as it was or at SND.MAX. -/
theorem handle_ece_round_cold {c d : conn.Conn B E} (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok d) :
    (d.congestion.round_end = c.congestion.round_end ∨ d.congestion.round_end = c.send.max) ∧
    d.send_cold = c.send_cold ∧ d.send.max = c.send.max := by
  obtain ⟨d', hd', hshape, -⟩ := TcpLayerTopDataCong.arrive_handle_ece_spec iR iM eR eM c hmss
  rw [hd'] at h
  obtain rfl := ok_inj h
  have hcold : d'.send_cold = c.send_cold ∧ d'.send.max = c.send.max := by
    rw [hshape]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hcold⟩
  unfold arrive.Conn.handle_ece at hd'
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at hd'
  split at hd'
  · rw [← ok_inj hd']; exact Or.inl rfl
  · obtain ⟨fl, -, hd'⟩ := bind_ok_inv hd'
    split at hd'
    · obtain ⟨i, -, hd'⟩ := bind_ok_inv hd'
      obtain ⟨at_, -, hd'⟩ := bind_ok_inv hd'
      obtain ⟨self1, h1, hd'⟩ := bind_ok_inv hd'
      have hmax1 : self1.send.max = c.send.max := by
        split at h1
        · have e := (TcpLayerArrive.set_retransmit_frame iR iM eR eM _ _ _ h1).2.2
          exact congrArg conn.Sending.max e
        · rw [← ok_inj h1]
      obtain ⟨⟨i1, cc⟩, -, hd'⟩ := bind_ok_inv hd'
      dsimp only at hd'
      rw [refresh_cold_mask_cong (iR := iR) (iM := iM) (eR := eR) (eM := eM) hd']
      exact Or.inr hmax1
    · obtain ⟨⟨i, i1, i2, i3, r, i4, i5, r1, cb⟩, hm, hd'⟩ := bind_ok_inv hd'
      have hr4 : i4 = c.congestion.round_end ∨ i4 = c.send.max := by
        split at hm
        · iterate 5 (obtain ⟨_, _, hm⟩ := bind_ok_inv hm)
          have e := ok_inj hm
          simp only [Prod.mk.injEq] at e
          exact Or.inr e.2.2.2.2.2.1.symm
        · obtain ⟨⟨c1, cb1⟩, hc1, hm⟩ := bind_ok_inv hm
          iterate 2 (obtain ⟨_, _, hm⟩ := bind_ok_inv hm)
          have e := ok_inj hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨c1', cb1', hrun, -, -, -, -, hround, -⟩ :=
            TcpLayerTopCloseArriveAckSpec.cubic_on_ece_total_spec c.congestion c.cc.cubic fl hmss
          rw [hrun] at hc1
          obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hc1)
          rw [← e.2.2.2.2.2.1, hround]
          exact Or.inl rfl
      dsimp only at hd'
      rw [refresh_cold_mask_cong (iR := iR) (iM := iM) (eR := eR) (eM := eM) hd']
      exact hr4

/-- For CUBIC, an ECE cut ends the epoch. Pacing at one segment keeps its
state and congestion window. -/
theorem handle_ece_epoch {c d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM c = ok d) :
    d.cc.cubic.epoch_active = false ∨
      (d.cc.cubic = c.cc.cubic ∧ (c.settings.algorithm = .Cubic → d.congestion.cwnd = c.congestion.cwnd)) := by
  unfold arrive.Conn.handle_ece at run
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at run
  split at run
  · rw [← ok_inj run]
    exact Or.inr ⟨rfl, fun _ => rfl⟩
  · obtain ⟨flight, _, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain ⟨paced, pacedRun, run⟩ := bind_ok_inv run
      have kept : paced.cc = c.cc ∧ paced.congestion = c.congestion := by
        split at pacedRun
        · rewrite [conn.Conn.set_retransmit_eq] at pacedRun
          obtain ⟨_, _, pacedRun⟩ := bind_ok_inv pacedRun
          rw [← ok_inj pacedRun]
          exact ⟨rfl, rfl⟩
        · rw [← ok_inj pacedRun]
          exact ⟨rfl, rfl⟩
      obtain ⟨⟨threshold, cc⟩, selected, run⟩ := bind_ok_inv run
      have heldCc : cc = paced.cc := by
        cases algorithm : c.settings.algorithm <;> rw [algorithm] at selected
        · iterate 3 (obtain ⟨_, _, selected⟩ := bind_ok_inv selected)
          exact (Prod.mk.inj (ok_inj selected)).2.symm
        · obtain ⟨⟨_, _⟩, _, selected⟩ := bind_ok_inv selected
          obtain ⟨_, _, selected⟩ := bind_ok_inv selected
          exact (Prod.mk.inj (ok_inj selected)).2.symm
      dsimp only at run
      obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ run
      refine Or.inr ⟨?_, ?_⟩
      · rw [shape]
        exact congrArg conn.Cc.cubic (heldCc.trans kept.1)
      · intro _
        rw [shape]
        change paced.congestion.cwnd = c.congestion.cwnd
        exact congrArg congestion.Congestion.cwnd kept.2
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _, cc⟩, selected, run⟩ := bind_ok_inv run
      dsimp only at run
      obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ run
      cases algorithm : c.settings.algorithm <;> rw [algorithm] at selected
      · iterate 5 (obtain ⟨_, _, selected⟩ := bind_ok_inv selected)
        have fields := ok_inj selected
        simp only [Prod.mk.injEq] at fields
        refine Or.inr ⟨?_, fun impossible => by cases impossible⟩
        rw [shape]
        show cc.cubic = c.cc.cubic
        rw [← fields.2.2.2.2.2.2.2.2.2]
      · obtain ⟨⟨reduced, cb⟩, cut, selected⟩ := bind_ok_inv selected
        obtain ⟨_, _, selected⟩ := bind_ok_inv selected
        obtain ⟨_, _, selected⟩ := bind_ok_inv selected
        have fields := ok_inj selected
        simp only [Prod.mk.injEq] at fields
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, stopped⟩ :=
          TcpLayerCubic.cubic_on_ece_rfc c.congestion reduced c.cc.cubic cb flight cut
        apply Or.inl
        rw [shape]
        show cc.cubic.epoch_active = false
        rw [← fields.2.2.2.2.2.2.2.2.2]
        exact stopped

/-- A duplicate ACK outside fast recovery either ends the epoch on loss or
keeps both the CUBIC state and congestion window. -/
theorem cubic_duplicate_ack_epoch {c d : congestion.Congestion} {cb db : congestion.Cubic}
    {flight una next : U64} {resend : conn.Resend}
    (run : congestion.cubic_duplicate_ack c cb flight una next = ok (d, db, resend))
    (notFast : c.recovery ≠ .Fast) :
    db.epoch_active = false ∨
      (db = cb ∧ d.cwnd = c.cwnd ∧ d.recovery = c.recovery) := by
  obtain ⟨entry, _, count, covered⟩ :=
    TcpLayerCubic.cubic_duplicate_ack_rfc c d cb db flight una next resend run
  by_cases third : c.duplicate_acks.val + 1 = 3
  · by_cases starts : c.recover.val < una.val - 1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, stopped⟩ := entry notFast third starts
      exact Or.inl stopped
    · obtain ⟨_, cwnd, _, recovery, _, epoch⟩ := covered notFast third starts
      exact Or.inr ⟨epoch, cwnd, recovery⟩
  · obtain ⟨_, cwnd, _, recovery, epoch⟩ := count notFast third
    exact Or.inr ⟨epoch, cwnd, recovery⟩

theorem update_window_scaled_cong_with_epoch {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem update_window_scaled_cong {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := update_window_scaled_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

theorem zwp_acked_cong_with_epoch {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem zwp_acked_cong {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := zwp_acked_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

theorem take_window_cong_with_epoch {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cong_with_epoch hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have a2 := zwp_acked_cong_with_epoch h
      exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.1.trans a1.2.2.1, a2.2.2.2.trans a1.2.2.2⟩
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

theorem take_window_cong {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := take_window_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

/-- `after_ack` returning `.Go` keeps the congestion state, the scoreboard and
the cold send fields in every state: it keeps the row, or moves FIN-WAIT-1 to
FIN-WAIT-2 (state, idle timers) or CLOSING to TIME-WAIT (state, timers); only
the LAST-ACK close (`.Drop`) rewrites more. -/
theorem after_ack_cong_with_epoch {x d : conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  obtain ⟨nextStep, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [h] at eqRun
  obtain ⟨hstep, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; exact ⟨rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        exact ⟨rfl, rfl, rfl, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact ⟨rfl, rfl, rfl, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · have hdrop := (lastAck isLastAck).1
          rw [← hstep] at hdrop
          cases hdrop
        · rw [(other isFinWait isClosing isLastAck).2]
          exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [(noFin acked).2]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem after_ack_cong {x d : conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := after_ack_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

/-- The row the duplicate stage leaves, before the SACK entry check, against
the row the ACK check started from: SND.UNA, SND.MAX, the settings and the
previous loss window kept, with congestion state `c3` and scoreboard
`sacked`. -/
def PreEntry (c r3 : conn.Conn B E) (c3 : congestion.Congestion) (sacked : assemble.Runs E) :
    Prop :=
  r3.send.una = c.send.una ∧ r3.send.max = c.send.max ∧ r3.settings = c.settings ∧
  r3.congestion = c3 ∧
  r3.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  r3.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧ r3.sacked = sacked ∧
  r3.send.iss = c.send.iss ∧ r3.send.fin = c.send.fin ∧
  r3.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment

end AckCongestion

end TcpLayerTopDataGeneralGoReactCong
