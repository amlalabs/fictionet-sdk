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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Window
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckCong

open TcpLayerArrive (ok_inj)

section Ranges

/-! ## Sums and counts over a log with entries appended -/

theorem filter_length_range_add (n m : Nat) (F G : Nat → Bool)
    (hFG : ∀ k < n, F k = G k) (hz : ∀ k, n ≤ k → k < n + m → F k = false) :
    ((List.range (n + m)).filter F).length = ((List.range n).filter G).length := by
  rw [List.range_add, List.filter_append, List.length_append]
  have h2 : ((List.range m).map (n + ·)).filter F = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    rw [List.mem_range] at hj
    simp [hz (n + j) (by omega) (by omega)]
  rw [h2, List.length_nil, Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro k hk
  exact hFG k (List.mem_range.mp hk)

end Ranges

section AckCold

open TcpLayerArrive (bind_ok_inv)
open TcpLayerTopDataGeneralGoReactCong (DupQuiet duplicate_quiet)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem ColdKeep.of_rowFrame {c d : conn.Conn B E}
    (h : TcpLayerTopDataGeneralGoReactCong.RowFrame c d) : ColdKeep c d := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨h6, h7, h8, h9, h4, h5⟩

/-- `sack_recovery` changes only `sack_resent` and `room` of the cold send state. -/
theorem sack_recovery_cold {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : ColdKeep x d :=
  ColdKeep.of_rowFrame (TcpLayerTopDataGeneralGoReactCong.sack_recovery_congestion h).2.2.2.1

/-- `duplicate` on a row whose congestion state does not pass `DupFirstGuard`
keeps the cold send fields `cong_sync` reads apart from the round count (no
fast retransmit, so no new loss episode budget). -/
theorem duplicate_quiet_cold {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (hguard : c.has_rx_ack_window = true → c.last_rx_ack_window = window →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) : ColdKeep c d := by
  by_cases hw : c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window
  · exact ColdKeep.of_rowFrame
      (TcpLayerTopDataGeneralGoReactCong.duplicate_quiet_same_window hmss hw.1 hw.2
        (hguard hw.1 hw.2) h).2.2.1
  · have moved : c.incarnation.has_rx_ack_window = false ∨
        c.incarnation.last_rx_ack_window ≠ window := by
      cases hh : c.incarnation.has_rx_ack_window
      · exact Or.inl rfl
      · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
    exact ColdKeep.of_rowFrame
      (TcpLayerTopDataGeneralGoReactCong.duplicate_window_changed_frame moved h).2.2.2.2.1

private theorem update_window_scaled_cold {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  rw [TcpEffect.update_window_scaled_eq] at h
  rw [← ok_inj h, TcpEffect.updateWindowScaled_frame x p a w]
  exact ⟨rfl, rfl⟩

private theorem zwp_acked_cold {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl⟩

private theorem take_window_cold {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  cases (TcpEffect.take_window_effect iR iM eR eM x p u a w d).mp h with
  | matched update_ok _ _ => exact update_window_scaled_cold update_ok
  | shrunk_zero update_ok _ _ _ zwp_ok =>
    obtain ⟨a1, a2⟩ := update_window_scaled_cold update_ok
    obtain ⟨b1, b2⟩ := zwp_acked_cold zwp_ok
    exact ⟨b1.trans a1, b2.trans a2⟩
  | shrunk_nonzero update_ok _ _ _ _ =>
    obtain ⟨a1, a2⟩ := update_window_scaled_cold update_ok
    exact ⟨a1, a2⟩

private theorem after_ack_cold {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d = x := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    exact (other (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

end AckCold

section ThirdField

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

variable {M : Type}

theorem inRecovery_snoc_lossDetected (a : Agreed) (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    inRecovery a (tr ++ [.lossDetected t y]) = inRecovery a tr := by
  unfold inRecovery
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

end ThirdField
end TcpLayerTopDataGeneralGoSameAckCong
