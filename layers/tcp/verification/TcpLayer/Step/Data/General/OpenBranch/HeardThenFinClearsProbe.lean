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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopDataGeneralOpenBranch

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg)

set_option hygiene false in
local macro "aogw_prefix" : tactic => `(tactic| (
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr, hunsent] at h
  simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW))

set_option hygiene false in
local macro "aogw_to_ack" : tactic => `(tactic| (
  aogw_prefix
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  obtain ⟨hsyn, rfl⟩ := hpost
  rw [ite_f hcond, ite_f hsyn] at h))

/-- A synchronized receive clears a pending keepalive. When idle timers are
off, the row already has no pending keepalive. -/
theorem heard_keep_alive_owed_no {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c next : conn.Conn B E) (now : U64)
    (idleOff : c.incarnation.idle = .Off → c.incarnation.keep_alive_owed = .No)
    (run : alive.Conn.heard iR iM eR eM c now = ok next) :
    next.incarnation.keep_alive_owed = .No := by
  obtain ⟨actual, executed, off, on⟩ :=
    TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM c now
  rw [run] at executed
  obtain rfl := ok_inj executed
  cases mode : c.incarnation.idle with
  | Off => rw [off mode]; exact idleOff mode
  | On =>
    obtain ⟨_, shape, _⟩ := on mode
    rw [shape]

/-- The native FIN step keeps the keepalive state after the peer is heard,
including entries from FIN-WAIT and duplicate FINs in TIME-WAIT. -/
theorem arrive_fin_keeps_keep_alive_owed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c next : conn.Conn B E) (bounded : c.incarnation.recv.next.val < seq.LIMIT.val)
    (state : c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2 ∨
      c.incarnation.state = .TimeWait)
    (run : arrive.Conn.arrive_fin iR iM eR eM c = ok next) :
    next.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by
  obtain ⟨actual, executed, duplicate, fresh⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
  rw [run] at executed
  obtain rfl := ok_inj executed
  cases already : c.incarnation.recv.fin with
  | true =>
    obtain ⟨restart, unchanged⟩ := duplicate already
    by_cases tw : c.incarnation.state = .TimeWait
    · obtain ⟨_, shape, _⟩ := restart tw
      rw [shape]
    · rw [unchanged tw]
  | false =>
    obtain ⟨_, _, _, _, _, _, finWait1, finWait2, stillWait⟩ := fresh already
    rcases state with wait1 | wait2 | tw
    · obtain ⟨unsent, sent⟩ := finWait1 wait1
      have stays (offKeep : c.incarnation.idle = .Off → next.incarnation.keep_alive_owed =
          c.incarnation.keep_alive_owed)
          (onKeep : c.incarnation.idle = .On → next.incarnation.keep_alive_owed =
          c.incarnation.keep_alive_owed) :
          next.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by
        cases mode : c.incarnation.idle with
        | Off => exact offKeep mode
        | On => exact onKeep mode
      cases fin : c.incarnation.send.fin with
      | None | Queued =>
        obtain ⟨off, on⟩ := unsent (by simp [fin])
        apply stays
        · intro mode
          rw [off mode]
        · intro mode
          obtain ⟨_, _, shape, _⟩ := on mode
          rw [shape]
      | Sent at_ =>
        obtain ⟨entered, stillClosing⟩ := sent at_ fin
        by_cases acked : c.incarnation.send.una.val > at_.val
        · obtain ⟨_, shape, _⟩ := entered acked
          rw [shape]
        · obtain ⟨off, on⟩ := stillClosing acked
          apply stays
          · intro mode
            rw [off mode]
          · intro mode
            obtain ⟨_, _, shape, _⟩ := on mode
            rw [shape]
    · obtain ⟨_, shape, _⟩ := finWait2 wait2
      rw [shape]
    · rw [stillWait (Or.inr (Or.inr (Or.inr tw)))]

/-- The ACK that enters TIME-WAIT from CLOSING is followed by `heard`. -/
theorem heard_after_closing_ack_clears_probe {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c waiting next : conn.Conn B E) (now : U64)
    (closing : c.incarnation.state = .Closing)
    (acked : ∃ at_ : U64, c.incarnation.send.fin = .Sent at_ ∧ at_.val < c.incarnation.send.una.val)
    (idleOff : c.incarnation.idle = .Off → c.incarnation.keep_alive_owed = .No)
    (afterAck : arrive.Conn.after_ack iR iM eR eM c = ok (.Go, waiting))
    (heard : alive.Conn.heard iR iM eR eM waiting now = ok next) :
    next.incarnation.keep_alive_owed = .No := by
  obtain ⟨step, actual, run, _, finCases⟩ :=
    TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM c
  rw [afterAck] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
  obtain ⟨at_, fin, acknowledged⟩ := acked
  obtain ⟨_, timers, shape, _⟩ := (finCases (by rw [fin]; exact acknowledged)).2.1 closing
  apply heard_keep_alive_owed_no iR iM eR eM waiting next now _ heard
  intro off
  rw [shape] at off ⊢
  exact idleOff off

/-- The FIN that enters TIME-WAIT keeps the probe state cleared by `heard`. -/
theorem heard_then_fin_clears_probe {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c heardRow finInput next : conn.Conn B E) (now : U64)
    (idleOff : c.incarnation.idle = .Off → c.incarnation.keep_alive_owed = .No)
    (heard : alive.Conn.heard iR iM eR eM c now = ok heardRow)
    (kept : finInput.incarnation.keep_alive_owed = heardRow.incarnation.keep_alive_owed)
    (bounded : finInput.incarnation.recv.next.val < seq.LIMIT.val)
    (state : finInput.incarnation.state = .FinWait1 ∨ finInput.incarnation.state = .FinWait2 ∨
      finInput.incarnation.state = .TimeWait)
    (fin : arrive.Conn.arrive_fin iR iM eR eM finInput = ok next) :
    next.incarnation.keep_alive_owed = .No :=
  (arrive_fin_keeps_keep_alive_owed iR iM eR eM finInput next bounded state fin).trans
    (kept.trans (heard_keep_alive_owed_no iR iM eR eM c heardRow now idleOff heard))

end TcpLayerTopDataGeneralOpenBranch
