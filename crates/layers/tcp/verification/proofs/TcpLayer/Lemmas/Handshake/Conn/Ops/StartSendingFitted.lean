import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.Ring.Reset
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingFlight
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Frame

/-! # A row that starts sending is as large as its memory

`start_sending` and `open_passive` empty both rings and take their sizes from the storages (`Ring::reset`), and nothing
after it in `accept_syn_with_mtu` or `open_active_with_mtu` touches them. So a row that had other memory put in it while it was let go
has rings of that memory's size from its next OPEN on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopStart (placesOf)
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopHandshakeConnOps

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- `next` has the memory of `row`, and its rings lie on all of it. -/
structure Fitted (laws : TcpStorageLaws mem) (row next : conn.Conn Bf Rn) : Prop where
  receive : RingWf (bufLaw laws) next.recv_buffer
  send : RingWf (bufLaw laws) next.send_buffer
  places : placesOf laws next = placesOf laws row

theorem Fitted.receive_bytes {row next : conn.Conn Bf Rn} (fitted : Fitted laws row next) :
    next.recv_buffer.size.val = (placesOf laws row).receive_bytes.val :=
  fitted.receive.stored.symm.trans (congrArg (·.receive_bytes.val) fitted.places)

theorem Fitted.send_bytes {row next : conn.Conn Bf Rn} (fitted : Fitted laws row next) :
    next.send_buffer.size.val = (placesOf laws row).send_bytes.val :=
  fitted.send.stored.symm.trans (congrArg (·.send_bytes.val) fitted.places)

theorem Fitted.stored {row next : conn.Conn Bf Rn} (fitted : Fitted laws row next) (fits : BuffersFit (placesOf laws row)) :
    Stored laws (placesOf laws row) next :=
  ⟨fitted.places ▸ fits, fun _ => fitted.places⟩

/-- `Ring::reset` lays the ring on all of its storage. -/
theorem ring_reset_wf {r r' : ring.Ring Bf}
    (run : ring.Ring.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst r = ok r')
    (fits : ((bufLaw laws).view r.storage).length ≤ Usize.max / 2) : RingWf (bufLaw laws) r' ∧ r'.storage = r.storage := by
  obtain ⟨_, read, rfl⟩ := TcpEffect.ring_reset_run run
  cases Library.ok_inj (((bufLaw laws).as_ref _).symm.trans read)
  exact ⟨⟨⟨fits, Nat.zero_le _, id, fun _ => ⟨rfl, rfl⟩⟩, rfl⟩, rfl⟩

theorem start_sending_fitted {row next : conn.Conn Bf Rn} (fits : BuffersFit (placesOf laws row))
    (run : user.Conn.start_sending mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok next) :
    Fitted laws row next := by
  cases TcpEffect.start_sending_to_run _ _ _ _ run with
  | started seatIss clearSacked clearSend _ clearRecv clearEarly _ _ _ _ settleIdle startIdle refreshColdMask =>
    obtain ⟨_, _, seated, -, -⟩ := TcpLayerTopHandshakeConnSpecs.seat_iss_spec _ _ _ _ row 0#u32
    cases Library.ok_inj (seated.symm.trans seatIss)
    obtain ⟨send, sendKept⟩ := ring_reset_wf (laws := laws) clearSend fits.2
    obtain ⟨receive, receiveKept⟩ := ring_reset_wf (laws := laws) clearRecv fits.1
    cases Library.ok_inj ((TcpEffect.runs_clear_eq _ _ _).symm.trans clearSacked)
    cases Library.ok_inj ((TcpEffect.runs_clear_eq _ _ _).symm.trans clearEarly)
    cases Library.ok_inj ((settle_idle_spec _ _ _ _ _).symm.trans settleIdle)
    obtain ⟨_, _, _, _, idle, -⟩ := TcpLayerTopHandshakeConnSpecs.start_idle_spec _ _ _ _ _
    cases Library.ok_inj (idle.symm.trans startIdle)
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
    cases Library.ok_inj (mask.symm.trans refreshColdMask)
    exact ⟨receive, send, by simp only [placesOf, TcpEffect.initializedSendRow, sendKept, receiveKept]⟩

/-- A SYN that a listener takes. -/
theorem accept_syn_with_mtu_fitted {row next : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32}
    (fits : BuffersFit (placesOf laws row))
    (run : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row mss ws sack seg ends now mtu = ok next) : Fitted laws row next := by
  match (TcpEffect.accept_syn_with_mtu_effect _ _ _ _ row mss ws sack seg ends now mtu next).mp run with
  | .accepted (startSending := start) (agree := agree) (refreshColdMask := masking) (offerSynWindow := offer) .. =>
    have started := start_sending_fitted (laws := laws) (row := TcpEffect.synRow row ends _ _ now) fits start
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
    cases Library.ok_inj (masking.symm.trans mask)
    cases (TcpEffect.offer_syn_window_effect _ _ _ _ _ _).mp offer
    cases (TcpEffect.agree_effect _ _ _ _ _ _ _ _ _ _ _).mp agree with
    | agreed _ _ _ _ remask =>
      obtain ⟨_, mask', -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
      cases Library.ok_inj (remask.symm.trans mask')
      exact ⟨started.receive, started.send, started.places⟩

/-- An active OPEN. -/
theorem open_active_with_mtu_fitted {row next : conn.Conn Bf Rn} {ends : conn.Ends} {now generation : U64} {mtu : U32}
    (fits : BuffersFit (placesOf laws row))
    (run : user.Conn.open_active_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row ends now generation mtu = ok (.Ok (), next)) :
    Fitted laws row next := by
  obtain ⟨_, _, opens, -, rfl⟩ := TcpLayerTopHandshakeOpenMtu.open_active_with_mtu_frame _ _ _ _ run
  cases (TcpEffect.open_active_effect _ _ _ _ row ends now generation _).mp opens with
  | opened _ resetSettings _ _ _ _ startSending _ _ refreshColdMask =>
    cases Library.ok_inj ((TcpEffect.reset_settings_eq _ _ _ _ _).symm.trans resetSettings)
    have started := start_sending_fitted (laws := laws)
      (row := TcpEffect.activeRow (TcpEffect.settingsReset { row with orphaned := false }) ends _ _ now generation) fits startSending
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
    cases Library.ok_inj (refreshColdMask.symm.trans mask)
    exact ⟨started.receive, started.send, started.places⟩

/-- A passive OPEN. -/
theorem open_passive_fitted {row next : conn.Conn Bf Rn} {port : U16} {bound : conn.Bound} {generation : U64}
    (fits : BuffersFit (placesOf laws row))
    (run : user.Conn.open_passive mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row port bound generation =
        ok (.Ok (), next)) : Fitted laws row next := by
  cases (TcpEffect.open_passive_effect _ _ _ _ row port bound generation _).mp run with
  | listening _ resetSettings refreshColdMask resetSend resetRecv listen =>
    cases Library.ok_inj ((TcpEffect.reset_settings_eq _ _ _ _ _).symm.trans resetSettings)
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
    cases Library.ok_inj (refreshColdMask.symm.trans mask)
    obtain ⟨send, sendKept⟩ := ring_reset_wf (laws := laws) resetSend fits.2
    obtain ⟨receive, receiveKept⟩ := ring_reset_wf (laws := laws) resetRecv fits.1
    cases Library.ok_inj ((TcpEffect.listen_again_eq _ _ _ _ _).symm.trans listen)
    exact ⟨⟨receive.sized.cleared, receive.stored⟩, ⟨send.sized.cleared, send.stored⟩,
      by simp only [placesOf, TcpEffect.passiveRow, sendKept, receiveKept]; rfl⟩

end TcpLayerTopHandshakeConnOps
