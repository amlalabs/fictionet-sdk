import Library
import FictionetLayerTcp
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Effect.Alive.SettleIdle

/-! # An accepted SYN has no FIN

`start_sending` sets the FIN state to none (RFC 9293 section 3.10.7.2: a
new connection has queued no CLOSE), `agree` keeps it, and the rest of
`accept_syn` writes other fields. So a row that accepted a SYN has no FIN
queued or sent. These facts need no `PoolProofs.Lawful`: they read no
buffer.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeConnOps

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `start_sending` leaves no FIN queued or sent. -/
theorem start_sending_send_fin_none {row row' : conn.Conn B E}
    (run : user.Conn.start_sending bR bM eR eM row = ok row') :
    row'.incarnation.send.fin = .None := by
  unfold user.Conn.start_sending at run
  iterate 11 (obtain ⟨_, -, run⟩ := Library.bind_ok_inv run)
  obtain ⟨settled, settle, run⟩ := Library.bind_ok_inv run
  obtain ⟨started, start, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM started
  cases Library.ok_inj (run.symm.trans mask)
  obtain ⟨_, _, _, _, idle, -⟩ := TcpLayerTopHandshakeConnSpecs.start_idle_spec bR bM eR eM settled
  cases Library.ok_inj (start.symm.trans idle)
  rw [TcpLayerSettleIdle.settle_idle_eq] at settle
  cases Library.ok_inj settle
  rfl

/-- A row that accepted a SYN has no FIN queued or sent. -/
theorem accept_syn_send_fin_none {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : user.Conn.accept_syn bR bM eR eM row mss ws sack seg ends now = ok row') :
    row'.incarnation.send.fin = .None := by
  unfold user.Conn.accept_syn at run
  iterate 6 (obtain ⟨_, -, run⟩ := Library.bind_ok_inv run)
  obtain ⟨started, start, run⟩ := Library.bind_ok_inv run
  iterate 5 (obtain ⟨_, -, run⟩ := Library.bind_ok_inv run)
  obtain ⟨agreed, agree, run⟩ := Library.bind_ok_inv run
  iterate 5 (obtain ⟨_, -, run⟩ := Library.bind_ok_inv run)
  obtain ⟨masked, masking, run⟩ := Library.bind_ok_inv run
  obtain ⟨offered, offer, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offer
  obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  cases Library.ok_inj (masking.symm.trans mask)
  obtain ⟨-, kept⟩ := agree_keeps_handoff_and_fin agree
  have started := start_sending_send_fin_none start
  exact kept.trans started

end TcpLayerTopHandshakeConnOps
