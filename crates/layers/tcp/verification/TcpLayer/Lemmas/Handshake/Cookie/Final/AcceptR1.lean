import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-!
# An accepted SYN starts with no R1 advice owed

`start_sending` clears the R1 advice flag (`retrans.r1_advised = false`,
user.rs `start_sending`); the rest of `accept_syn` (`agree`, the cold mask,
the SYN window) leaves the retransmission state alone. So the row an
accepted SYN leaves owes no R1 advice (RFC 9293 section 3.8.3: R1 is counted
from the new connection's first retransmission).

* `start_sending_r1_advised`, `agree_keeps_r1_advised`, `accept_syn_r1_advised`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieFinal

variable {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `start_sending` clears the R1 advice flag. -/
theorem start_sending_r1_advised {row row' : conn.Conn B E}
    (run : user.Conn.start_sending bR bM eR eM row = ok row') :
    row'.incarnation.retrans.r1_advised = false := by
  match TcpEffect.start_sending_to_run bR bM eR eM run with
  | .started (settleIdle := settle) (startIdle := idle) (refreshColdMask := refresh) .. =>
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM _
    rw [mask] at refresh
    obtain rfl := Result.ok_injective refresh
    rw [TcpEffect.start_idle_eq] at idle
    obtain rfl := Result.ok_injective idle
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Result.ok_injective settle
    rfl

/-- `agree` keeps the R1 advice flag. -/
theorem agree_keeps_r1_advised {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree bR bM eR eM row mss ws stamps sack shift = ok row') :
    row'.retrans.r1_advised = row.retrans.r1_advised := by
  cases (TcpEffect.agree_effect bR bM eR eM row mss ws stamps sack shift row').mp run with
  | agreed _ _ _ _ href =>
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    rw [mask] at href
    cases TcpLayerArrive.ok_inj href
    rfl

/-- **An accepted SYN starts with no R1 advice owed**, at any device MTU. -/
theorem accept_syn_with_mtu_r1_advised {row row' : conn.Conn B E} {mss : Option U16}
    {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
    {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM row mss ws sack seg ends now mtu = ok row') :
    row'.retrans.r1_advised = false := by
  cases (TcpEffect.accept_syn_with_mtu_effect bR bM eR eM row mss ws sack seg ends now mtu row').mp run with
  | @accepted pseudo withLocal baseSum irs next maxLen cap shift started agreedRow refreshed offered
      eceBit cwrBit _ _ _ _ startSending _ _ _ _ agree _ _ refreshColdMask offerSynWindow =>
    obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerSynWindow
    obtain ⟨mask, maskRun⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
      (TcpEffect.synReceivedRow agreedRow (TcpEffect.synAgreed agreedRow eceBit cwrBit)
        (core.convert.num.FromU64U16.from seg.window))
    obtain rfl := Result.ok_injective (refreshColdMask.symm.trans maskRun)
    exact (agree_keeps_r1_advised agree).trans
      (by show started.incarnation.retrans.r1_advised = false; exact start_sending_r1_advised startSending)

/-- At MTU 0 (`accept_syn`). -/
theorem accept_syn_r1_advised {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : user.Conn.accept_syn bR bM eR eM row mss ws sack seg ends now = ok row') :
    row'.retrans.r1_advised = false :=
  accept_syn_with_mtu_r1_advised (mtu := 0#u32) run

#print axioms start_sending_r1_advised
#print axioms agree_keeps_r1_advised
#print axioms accept_syn_with_mtu_r1_advised

end TcpLayerCookieFinal
