import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec

/-!
# What an accepted SYN agrees, at any device MTU

`accept_syn_with_mtu_shape`: at any device MTU `mtu`, the row an accepted SYN
makes keeps the listener's reopen setting, turns window scaling on exactly when
the SYN carried the Window Scale option (RFC 7323 section 2.2), has receive
shift 0 when scaling is off, and agrees SACK exactly when the SYN carried
SACK-Permitted (RFC 2018 section 2). The device MTU sets only the receive MSS,
which none of these read.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeListenSynTrace

variable {B E : Type}

private theorem synAgreed_parts (a : conn.Conn B E) (ece cwr : Bool) :
    (TcpEffect.synAgreed a ece cwr).scaling = a.incarnation.agreed.scaling ∧
    (TcpEffect.synAgreed a ece cwr).receive_shift = a.incarnation.agreed.receive_shift ∧
    (TcpEffect.synAgreed a ece cwr).sack = a.incarnation.agreed.sack := by
  unfold TcpEffect.synAgreed
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- At any device MTU `mtu`: an accepted SYN keeps the reopen setting, turns
scaling on exactly with the Window Scale option, keeps receive shift 0 without
it, and agrees SACK exactly with SACK-Permitted. -/
theorem accept_syn_with_mtu_shape
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (mtu : U32)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack seg ends now mtu = ok c') :
    c'.reopen = c.reopen ∧
    (c'.agreed.scaling = conn.Scaling.On ↔ ws.isSome = true) ∧
    (c'.agreed.scaling = conn.Scaling.Off → c'.agreed.receive_shift.val = 0) ∧
    c'.agreed.sack =
      (match (generalizing := false) sack with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off) := by
  cases (TcpEffect.accept_syn_with_mtu_effect bR bM eR eM c mss ws sack seg ends now mtu c').mp run with
  | @accepted pseudo withLocal baseSum irs next maxLen cap shift started agreedRow refreshed offered
      eceBit cwrBit _ _ _ _ startSending _ _ _ _ agree _ _ refreshColdMask offerSynWindow =>
    obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerSynWindow
    obtain ⟨mask, maskRun⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
      (TcpEffect.synReceivedRow agreedRow (TcpEffect.synAgreed agreedRow eceBit cwrBit)
        (core.convert.num.FromU64U16.from seg.window))
    obtain rfl := Result.ok_injective (refreshColdMask.symm.trans maskRun)
    have parts : agreedRow.reopen = started.reopen ∧
        agreedRow.incarnation.agreed.scaling = TcpEffect.agreeScaling ws ∧
        agreedRow.incarnation.agreed.receive_shift = TcpEffect.agreeReceiveShift ws shift ∧
        agreedRow.incarnation.agreed.sack = TcpEffect.agreeSack sack := by
      cases (TcpEffect.agree_effect bR bM eR eM _ mss ws seg.stamps sack shift agreedRow).mp agree with
      | agreed _ _ _ _ refresh_ok =>
        obtain ⟨m, mRun⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
          (TcpEffect.agreePreRefresh _ _ ws seg.stamps sack shift _ _ _)
        obtain rfl := Result.ok_injective (refresh_ok.symm.trans mRun)
        exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, s1Run, -, -, -, -, -, reopenKept, -⟩ :=
      TcpLayerTopHandshakeConnOps.start_sending_spec bR bM eR eM lw
        (TcpEffect.synRow c ends baseSum maxLen now)
    obtain rfl := Result.ok_injective (s1Run.symm.trans startSending)
    obtain ⟨hsc, hrs, hsk⟩ := synAgreed_parts agreedRow eceBit cwrBit
    refine ⟨parts.1.trans reopenKept, ?_, ?_, ?_⟩
    · change (TcpEffect.synAgreed agreedRow eceBit cwrBit).scaling = conn.Scaling.On ↔ _
      rw [hsc, parts.2.1]
      cases ws <;> simp [TcpEffect.agreeScaling]
    · change (TcpEffect.synAgreed agreedRow eceBit cwrBit).scaling = conn.Scaling.Off →
        (TcpEffect.synAgreed agreedRow eceBit cwrBit).receive_shift.val = 0
      rw [hsc, hrs, parts.2.1, parts.2.2.1]
      cases ws with
      | none => intro _; rfl
      | some _ => intro off; cases off
    · change (TcpEffect.synAgreed agreedRow eceBit cwrBit).sack = _
      rw [hsk, parts.2.2.2]
      cases sack <;> rfl

#print axioms accept_syn_with_mtu_shape

end TcpLayerTopHandshakeListenSynTrace
