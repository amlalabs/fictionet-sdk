import TcpSegment
import TcpLayer.Effect.Arrive.EnterSackRecovery
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveTextInorder
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.PawsRejectsFields
import TcpLayer.Effect.Arrive.PawsRejects
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Seq.InWindow
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Conn.InvalidAckPaced

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

/-- SND.UNA of `rfc/tcp`'s ACK check on the row: SND.UNA, and one more when the row has left
SYN-RECEIVED (`received` is false) with our SYN not acknowledged, after a CLOSE. This and
`reachOf` are macros, so the statements checked by `#rfc_acceptance` name no package definition. -/
scoped macro "checkUna⟦" c:term ", " received:term "⟧" : term =>
  `(if $received ∨ (conn.Incarnation.send (conn.Conn.incarnation $c)).iss.val <
      (conn.Incarnation.send (conn.Conn.incarnation $c)).una.val
    then UInt32.ofNat (conn.Incarnation.send (conn.Conn.incarnation $c)).una.val
    else UInt32.ofNat (conn.Incarnation.send (conn.Conn.incarnation $c)).una.val + 1)

/-- How far below that the check reaches: MAX.SND.WND, outside SYN-RECEIVED capped at the octets
acknowledged after our SYN. -/
scoped macro "reachOf⟦" c:term ", " received:term "⟧" : term =>
  `(if $received then (conn.Incarnation.send (conn.Conn.incarnation $c)).max_window.val
    else min (conn.Incarnation.send (conn.Conn.incarnation $c)).max_window.val
      ((conn.Incarnation.send (conn.Conn.incarnation $c)).una.val -
        ((conn.Incarnation.send (conn.Conn.incarnation $c)).iss.val + 1)))

namespace ArriveRfcInternal

/-- `rfc/tcp`'s ACK check on a row outside SYN-RECEIVED is the row's own: an ACK in
`[ackLow, SND.NXT]` is processed. -/
theorem ackAction_row {B E : Type} (c : conn.Conn B E) (w : Nat)
    (hI : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hU : 4294967296 ≤ c.incarnation.send.una.val)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + 1073741824)
    (hM : c.incarnation.send.max_window.val < 1073741824) (hw : w < 4294967296)
    (state : TcpEffect.isSynReceived c = false) :
    TcpProtoSpec.ackAction true false checkUna⟦c, false⟧ (UInt32.ofNat c.incarnation.send.max.val)
        reachOf⟦c, false⟧ (UInt32.ofNat w) =
      if TcpEffect.ackLow c ≤ TcpLayerAcceptable.lifted c.incarnation.send.una.val w ∧
          TcpLayerAcceptable.lifted c.incarnation.send.una.val w ≤ c.incarnation.send.max.val
      then .process else .replyAck := by
  have low : TcpEffect.ackLow c =
      max (c.incarnation.send.una.val - c.incarnation.send.max_window.val) (c.incarnation.send.iss.val + 1) := by
    simp only [TcpEffect.ackLow, state, Bool.false_eq_true, ↓reduceIte]
  refine ackAction_sync _ _ _ _ _ _ ?_ hU hN (by omega) (by omega) (by omega) (by omega) hw
  apply UInt32.toNat_inj.mp
  rw [low, UInt32.toNat_sub]
  simp only [Bool.false_eq_true, false_or, ↓reduceIte]
  split
  · simp only [ofNat32]; omega
  · rw [UInt32.toNat_add]; simp only [ofNat32, UInt32.toNat_one]; omega

/-- In SYN-RECEIVED the row's low edge is SND.UNA - MAX.SND.WND. -/
theorem ackLow_received {B E : Type} (c : conn.Conn B E) (state : TcpEffect.isSynReceived c = true) :
    TcpEffect.ackLow c = c.incarnation.send.una.val - c.incarnation.send.max_window.val := by
  simp only [TcpEffect.ackLow, state, ↓reduceIte]

end ArriveRfcInternal

open ArriveRfcInternal

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

namespace ArriveRfcInternal

/-- What `rfc/tcp`'s decoding of the octets and the translation's say of
each other. -/
theorem decode_facts (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d)) :
    s.header.seq = UInt32.ofNat d.fields.sequence.val ∧
      s.header.ack = UInt32.ofNat d.fields.acknowledgment.val ∧
      s.header.flags = TcpProtoSpec.Flags.ofNat d.fields.flags.val ∧
      s.data.length = bytes.length - 4 * d.fields.data_offset.val ∧
      4 * d.fields.data_offset.val ≤ bytes.length ∧ bytes.length ≤ 65535 ∧
      d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
        s.tsValues.head? := by
  have hl := decode_ok_len _ _ s hdec
  have hbl : (⟪bytes.val⟫).length = bytes.length := by simp
  obtain ⟨res, hres, hm⟩ := TcpSegmentRfc.decode_rfc net bytes
  rw [hd] at hres
  have hr := ok_inj hres
  subst hr
  revert hm
  cases net <;> dsimp only at hdec ⊢ <;> rw [hdec] <;> intro hm
  all_goals
    obtain ⟨hh, hdata, -, -, -, -, hts, -⟩ := hm
    have hoffv : s.header.dataOffset = d.fields.data_offset.val := by rw [hh]
    refine ⟨by rw [hh], by rw [hh], by rw [hh], by rw [hdata]; simp, ?_, by omega, hts⟩
    rw [← hoffv]; omega

end ArriveRfcInternal

/-- `paws_rejects_fields` on the row `x` and segment flags/timestamps. -/
theorem paws_rejects_fields_eq {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (x : conn.Conn B E)
    (flags : U8) (stamps : Option (U32 × U32)) :
    arrive.Conn.paws_rejects_fields iR iM eR eM x flags stamps =
      ok (if (TcpProtoSpec.Flags.ofNat flags.val).rst then false
        else match x.incarnation.agreed.stamps with
          | .Off => false
          | .On => match stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat x.incarnation.ts_recent.val) &&
              decide (x.now.val - x.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)) := by
  rw [TcpEffect.paws_rejects_fields_effect]
  have readRst := has_rst flags
  cases hr : (TcpProtoSpec.Flags.ofNat flags.val).rst
  · rw [hr] at readRst
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases agreed : x.incarnation.agreed.stamps
    · exact .off readRst agreed
    · cases stamps with
      | none => exact .noStamp readRst agreed rfl
      | some p =>
        obtain ⟨v, e⟩ := p
        obtain ⟨b, hb, hv⟩ := ok_of_spec (lt32_spec v x.incarnation.ts_recent)
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (sub0_spec x.now x.incarnation.recv_cold.ts_recent_at)
        subst hv
        dsimp only
        cases hl : TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat x.incarnation.ts_recent.val)
        · rw [hl] at hb
          simp only [Bool.false_and]
          exact .notOlder readRst agreed rfl hb
        · rw [hl] at hb
          simp only [Bool.true_and]
          have same : decide (d ≤ 2073600000#u64) = decide (x.now.val -
              x.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs) := by
            have hle : (d ≤ 2073600000#u64) ↔ d.val ≤ (2073600000#u64).val := by
              constructor <;> intro h <;> scalar_tac
            have h207 : (2073600000#u64).val = TcpProtoSpec.tsIdleLimitMs := rfl
            rw [decide_eq_decide, hle, hdv, h207]
          rw [← same]
          exact .older readRst agreed rfl hb hd arrive.TS_IDLE_LIMIT_MS_eq
  · rw [hr] at readRst
    simp only [↓reduceIte]
    exact .reset readRst

/-- `paws_rejects` on the row `x` and the segment fields `sg`. -/
theorem paws_rejects_eq {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (x : conn.Conn B E) (sg : arrive.Seg) :
    arrive.Conn.paws_rejects iR iM eR eM x sg =
      ok (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else match x.incarnation.agreed.stamps with
          | .Off => false
          | .On => match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat x.incarnation.ts_recent.val) &&
              decide (x.now.val - x.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)) := by
  rw [TcpEffect.paws_rejects_eq]
  exact paws_rejects_fields_eq iR iM eR eM x sg.flags sg.stamps

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

/-- A step that answers `false` for every state but TIME-WAIT. -/
theorem not_time_wait (s : conn.State) (b : Bool)
    (h : (match s with
      | conn.State.Closed => ok false
      | conn.State.Listen => ok false
      | conn.State.SynSent => ok false
      | conn.State.SynReceived => ok false
      | conn.State.Established => ok false
      | conn.State.FinWait1 => ok false
      | conn.State.FinWait2 => ok false
      | conn.State.CloseWait => ok false
      | conn.State.Closing => ok false
      | conn.State.LastAck => ok false
      | conn.State.TimeWait => ok true : Result Bool) = ok b)
    (hs : s = .Established ∨ s = .FinWait1 ∨ s = .FinWait2) : b = false := by
  rcases hs with e | e | e <;> subst e <;> exact (ok_inj h).symm

/-- The ECN update on entry into SACK recovery. -/
def sackEntryEcn (negotiated : conn.Ecn) (ecn : conn.EcnState) (next : U64) : conn.EcnState :=
  match negotiated with
  | .Off => ecn
  | .On => { ecn with cwr_owed := true, reduced_until := next }

/-- Normalize the translated enum read before refreshing the entry's cold mask. -/
theorem sack_entry_refresh (row : conn.Conn B E) (next una : U64) :
    (do
      let (e, on) ← match row.incarnation.agreed.ecn with
        | conn.Ecn.Off => ok (conn.Ecn.Off, false)
        | conn.Ecn.On => ok (conn.Ecn.On, true)
      let es ← if on then ok { row.incarnation.ecn with cwr_owed := true, reduced_until := next }
        else ok row.incarnation.ecn
      conn.Conn.refresh_cold_mask iR iM eR eM
        { row with
          incarnation.resend := conn.Resend.First,
          incarnation.agreed := { row.incarnation.agreed with ecn := e },
          incarnation.ecn := es,
          incarnation.send_cold := { row.incarnation.send_cold with rxt := una } }) =
    conn.Conn.refresh_cold_mask iR iM eR eM
      { row with
        incarnation.resend := conn.Resend.First,
        incarnation.ecn := sackEntryEcn row.incarnation.agreed.ecn row.incarnation.ecn next,
        incarnation.send_cold := { row.incarnation.send_cold with rxt := una } } := by
  have agree (e : conn.Ecn) (mode : row.incarnation.agreed.ecn = e) :
      { row.incarnation.agreed with ecn := e } = row.incarnation.agreed := by rw [← mode]
  cases mode : row.incarnation.agreed.ecn <;>
    simp only [mode, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      agree _ mode, sackEntryEcn]

theorem enter_sack_ack_storage (x d : conn.Conn B E) (ece ended newSack : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended newSack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  cases TcpEffect.enter_sack_recovery_to_run iR iM eR eM h with
  | inRecovery _ => rfl
  | beforeRecover _ dupStep _ _ => obtain ⟨_, _, hr1⟩ := dupStep.exists_shape; rw [hr1]
  | noFlight _ _ _ _ => rfl
  | noLostEdge _ dupStep _ _ _ _ _ _ => obtain ⟨_, _, hr1⟩ := dupStep.exists_shape; rw [hr1]
  | @entered _ _ _ _ _ _ _ self1 self2 self4 _ _ _ dupStep _ _ _ _ _ _ _ _ capRun clearRun _ budgetRun refreshRun =>
    obtain ⟨_, _, hr1⟩ := dupStep.exists_shape
    have capStorage : ackReceiveStorage full self2 = ackReceiveStorage full x := by
      unfold arrive.Conn.cap_successive_loss at capRun
      split at capRun
      · rw [← ok_inj capRun]; dsimp only [TcpEffect.enterSackPreCap, ackReceiveStorage]; rw [hr1]
      · iterate 3 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
        obtain ⟨⟨_, _⟩, _, capRun⟩ := bind_ok_inv capRun
        simp only [uncurry_apply_pair] at capRun
        iterate 2 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
        rw [← ok_inj capRun]; dsimp only [TcpEffect.enterSackPreCap, ackReceiveStorage]; rw [hr1]
    have limitStorage : ackReceiveStorage full (TcpEffect.enterSackCapCwnd self1 self2 ece) =
        ackReceiveStorage full x := by
      cases ece <;> simpa [TcpEffect.enterSackCapCwnd, ackReceiveStorage] using capStorage
    have clearStorage : ackReceiveStorage full self4 = ackReceiveStorage full x := by
      rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
      rw [← ok_inj clearRun]; exact limitStorage
    exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ refreshRun).trans
      ((init_recovery_budget_ack_storage iR iM eR eM full _ _ _ _ _ budgetRun).trans clearStorage)
end ackcheck

local macro "resetStateFor(" row:term ")" : term =>
  `(if (match (conn.Conn.incarnation $row).state with | .SynReceived => true | _ => false) &&
         ((match (conn.Conn.incarnation $row).opened with | .Active => false | .Passive => true) &&
          (match (conn.Conn.incarnation $row).send.fin with | .None => true | .Queued | .Sent _ => false))
       then conn.State.Listen else conn.State.Closed)


namespace ArriveRfcInternal

section resets
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A reset returns a passive SYN-RECEIVED row to LISTEN while no FIN is queued or sent. -/
def resetStateAfter (c : conn.Conn B E) : conn.State := resetStateFor(c)

theorem reset_state (y d : conn.Conn B E) (h : arrive.Conn.reset iR iM eR eM y = ok d) :
    d.incarnation.state = resetStateAfter y := by
  change d.incarnation.state =
    (if TcpLayerStateRead.synReceived y.incarnation.state && TcpLayerReturnsToListen.returnsToListen y
      then .Listen else .Closed)
  cases (TcpLayerReset.reset_effect iR iM eR eM y d).mp h with
  | listen synRcvd back listen refresh =>
    obtain ⟨-, refreshed, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ refresh
    have returns : TcpLayerReturnsToListen.returnsToListen y = true :=
      Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM y).symm.trans back)
    refine refreshed.trans ((passive_back_to_listen_state iR iM eR eM _ _ listen).trans ?_)
    simp [synRcvd, TcpLayerStateRead.synReceived, returns]
  | close stays notBack closeRow _ _ _ refresh =>
    obtain ⟨-, refreshed, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ refresh
    have back := Library.ok_inj
      ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM y).symm.trans stays)
    rw [← back] at notBack
    exact refreshed.trans ((TcpLayerTier1.close_row_fields iR iM eR eM _ _ closeRow).1.trans
      (by rw [notBack]; rfl))

/-- The second check: a reset at RCV.NXT is taken, one elsewhere is
answered with a challenge ACK. -/
theorem arrive_reset_eq (y d : conn.Conn B E) (seq : U32)
    (hB : 4294967296 ≤ y.incarnation.recv.next.val) (hB2 : y.incarnation.recv.next.val < 2 ^ 62)
    (hW : y.incarnation.recv.edge.val - y.incarnation.recv.next.val ≤ 1073741824)
    (h : arrive.Conn.arrive_reset iR iM eR eM y seq = ok d) :
    let rcvNxt := UInt32.ofNat y.incarnation.recv.next.val
    let rcvWnd := y.incarnation.recv.edge.val - y.incarnation.recv.next.val
    (seq.val = y.incarnation.recv.next.val % 4294967296 →
      d.incarnation.state = resetStateAfter y) ∧
    (seq.val ≠ y.incarnation.recv.next.val % 4294967296 →
      TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) →
      ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM y = ok c1 ∧
        d = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
    (seq.val ≠ y.incarnation.recv.next.val % 4294967296 →
      ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) →
      d = y) := by
  intro rcvNxt rcvWnd
  unfold arrive.Conn.arrive_reset at h
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec y.incarnation.recv.next seq hB2)
  rw [hp, bind_ok] at h
  have hsq_lt : seq.val < 4294967296 := by have := seq.hBounds; simpa using this
  have hat := at_next y.incarnation.recv.next.val seq.val hB hsq_lt
  rw [← hpv] at hat
  split at h
  · rename_i he
    have hpe : p.val = y.incarnation.recv.next.val := by rw [he]
    refine ⟨fun _ => reset_state iR iM eR eM _ _ h,
      fun hne _ => absurd (hat.mp hpe) hne,
      fun hne _ => absurd (hat.mp hpe) hne⟩
  · rename_i he
    have hpe : p.val ≠ y.incarnation.recv.next.val := fun e => he (UScalar.eq_of_val_eq e)
    obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM y
    rw [hWe, bind_ok] at h
    simp only [TcpEffect.in_window_eq, bind_ok] at h
    have hW_le : W.val ≤ 1073741824 := by rw [hWv]; exact hW
    have hsum : (core.num.U64.wrapping_add y.incarnation.recv.next W).val = y.incarnation.recv.next.val + W.val := by
      rw [core.num.U64.wrapping_add_val_eq]
      have hsz : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size, U64.size, U64.numBits]
      rw [hsz]; exact Nat.mod_eq_of_lt (by omega)
    have hdiff : (UInt32.ofNat seq.val - rcvNxt).toNat = TcpLayerAcceptable.dist y.incarnation.recv.next.val seq.val := by
      simp only [rcvNxt, UInt32.toNat_sub, ofNat32, Nat.mod_eq_of_lt hsq_lt, TcpLayerAcceptable.dist]
      omega
    have hdist_lt : TcpLayerAcceptable.dist y.incarnation.recv.next.val seq.val < 4294967296 := by
      unfold TcpLayerAcceptable.dist; omega
    have hinw_iff :
        (decide (y.incarnation.recv.next ≤ p) && decide (p < core.num.U64.wrapping_add y.incarnation.recv.next W)) = true ↔
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      change (y.incarnation.recv.next.val ≤ p.val ∧ p.val < (core.num.U64.wrapping_add y.incarnation.recv.next W).val) ↔ _
      rw [hsum, hWv, hpv, hdiff]
      simp only [TcpProtoSpec.rstInCurrentWindow, zero_add]
      unfold lifted
      have hd_ne : TcpLayerAcceptable.dist y.incarnation.recv.next.val seq.val ≠ 0 := by
        intro hd0; apply hpe; rw [hpv]; unfold lifted; rw [hd0]; simp
      split <;> omega
    split at h
    · rename_i hin
      have hrw := hinw_iff.mp hin
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      refine ⟨fun e => absurd (hat.mpr e) hpe, fun _ _ => ?_, fun _ hnr => absurd hrw hnr⟩
      split at h
      · rename_i ha; exact ⟨c1, hc1, by rw [← ok_inj h, ha]; rfl⟩
      · rename_i ha; exact ⟨c1, hc1, by rw [← ok_inj h]; simp [ha]⟩
    · rename_i hnin
      have hnrw : ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) :=
        fun hrw => hnin (hinw_iff.mpr hrw)
      refine ⟨fun e => absurd (hat.mpr e) hpe, fun _ hrw => absurd hrw hnrw, fun _ _ => (ok_inj h).symm⟩

end resets


end ArriveRfcInternal

/-! ## The arrival -/

/-- The layer's PAWS value is R1 of `rfc/tcp`'s `paws`. -/
theorem paws_value (neg : Bool) (tsr : U32) (sg : arrive.Seg) (s : TcpProtoSpec.Segment)
    (hfl : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (hts : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head?) :
    (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else if neg then (match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat tsr.val))
          else false) = true ↔
      (s.header.flags.rst = false ∧ ∃ v, (if neg then s.tsValues.head?.map (·.1) else none) = some v ∧
        TcpProtoSpec.lt32 v (UInt32.ofNat tsr.val) = true) := by
  rw [hfl, ← hts]
  cases hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    cases neg
    · simp
    · cases sg.stamps with
      | none => simp
      | some p => simp
  · simp


namespace ArriveRfcInternal

theorem syn_on_crossing_mask (flags : U8)
    (selected : flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)) :
    (TcpProtoSpec.Flags.ofNat flags.val).syn = true := by
  have bit := congrArg (fun x : U8 => x.val.testBit 1) selected
  have mask : (arrive.SYN ||| arrive.ACK).val.testBit 1 = true := by
    have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
      simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]
    rw [bits]
    decide
  simpa only [TcpProtoSpec.Flags.ofNat, UScalar.val_and, Nat.testBit_and, mask, Bool.and_true] using bit

end ArriveRfcInternal

/-- Whether the row is in SYN-RECEIVED with its SYN,ACK not yet gone (nothing
sent, nothing acknowledged). -/
theorem syn_ack_unsent_spec {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) :
    user.Conn.syn_ack_unsent iR iM eR eM c =
      ok (match c.incarnation.state with
        | .SynReceived => decide (c.incarnation.send.max = c.incarnation.send.iss) &&
            decide (c.incarnation.send.una = c.incarnation.send.iss)
        | _ => false) := by
  simp only [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent]
  cases h : c.incarnation.state <;> simp [h]

/-- A row outside SYN-RECEIVED, or whose SYN,ACK has gone, is not unsent. -/
theorem syn_ack_unsent_false {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E)
    (going : c.incarnation.state ≠ .SynReceived ∨ c.incarnation.send.max ≠ c.incarnation.send.iss) :
    user.Conn.syn_ack_unsent iR iM eR eM c = ok false := by
  rw [syn_ack_unsent_spec iR iM eR eM c]
  rcases going with h | h
  · cases hs : c.incarnation.state <;> simp_all
  · cases hs : c.incarnation.state <;> simp [h]

#print axioms syn_ack_unsent_spec
#print axioms syn_ack_unsent_false

end TcpLayerArrive
