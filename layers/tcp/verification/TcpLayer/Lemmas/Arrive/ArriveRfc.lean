import TcpSegment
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

/-- How far below SND.UNA the row's ACK check reaches: MAX.SND.WND, capped once our SYN is
acknowledged at the octets after it (`TcpEffect.ackLow`). Written out by a macro, so the
statements checked by `#rfc_acceptance` name no package definition. -/
local macro "reachOf⟦" c:term "⟧" : term =>
  `(if (conn.Incarnation.send (conn.Conn.incarnation $c)).iss.val <
      (conn.Incarnation.send (conn.Conn.incarnation $c)).una.val
    then min (conn.Incarnation.send (conn.Conn.incarnation $c)).max_window.val
      ((conn.Incarnation.send (conn.Conn.incarnation $c)).una.val -
        ((conn.Incarnation.send (conn.Conn.incarnation $c)).iss.val + 1))
    else (conn.Incarnation.send (conn.Conn.incarnation $c)).max_window.val)

private theorem reach_lt {B E : Type} (c : conn.Conn B E)
    (hM : c.incarnation.send.max_window.val < 1073741824) : reachOf⟦c⟧ < 1073741824 := by
  split <;> omega

private theorem una_sub_reach {B E : Type} (c : conn.Conn B E)
    (hU : 4294967296 ≤ c.incarnation.send.una.val)
    (hM : c.incarnation.send.max_window.val < 1073741824) :
    c.incarnation.send.una.val - reachOf⟦c⟧ = TcpEffect.ackLow c := by
  unfold TcpEffect.ackLow
  split <;> omega

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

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

theorem enter_sack_ack_storage (x d : conn.Conn B E) (ece ended : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]
    · split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨capped, capRun, h⟩ := bind_ok_inv h
          have capStorage : ackReceiveStorage full capped = ackReceiveStorage full x := by
            unfold arrive.Conn.cap_successive_loss at capRun
            split at capRun
            · rw [← ok_inj capRun]
            · iterate 3 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
              obtain ⟨⟨_, _⟩, _, capRun⟩ := bind_ok_inv capRun
              simp only [uncurry_apply_pair] at capRun
              iterate 2 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
              rw [← ok_inj capRun]
          obtain ⟨limited, limitRun, h⟩ := bind_ok_inv h
          have limitStorage : ackReceiveStorage full limited = ackReceiveStorage full x := by
            split at limitRun
            · obtain ⟨_, _, limitRun⟩ := bind_ok_inv limitRun
              rw [← ok_inj limitRun]; exact capStorage
            · rw [← ok_inj limitRun]; exact capStorage
          obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
          have clearStorage : ackReceiveStorage full cleared = ackReceiveStorage full x := by
            rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
            simp only [lift, bind_ok] at clearRun
            split at clearRun <;> rw [← ok_inj clearRun] <;> exact limitStorage
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨budget, budgetRun, h⟩ := bind_ok_inv h
          replace h := (sack_entry_refresh iR iM eR eM budget x.incarnation.send.max x.incarnation.send.una).symm.trans h
          exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h).trans
            ((init_recovery_budget_ack_storage iR iM eR eM full _ _ _ _ _ budgetRun).trans clearStorage)
  · rw [← ok_inj h]

end ackcheck

section resets
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row state after a reset, including a saved TIME-WAIT deadline. A
passive SYN-RECEIVED row goes back to LISTEN only while the user has not
called CLOSE: no FIN is queued or sent. -/
def resetStateAfter (c : conn.Conn B E) : conn.State :=
  let restored := (c.reopen.saved.map (fun saved =>
    TcpLayerTier1.restoredTimeWaitState saved c.now)).getD .Closed
  match c.incarnation.state, c.incarnation.opened with
  | .SynReceived, .Passive =>
    if c.reopen.from_tw && c.reopen.saved.isSome then restored
    else if (match c.incarnation.send.fin with | .None => true | _ => false) then .Listen else .Closed
  | .SynReceived, .Active =>
    if c.reopen.from_tw && c.reopen.saved.isSome then restored else .Closed
  | _, _ => .Closed

theorem reset_state (y d : conn.Conn B E) (h : arrive.Conn.reset iR iM eR eM y = ok d) :
    d.incarnation.state = resetStateAfter y := by
  unfold resetStateAfter
  cases (TcpLayerReset.reset_effect iR iM eR eM y d).mp h with
  | timeWait synRcvd fromTw hasSaved restore =>
    have present : y.reopen.saved.isSome = true :=
      Library.ok_inj ((TcpLayerTier1.reopen_has_saved_eq _).symm.trans hasSaved)
    obtain ⟨saved, selected⟩ := Option.isSome_iff_exists.mp present
    have state := TcpLayerTier1.restore_time_wait_at_state iR iM eR eM y d y.now saved selected restore
    cases hop : y.incarnation.opened <;> simp [synRcvd, hop, fromTw, state, selected]
  | listen synRcvd hasSaved notRestored back listen refresh =>
    obtain ⟨-, refreshed, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ refresh
    have present := Library.ok_inj ((TcpLayerTier1.reopen_has_saved_eq _).symm.trans hasSaved)
    subst present
    have returns : TcpLayerReturnsToListen.returnsToListen y = true :=
      Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM y).symm.trans back)
    obtain ⟨passive, noFin⟩ := (TcpLayerReturnsToListen.returnsToListen_iff y).mp returns
    refine refreshed.trans ((passive_back_to_listen_state iR iM eR eM _ _ listen).trans ?_)
    simp [synRcvd, passive, notRestored, noFin]
  | close hasSaved notRestored stays notBack closeRow _ _ _ _ refresh =>
    obtain ⟨-, refreshed, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ refresh
    have present := Library.ok_inj ((TcpLayerTier1.reopen_has_saved_eq _).symm.trans hasSaved)
    have backEq := Library.ok_inj
      ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM y).symm.trans stays)
    subst present backEq
    refine refreshed.trans ((TcpLayerTier1.close_row_fields iR iM eR eM _ _ closeRow).1.trans ?_)
    cases hst : y.incarnation.state
    case SynReceived =>
      have notRestored' : (y.reopen.from_tw && y.reopen.saved.isSome) = false := by
        simpa [hst, TcpLayerStateRead.synReceived] using notRestored
      have notBack' : TcpLayerReturnsToListen.returnsToListen y = false := by
        simpa [hst, TcpLayerStateRead.synReceived] using notBack
      cases opened : y.incarnation.opened with
      | Active => simp [notRestored']
      | Passive =>
        cases fin : y.incarnation.send.fin with
        | None =>
          have back := (TcpLayerReturnsToListen.returnsToListen_iff y).mpr ⟨opened, fin⟩
          rw [notBack'] at back; cases back
        | Queued => simp [notRestored']
        | Sent _ => simp [notRestored']
    all_goals first | rfl | simp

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
    have hdiff : (UInt32.ofNat seq.val - rcvNxt).toNat = dist y.incarnation.recv.next.val seq.val := by
      simp only [rcvNxt, UInt32.toNat_sub, ofNat32, Nat.mod_eq_of_lt hsq_lt, dist]
      omega
    have hdist_lt : dist y.incarnation.recv.next.val seq.val < 4294967296 := by
      unfold dist; omega
    have hinw_iff :
        (decide (y.incarnation.recv.next ≤ p) && decide (p < core.num.U64.wrapping_add y.incarnation.recv.next W)) = true ↔
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      change (y.incarnation.recv.next.val ≤ p.val ∧ p.val < (core.num.U64.wrapping_add y.incarnation.recv.next W).val) ↔ _
      rw [hsum, hWv, hpv, hdiff]
      simp only [TcpProtoSpec.rstInCurrentWindow, zero_add]
      unfold lifted
      have hd_ne : dist y.incarnation.recv.next.val seq.val ≠ 0 := by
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

private theorem syn_on_crossing_mask (flags : U8)
    (selected : flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)) :
    (TcpProtoSpec.Flags.ofNat flags.val).syn = true := by
  have bit := congrArg (fun x : U8 => x.val.testBit 1) selected
  have mask : (arrive.SYN ||| arrive.ACK).val.testBit 1 = true := by
    have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
      simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]
    rw [bits]
    decide
  simpa only [TcpProtoSpec.Flags.ofNat, UScalar.val_and, Nat.testBit_and, mask, Bool.and_true] using bit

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

/-- The general path `arrive_open_general` satisfies the full RFC arrival
theorem. -/
theorem arrive_open_general_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok sg)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hU : 4294967296 ≤ c.incarnation.send.una.val) (hU2 : c.incarnation.send.una.val < 2 ^ 62)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hN2 : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + 1073741824)
    (hM : c.incarnation.send.max_window.val < 1073741824)
    (hsent : c.incarnation.state = .SynReceived → c.incarnation.send.max ≠ c.incarnation.send.iss)
    (h : arrive.Conn.arrive_open_general iR iM eR eM c sg bytes = ok (reply, c')) :
    let rcvNxt := UInt32.ofNat c.incarnation.recv.next.val
    let rcvWnd := c.incarnation.recv.edge.val - c.incarnation.recv.next.val
    let negotiated : Bool := match c.incarnation.agreed.stamps with | .On => true | .Off => false
    let tsVal : Option UInt32 := if negotiated then s.tsValues.head?.map (·.1) else none
    let ts : TcpProtoSpec.TsState :=
      { tsRecent := UInt32.ofNat c.incarnation.ts_recent.val,
        tsRecentValid := decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs),
        lastAckSent := UInt32.ofNat c.incarnation.last_ack_sent.val }
    let verdict := (TcpProtoSpec.paws ts s tsVal (TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s)).1
    let f := s.header.flags
    let una := UInt32.ofNat c.incarnation.send.una.val
    let nxt := UInt32.ofNat c.incarnation.send.max.val
    let synReceived : Bool := match c.incarnation.state with | .SynReceived => true | _ => false
    let skip := (rcvNxt - s.header.seq).toNat
    let cap : Nat := if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
      then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip
    let pacedNow : Bool :=
      decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
    let syncedNonTw : Bool := match c.incarnation.state with
      | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck => true
      | _ => false
    let oowPaceable : Bool := (f.syn && syncedNonTw) || (s.data.isEmpty && !f.syn && !f.fin)
    let oowPaced : Bool := oowPaceable && pacedNow
    let cPacedOow : conn.Conn B E :=
      if oowPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let challenge : conn.Conn B E :=
      if oowPaced then cPacedOow else { cPacedOow with incarnation.ack_owed := true, owes := true }
    let ackPaceable : Bool := s.data.isEmpty && !f.syn && !f.fin
    let ackPaced : Bool := ackPaceable && pacedNow
    let cPacedAck : conn.Conn B E :=
      if ackPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let rejected : Result (conn.Conn B E) :=
      if verdict = .outsideWindow ∧ sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
      else ok challenge
    let resetState : conn.State := resetStateAfter c
    let restart : Prop := c.incarnation.state = .TimeWait ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) ∧ f.fin = true ∧
      f.syn = false ∧ c.incarnation.recv.fin = true ∧
      s.header.seq + UInt32.ofNat s.data.length + 1 = rcvNxt
    let zwAllow : Prop := rcvWnd = 0 ∧ f.syn = false ∧
      ((s.header.seq = rcvNxt ∧ (f.ack = true ∨ f.urg = true)) ∨
        (s.header.seq = rcvNxt + 1 ∧ f.ack = true)) ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true)
    TcpProtoSpec.PawsTsInput negotiated s tsVal ∧
    (verdict ≠ .accept → f.rst = false → ¬ zwAllow → reply = .None ∧
      (restart → conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ restart → rejected = ok c')) ∧
    (f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c)) ∧
    (f.rst = false → f.syn = true →
      ¬ (c.incarnation.state = .SynReceived ∧ ((c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) ∨ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true))) →
      reply = .None ∧
        (verdict ≠ .accept → rejected = ok c') ∧
        (verdict = .accept →
          ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
            (if c1.incarnation.ack_owed then
               (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                  (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
                else ok { c1 with owes := true })
             else ok c1) = ok c')) ∧
    (verdict = .accept → f.rst = false → f.syn = true → c.incarnation.state = .SynReceived →
      ((c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) ∨ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true)) →
      reply = .None ∧ c'.incarnation.state = resetState) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .replyAck →
      reply = .None ∧
        c' = if ackPaced then
          { cPacedAck with owes := cPacedAck.incarnation.ack_owed || cPacedAck.owes }
        else
          { cPacedAck with incarnation.ack_owed := true, owes := true }) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true → c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt reachOf⟦c⟧ s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes }) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0)) := by
  intro rcvNxt rcvWnd negotiated tsVal ts verdict f una nxt synReceived skip cap
    pacedNow syncedNonTw oowPaceable oowPaced cPacedOow challenge ackPaceable ackPaced cPacedAck
    rejected resetState restart zwAllow
  -- What the octets are.
  obtain ⟨hseq, hack, hfl, hdl, hoff, hmax, hts⟩ := decode_facts net bytes s d hdec hd
  obtain ⟨gseq, gack, gfl, -, gat, gtext, goff, gst⟩ := seg_of_facts d _ sg hsg
  have hbl : (Slice.len bytes).val = bytes.length := by simp
  rw [hbl] at gtext goff
  rw [← gseq] at hseq
  rw [← gack] at hack
  rw [← gfl] at hfl
  have hdl' : s.data.length = sg.text.val := by rw [hdl, gtext]
  have htext : sg.text.val < 65536 := by omega
  have hts' : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head? := by
    rw [gst, ← hts, Option.map_map]; rfl
  have hseqn : s.header.seq.toNat = sg.seq.val := by
    rw [hseq]; exact UInt32.toNat_ofNat_of_lt' (by have := sg.seq.hBounds; simpa using this)
  have hrst : f.rst = (TcpProtoSpec.Flags.ofNat sg.flags.val).rst := by simp only [f, hfl]
  have hsyn : f.syn = (TcpProtoSpec.Flags.ofNat sg.flags.val).syn := by simp only [f, hfl]
  have hackb : f.ack = (TcpProtoSpec.Flags.ofNat sg.flags.val).ack := by simp only [f, hfl]
  have hfin : f.fin = (TcpProtoSpec.Flags.ofNat sg.flags.val).fin := by simp only [f, hfl]
  have hurg : f.urg = (TcpProtoSpec.Flags.ofNat sg.flags.val).urg := by simp only [f, hfl]
  have hcwr : f.cwr = (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr := by simp only [f, hfl]
  have hseqeq : s.header.seq = rcvNxt ↔ sg.seq.val = c.incarnation.recv.next.val % 4294967296 := by
    rw [hseq, ofNat32_eq, Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simpa using this)]
  -- The first checks' values.
  obtain ⟨L, hL, hLv⟩ := ok_of_spec (segment_length_spec sg (by omega))
  have hLs : s.segLen = L.val := by
    rw [hLv, TcpProtoSpec.Segment.segLen, hdl', hfl]
  obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM c
  have hLle : L.val ≤ sg.text.val + 2 := by rw [hLv]; split <;> split <;> omega
  have hacc := TcpLayerAcceptable.acceptable_rfc c.incarnation.recv.next W sg.seq L s hB hB2
    (by rw [hWv]; exact hW) (by omega) hseqn hLs
  rw [hWv] at hacc
  obtain ⟨pSeq, hpSeq, hpSeqv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sg.seq hB2)
  have hsentEq : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    syn_ack_unsent_false iR iM eR eM c (by
      by_cases hs : c.incarnation.state = .SynReceived
      · exact Or.inr (hsent hs)
      · exact Or.inl hs)
  rw [TcpEffect.arrive_open_general_eq] at h
  have run := (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes _ _ false
    reply c').mp h
  have rstSet (read : arrive.has sg.flags arrive.RST = ok true) : f.rst = true := by
    rw [hrst]; exact ok_inj ((has_rst sg.flags).symm.trans read)
  have rstClear (read : arrive.has sg.flags arrive.RST = ok false) : f.rst = false := by
    rw [hrst]; exact ok_inj ((has_rst sg.flags).symm.trans read)
  -- Unconditional RFC 5961 §3.2 + RFC 9293 §3.4 MUST-66 reset check (runs before PAWS/acceptable).
  have rst_rfc : f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c) := by
    intro hr
    obtain ⟨hreply, hd1⟩ : reply = .None ∧ arrive.Conn.arrive_reset iR iM eR eM c sg.seq = ok c' := by
      match run with
      | .reset (reset := reset) .. => exact ⟨rfl, reset⟩
      | .unacceptable (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .syn (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .noAck (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .beforeSynAck (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .stopped (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .go (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
    obtain ⟨a1, a2, a3⟩ := arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hd1
    rw [← hseq] at a2 a3
    exact ⟨hreply, fun hs => a1 (hseqeq.mp hs), fun hs hw => a2 (fun x => hs (hseqeq.mpr x)) hw,
      fun hs hnw => a3 (fun x => hs (hseqeq.mpr x)) hnw⟩
  have hpv0 := paws_value negotiated c.incarnation.ts_recent sg s hfl hts'
  set P : Bool := (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else match c.incarnation.agreed.stamps with
          | .Off => false
          | .On => match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs))
    with hP
  have hpv : P = true ↔ (f.rst = false ∧ ts.tsRecentValid = true ∧
      ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
    have hP_split : P = ((if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
          else if negotiated then (match sg.stamps with
              | none => false
              | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val))
            else false) && ts.tsRecentValid) := by
      rw [hP]
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
      · cases hs : c.incarnation.agreed.stamps
        · simp [negotiated, hs]
        · cases sg.stamps <;> simp [negotiated, hs, ts]
      · simp
    rw [hP_split, Bool.and_eq_true, hpv0]
    exact ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
  set inW := TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s with hinW
  have hacc_iff : verdict = .accept ↔ (P || !inW) = false := by
    have e := paws_accept_gen ts s tsVal inW
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false']
    exact bool_logic _ _ _ _ _ hpv e
  have houtside : verdict = .outsideWindow ↔ inW = false ∧ P = false := by
    change (TcpProtoSpec.paws ts s tsVal inW).1 = .outsideWindow ↔ _
    have allowed : P = false ↔ ¬ (f.rst = false ∧ ts.tsRecentValid = true ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      rw [Bool.eq_false_iff]
      exact not_congr hpv
    rw [paws_outside, allowed]
  set sat1 : U64 := core.num.U64.saturating_add c.incarnation.recv.next 1#u64 with hsat1_def
  have hsat1_val : sat1.val = c.incarnation.recv.next.val + 1 := by
    rw [hsat1_def, core.num.U64.saturating_add_val_eq]
    have hbound : c.incarnation.recv.next.val + 1 ≤ UScalar.max .U64 := by scalar_tac
    have h1 : (1#u64).val = 1 := rfl
    omega
  set zwB : Bool := ((decide (W = 0#u64) && (!f.syn)) &&
      ((decide (pSeq = c.incarnation.recv.next) && (f.ack || f.urg)) ||
       (decide (pSeq = sat1) && f.ack))) with hzwB_def
  have hzwB_iff : f.rst = false → (P = false ∧ zwB = true ↔ zwAllow) := by
    intro hr
    have hW0 : W = 0#u64 ↔ rcvWnd = 0 := by
      constructor
      · intro e; change c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0; rw [← hWv, e]; rfl
      · intro e; change c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0 at e
        exact UScalar.eq_of_val_eq (by rw [hWv, e]; rfl)
    have hp_eq : pSeq = c.incarnation.recv.next ↔ s.header.seq = rcvNxt := by
      have hat := at_next c.incarnation.recv.next.val sg.seq.val hB (by have := sg.seq.hBounds; simpa using this)
      rw [← hpSeqv] at hat
      constructor
      · intro e; exact hseqeq.mpr (hat.mp (congrArg UScalar.val e))
      · intro e; exact UScalar.eq_of_val_eq (hat.mpr (hseqeq.mp e))
    have hp_eq1 : pSeq = sat1 ↔ s.header.seq = rcvNxt + 1 := by
      have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
      constructor
      · intro e
        have hv : pSeq.val = c.incarnation.recv.next.val + 1 := by rw [e, hsat1_val]
        rw [hpSeqv] at hv
        have hm : sg.seq.val = (c.incarnation.recv.next.val + 1) % 4294967296 := by
          unfold lifted dist at hv; split at hv <;> omega
        apply UInt32.toNat_inj.mp
        rw [hseqn, hm]
        simp only [rcvNxt, UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
        omega
      · intro e
        have hv : sg.seq.val = (c.incarnation.recv.next.val + 1) % 4294967296 := by
          have := congrArg UInt32.toNat e
          rw [hseqn] at this
          simp only [rcvNxt, UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow] at this
          omega
        apply UScalar.eq_of_val_eq
        rw [hpSeqv, hsat1_val]
        unfold lifted dist
        have hd : (sg.seq.val + 4294967296 - c.incarnation.recv.next.val % 4294967296) % 4294967296 = 1 := by
          rw [hv]; omega
        rw [hd]; simp
    have hP_f : P = false ↔ ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      constructor
      · intro hp hx; have := hpv.mpr ⟨hr, hx⟩; rw [hp] at this; cases this
      · intro hnx; cases hp : P with
        | false => rfl
        | true => exact absurd (hpv.mp hp).2 hnx
    simp only [hzwB_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      hW0, hp_eq, hp_eq1, hP_f, zwAllow]
    constructor
    · rintro ⟨hp, ⟨hw, hs⟩, hseq_cond⟩
      exact ⟨hw, hs, hseq_cond, hp⟩
    · rintro ⟨hw, hs, hseq_cond, hp⟩
      exact ⟨hp, ⟨hw, hs⟩, hseq_cond⟩
  -- Unpack the non-RST, non-missing-TS path.
  -- What the checks of a run read, in the terms of `rfc/tcp`.
  have readUnsent {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.unsent = false :=
    ok_inj (checks.synAckUnsent.symm.trans hsentEq)
  have readSyn {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.syn = f.syn :=
    (ok_inj (checks.readSyn.symm.trans (has_syn sg.flags))).trans hsyn.symm
  have readAck {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.ack = f.ack :=
    (ok_inj (checks.readAck.symm.trans (has_ack sg.flags))).trans hackb.symm
  have readHit {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.pawsHit = P := by
    have paws : r.paws = P :=
      ok_inj (checks.pawsRejects.symm.trans (paws_rejects_eq iR iM eR eM c sg))
    simp only [TcpEffect.OpenReads.pawsHit, paws, readUnsent checks, Bool.not_false, Bool.and_true]
  have readRejected {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.rejected c.incarnation.recv.next = (P || ((!inW) && (!zwB))) := by
    have length : r.length = L := ok_inj (checks.segmentLength.symm.trans hL)
    have window : r.window = W := ok_inj (checks.receiveWindow.symm.trans hWe)
    have lifted : r.lifted = pSeq := ok_inj (checks.liftSeq.symm.trans hpSeq)
    have acc : r.acceptable = inW := by
      have read := checks.acceptable
      rw [length, window] at read
      exact ok_inj (read.symm.trans hacc)
    have urg : r.urg = f.urg :=
      (ok_inj (checks.readUrg.symm.trans (has_urg sg.flags))).trans hurg.symm
    have zero : r.zeroWindow c.incarnation.recv.next = zwB := by
      simp only [TcpEffect.OpenReads.zeroWindow, window, lifted, readSyn checks, readAck checks, urg,
        hzwB_def, hsat1_def]
    simp only [TcpEffect.OpenReads.rejected, readHit checks, acc, zero]
  have readAcc {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.acceptable = inW := by
    have length : r.length = L := ok_inj (checks.segmentLength.symm.trans hL)
    have window : r.window = W := ok_inj (checks.receiveWindow.symm.trans hWe)
    have read := checks.acceptable
    rw [length, window] at read
    exact ok_inj (read.symm.trans hacc)
  -- Refusal, from the verdict (when non-RST and not zero-window allowance).
  have refused : verdict ≠ .accept → f.rst = false → ¬ zwAllow → reply = .None ∧
      (restart → conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ restart → rejected = ok c') := by
    intro hv hr hnz
    have hG0 : (P || !inW) = true := by
      cases hg : (P || !inW)
      · exact absurd (hacc_iff.mpr hg) hv
      · rfl
    have hG : (P || ((!inW) && (!zwB))) = true := by
      cases hPv : P with
      | true => simp
      | false =>
        rw [hPv, Bool.false_or] at hG0
        have hinF : inW = false := by
          cases hin : inW with
          | false => rfl
          | true => rw [hin] at hG0; cases hG0
        have hzwF : zwB = false := by
          cases hzv : zwB with
          | false => rfl
          | true => exact absurd ((hzwB_iff hr).mp ⟨hPv, hzv⟩) hnz
        simp [hinF, hzwF]
    have turned {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
        (accepted : r.rejected c.incarnation.recv.next = false) : False := by
      rw [readRejected checks, hG] at accepted
      cases accepted
    match run with
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (r := r) (paced := paced) (row0 := row0) (row1 := row1) (checks := checks)
        (pacing := pacing) (answer := answer) (after := after) .. =>
      have hlen : r.length = L := ok_inj (checks.segmentLength.symm.trans hL)
      have hsyn_r : r.syn = f.syn := readSyn checks
      have hL0 : L.val = 0 ↔ (s.data.isEmpty && !f.syn && !f.fin) = true := by
        rw [← hLs]
        unfold TcpProtoSpec.Segment.segLen
        cases hde : s.data with
        | nil => cases f.syn <;> cases f.fin <;> simp
        | cons _ _ => cases f.syn <;> cases f.fin <;> simp
      have hpl0 : (r.pacedLength c.incarnation.state).val = 0 ↔ oowPaceable = true := by
        unfold TcpEffect.OpenReads.pacedLength
        have hsync : TcpEffect.isSyncedNonTw c.incarnation.state = syncedNonTw := by
          unfold TcpEffect.isSyncedNonTw; rfl
        rw [hsyn_r, hsync, hlen]
        cases hss : (f.syn && syncedNonTw)
        · simp only [oowPaceable, hss, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          exact hL0
        · simp only [oowPaceable, hss, Bool.true_or, ↓reduceIte]; simp
      rw [TcpEffect.invalid_ack_paced_eq] at pacing
      unfold TcpEffect.invalidAckPacedRow at pacing
      have hrow1_eq : row1 = challenge := by
        have hp_eq : TcpEffect.invalidAckWithinPace c = pacedNow := rfl
        by_cases hpos : r.pacedLength c.incarnation.state > 0#u64
        · have hne0 : (r.pacedLength c.incarnation.state).val ≠ 0 := by
            have : 0 < (r.pacedLength c.incarnation.state).val := hpos; omega
          have hoowF : oowPaceable = false := Bool.eq_false_iff.mpr (fun ht => hne0 (hpl0.mpr ht))
          rw [ite_eq_left hpos] at pacing
          obtain ⟨hpaced_eq, hrow0_eq⟩ := Prod.mk.inj (ok_inj pacing)
          rw [answer, ← hpaced_eq, ← hrow0_eq]
          simp [TcpEffect.ackOwed, challenge, oowPaced, cPacedOow, hoowF]
        · have heq0 : (r.pacedLength c.incarnation.state).val = 0 := by
            have : ¬ 0 < (r.pacedLength c.incarnation.state).val := hpos; omega
          have hoowT : oowPaceable = true := hpl0.mp heq0
          rw [ite_eq_right hpos, hp_eq] at pacing
          cases hpnow : pacedNow
          · simp only [hpnow, Bool.false_eq_true, ↓reduceIte] at pacing
            obtain ⟨hpaced_eq, hrow0_eq⟩ := Prod.mk.inj (ok_inj pacing)
            rw [answer, ← hpaced_eq, ← hrow0_eq]
            simp [TcpEffect.ackOwed, challenge, oowPaced, cPacedOow, hoowT, hpnow]
          · simp only [hpnow, ↓reduceIte] at pacing
            obtain ⟨hpaced_eq, hrow0_eq⟩ := Prod.mk.inj (ok_inj pacing)
            rw [answer, ← hpaced_eq, ← hrow0_eq]
            simp [TcpEffect.ackOwed, challenge, oowPaced, cPacedOow, hoowT, hpnow]
      have hit := readHit checks
      match after with
      | .paws (hit := hit') .. =>
        have hp : P = true := hit.symm.trans hit'
        have hnr : ¬ restart := fun x => x.2.1 (hpv.mp hp).2
        have hnot : verdict ≠ .outsideWindow := fun v => by
          rw [hp] at houtside
          exact Bool.noConfusion (houtside.mp v).2
        refine ⟨rfl, fun x => absurd x hnr, fun _ => ?_⟩
        simp only [rejected, hnot, false_and, ↓reduceIte]
        rw [hrow1_eq]
      | .crossing (row2 := row2) (miss := miss) (synAck := mask) (crossed := crossed)
          (timeWait := timeWait) .. =>
        rw [hrow1_eq] at crossed
        have hpf : P = false := hit.symm.trans miss
        have hinF : inW = false := by
          rw [hpf, Bool.false_or] at hG
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG
          exact hG.1
        have hout : verdict = .outsideWindow := houtside.mpr ⟨hinF, hpf⟩
        have syn := syn_on_crossing_mask sg.flags mask
        have synFlag : f.syn = true := hsyn.trans syn
        have hnr : ¬ restart := fun r => Bool.noConfusion (synFlag.symm.trans r.2.2.2.1)
        obtain rfl := ok_inj (timeWait.symm.trans
          (time_wait_again_of_syn iR iM eR eM row2 sg.flags sg.seq sg.text syn))
        refine ⟨rfl, fun x => absurd x hnr, fun _ => ?_⟩
        simp only [rejected, hout, mask, true_and, ↓reduceIte]
        exact crossed
      | .outside (miss := miss) (notSynAck := mask) (timeWait := timeWait) .. =>
        rw [hrow1_eq] at timeWait
        have hpf : P = false := hit.symm.trans miss
        have hinF : inW = false := by
          rw [hpf, Bool.false_or] at hG
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG
          exact hG.1
        have hout : verdict = .outsideWindow := houtside.mpr ⟨hinF, hpf⟩
        have hch_recv : challenge.incarnation.recv = c.incarnation.recv := by
          dsimp only [challenge, cPacedOow]; split <;> split <;> rfl
        have hch_st : challenge.incarnation.state = c.incarnation.state := by
          dsimp only [challenge, cPacedOow]; split <;> split <;> rfl
        have hch_now : challenge.now = c.now := by
          dsimp only [challenge, cPacedOow]; split <;> split <;> rfl
        obtain ⟨t1, t2⟩ := time_wait_again_eq iR iM eR eM challenge _ sg.flags sg.seq sg.text
          (by rw [hch_recv]; exact hB2) timeWait
        have hne : ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
          intro x
          have := hpv.mpr ⟨hr, x⟩
          rw [hpf] at this
          exact absurd this (by simp)
        have hiff : restart ↔ (challenge.state = .TimeWait ∧
            (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
            (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∧ challenge.recv.fin = true ∧
            lifted challenge.recv.next.val sg.seq.val + sg.text.val + 1 = challenge.recv.next.val) := by
          dsimp only [conn.Conn.state, conn.Conn.recv]
          rw [hch_st, hch_recv]
          constructor
          · rintro ⟨a, -, b, b2, d, e'⟩
            refine ⟨a, by rw [← hfin]; exact b, by rw [← hsyn]; exact b2, d, ?_⟩
            rw [hseq, hdl'] at e'
            exact (fin_again_iff _ _ _ hB (by have := sg.seq.hBounds; simpa using this) htext).mpr e'
          · rintro ⟨a, b, b2, d, e'⟩
            refine ⟨a, hne, by rw [hfin]; exact b, by rw [hsyn]; exact b2, d, ?_⟩
            rw [hseq, hdl']
            exact (fin_again_iff _ _ _ hB (by have := sg.seq.hBounds; simpa using this) htext).mp e'
        refine ⟨rfl, fun hre => by rw [← hch_now]; exact t1 (hiff.mp hre), fun hre => ?_⟩
        simp only [rejected, hout, mask, and_false, ↓reduceIte]
        rw [t2 (fun x => hre (hiff.mpr x))]
    | .syn (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .noAck (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .beforeSynAck (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .stopped (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .go (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
  have accepted_parts : verdict = .accept → P = false ∧ inW = true := by
    intro hv
    have h0 := hacc_iff.mp hv
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h0
    exact h0
  -- On an accepted segment the run is not turned away.
  have passes (hv : verdict = .accept) {r : TcpEffect.OpenReads}
      (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (rejected : r.rejected c.incarnation.recv.next = true) : False := by
    obtain ⟨hPf, hinT⟩ := accepted_parts hv
    rw [readRejected checks, hPf, hinT] at rejected
    simp at rejected
  have syn_acc : verdict = .accept → f.rst = false → f.syn = true →
      ((c.incarnation.state = .SynReceived ∧ ((c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) ∨ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true))) →
        reply = .None ∧ c'.incarnation.state = resetState) ∧
      (¬ (c.incarnation.state = .SynReceived ∧ ((c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) ∨ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true))) →
        reply = .None ∧
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          (if c1.incarnation.ack_owed then
             (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
              else ok { c1 with owes := true })
           else ok c1) = ok c') := by
    intro hv hr hs
    have synSet {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
        (noSyn : r.syn = false) : False := by
      rw [readSyn checks, hs] at noSyn
      cases noSyn
    obtain ⟨rfl, hsh⟩ : reply = .None ∧ arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c' := by
      match run with
      | .syn (openSyn := openSyn) .. => exact ⟨rfl, openSyn⟩
      | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
      | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
      | .noAck (checks := checks) (noSyn := noSyn) .. => exact (synSet checks noSyn).elim
      | .beforeSynAck (checks := checks) (noSyn := noSyn) .. => exact (synSet checks noSyn).elim
      | .stopped (checks := checks) (noSyn := noSyn) .. => exact (synSet checks noSyn).elim
      | .go (checks := checks) (noSyn := noSyn) .. => exact (synSet checks noSyn).elim
    have challenge_ite : ∀ r, TcpLayerArriveOpenSyn.Challenge iR iM eR eM c sg r →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          (if c1.incarnation.ack_owed then
             (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
              else ok { c1 with owes := true })
           else ok c1) = ok r := by
      intro r run
      cases run with
      | withheld owe notOwed => exact ⟨_, owe, by simp [notOwed]⟩
      | bare owe owed noAck =>
        rw [TcpLayerArrive.has_ack] at noAck
        exact ⟨_, owe, by simp [owed, Library.ok_inj noAck]⟩
      | acked owe owed ack crossing =>
        rw [TcpLayerArrive.has_ack] at ack
        exact ⟨_, owe, by simp [owed, Library.ok_inj ack, crossing]⟩
    cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg _).mp hsh with
    | timeWait synRcvd fromTw hasSaved restore =>
      have present : c.reopen.saved.isSome = true :=
        Library.ok_inj ((TcpLayerTier1.reopen_has_saved_eq _).symm.trans hasSaved)
      refine ⟨fun _ => ⟨rfl, ?_⟩, fun hn => (hn ⟨synRcvd, Or.inr ⟨fromTw, present⟩⟩).elim⟩
      obtain ⟨saved, selected⟩ := Option.isSome_iff_exists.mp present
      rw [TcpLayerTier1.restore_time_wait_at_state iR iM eR eM _ _ c.now saved selected restore]
      cases opened : c.incarnation.opened <;>
        simp [resetState, resetStateAfter, synRcvd, opened, fromTw, selected]
    | listen synRcvd hasSaved notRestored back listen =>
      have present := Library.ok_inj ((TcpLayerTier1.reopen_has_saved_eq _).symm.trans hasSaved)
      subst present
      have returns : TcpLayerReturnsToListen.returnsToListen c = true :=
        Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c).symm.trans back)
      obtain ⟨passive, noFin⟩ := (TcpLayerReturnsToListen.returnsToListen_iff c).mp returns
      refine ⟨fun _ => ⟨rfl, ?_⟩, fun hn => (hn ⟨synRcvd, Or.inl ⟨passive, noFin⟩⟩).elim⟩
      rw [passive_back_to_listen_state iR iM eR eM _ _ listen]
      simp [resetState, resetStateAfter, synRcvd, passive, notRestored, noFin]
    | synRcvdChallenge synRcvd hasSaved notRestored stays challenge =>
      have present := Library.ok_inj ((TcpLayerTier1.reopen_has_saved_eq _).symm.trans hasSaved)
      subst present
      have stays' : TcpLayerReturnsToListen.returnsToListen c = false :=
        Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c).symm.trans stays)
      refine ⟨fun ⟨_, hp⟩ => ?_, fun _ => ⟨rfl, challenge_ite _ challenge⟩⟩
      rcases hp with hp | ⟨fromTw, present⟩
      · have back := (TcpLayerReturnsToListen.returnsToListen_iff c).mpr hp
        rw [stays'] at back; cases back
      · simp [fromTw, present] at notRestored
    | openChallenge notSynRcvd challenge =>
      exact ⟨fun hp => absurd hp.1 notSynRcvd, fun _ => ⟨rfl, challenge_ite _ challenge⟩⟩
  have ack_off : verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c := by
    intro hv hr hs ha
    have ackClear {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
        (ack : r.ack = true) : False := by
      rw [readAck checks, ha] at ack
      cases ack
    match run with
    | .noAck .. => exact ⟨rfl, rfl⟩
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
    | .syn (checks := checks) (syn := syn) .. => rw [readSyn checks, hs] at syn; cases syn
    | .beforeSynAck (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
    | .stopped (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
    | .go (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hsa : s.header.ack = UInt32.ofNat sg.ack.val := hack
  have ack_sync : verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .replyAck →
      reply = .None ∧
        c' = if ackPaced then
          { cPacedAck with owes := cPacedAck.incarnation.ack_owed || cPacedAck.owes }
        else
          { cPacedAck with incarnation.ack_owed := true, owes := true } := by
    intro hv hr hs ha hact
    have hout : ¬ (TcpEffect.ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) := by
      rw [hsa] at hact
      cases hsr : synReceived
      · rw [hsr, ackAction_sync _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM] at hact
        intro hin; simp [hin] at hact
      · rw [hsr, ackAction_synReceived _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM] at hact
        intro hin; simp [hin] at hact; split at hact <;> simp at hact
    have hhasLen : TcpEffect.segHasLen sg = !ackPaceable := by
      unfold TcpEffect.segHasLen
      simp only [ackPaceable]
      have hsyn_b : ((sg.flags &&& arrive.SYN) != 0#u8) = f.syn := by
        have := has_syn sg.flags; rw [TcpLayerHas.has_eq] at this; exact (ok_inj this).trans hsyn.symm
      have hfin_b : ((sg.flags &&& arrive.FIN) != 0#u8) = f.fin := by
        have := has_fin sg.flags; rw [TcpLayerHas.has_eq] at this; exact (ok_inj this).trans hfin.symm
      have htxt_b : decide (sg.text > 0#usize) = !s.data.isEmpty := by
        have hgt : sg.text > 0#usize ↔ 0 < s.data.length := by
          change 0 < sg.text.val ↔ 0 < s.data.length
          rw [hdl']
        cases hd : s.data with
        | nil => simp [hd] at hgt ⊢; exact hgt
        | cons _ _ => simp [hd] at hgt ⊢; exact hgt
      rw [hsyn_b, hfin_b, htxt_b]
      cases s.data.isEmpty <;> cases f.syn <;> cases f.fin <;> rfl
    have hdrop := arrive_ack_drop iR iM eR eM c sg hU2 hout
    unfold arrive.Conn.arrive_ack at hdrop
    match run with
    | .stopped (ackWith := ackWith) .. =>
      rw [hdrop] at ackWith
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackWith)
      refine ⟨rfl, ?_⟩
      unfold TcpEffect.dropBadAckRow
      have hp_eq : TcpEffect.invalidAckWithinPace c = pacedNow := rfl
      rw [hhasLen, hp_eq]
      cases hap : ackPaceable <;> cases hpn : pacedNow <;>
        simp [ackPaced, cPacedAck, hap, hpn]
    | .go (ackWith := ackWith) .. =>
      rw [hdrop] at ackWith
      cases (Prod.mk.inj (ok_inj ackWith)).1
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
    | .syn (checks := checks) (syn := syn) .. => rw [readSyn checks, hs] at syn; cases syn
    | .noAck (checks := checks) (noAck := noAck) .. => rw [readAck checks, ha] at noAck; cases noAck
    | .beforeSynAck (checks := checks) (unsent := unsent) .. => rw [readUnsent checks] at unsent; cases unsent
  have ack_synrcvd : verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt reachOf⟦c⟧ s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes } := by
    intro hv hr hs ha hst hact
    rw [hsa, ackAction_synReceived _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM] at hact
    have hin_out : (TcpEffect.ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) ∧
        ¬ (c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val ∧
          lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) := by
      split at hact
      · rename_i h1
        split at hact
        · cases hact
        · rename_i h2; exact ⟨h1, h2⟩
      · cases hact
    have hrs : arrive.Conn.arrive_ack_with iR iM eR eM c sg
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 =
        ok (.Reset (.Reset sg.ack), c) :=
      arrive_ack_reset iR iM eR eM c sg hU2 hst hin_out.1 hin_out.2
    match run with
    | .stopped (ackWith := ackWith) .. =>
      rw [hrs] at ackWith
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackWith)
      exact ⟨⟨sg.ack, rfl, hsa.symm⟩, rfl⟩
    | .go (ackWith := ackWith) .. =>
      rw [hrs] at ackWith
      cases (Prod.mk.inj (ok_inj ackWith)).1
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
    | .syn (checks := checks) (syn := syn) .. => rw [readSyn checks, hs] at syn; cases syn
    | .noAck (checks := checks) (noAck := noAck) .. => rw [readAck checks, ha] at noAck; cases noAck
    | .beforeSynAck (checks := checks) (unsent := unsent) .. => rw [readUnsent checks] at unsent; cases unsent
  have text_taken : verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0) := by
    intro hv hr hs ha hst hact hle hsk
    rw [hsa] at hact
    have hsr : c.incarnation.state = .SynReceived → c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
      intro e
      have hsyn' : synReceived = true := by simp only [synReceived, e]
      rw [hsyn', ackAction_synReceived _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM] at hact
      split at hact
      · split at hact
        · assumption
        · simp at hact
      · simp at hact
    have hsy : c.incarnation.state ≠ .SynReceived →
        TcpEffect.ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
      intro e
      have hsyn' : synReceived = false := by
        show (match c.incarnation.state with | .SynReceived => true | _ => false) = false
        cases hc : c.incarnation.state <;> first | rfl | exact absurd hc e
      rw [hsyn', ackAction_sync _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM] at hact
      split at hact
      · assumption
      · simp at hact
    obtain ⟨-, hinT⟩ := accepted_parts hv
    have hWndPos : 0 < c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
      by_contra h0
      have hwz : rcvWnd = 0 := by dsimp [rcvWnd]; omega
      have hsegl_ne : s.segLen ≠ 0 := by
        unfold TcpProtoSpec.Segment.segLen; omega
      have hacc_f : TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s = false := by
        unfold TcpProtoSpec.acceptableWith
        simp [hsegl_ne, hwz]
      rw [hinW] at hinT
      rw [hacc_f] at hinT
      cases hinT
    -- The `Go` tail of the run: the ACK row `c1`, `heard`, the TSopt step to `c_ts`, the
    -- ECN step (no CE mark on this path), and the text from `c2` to `c3`.
    obtain ⟨st0, c1, c_h, c_ts, c3, cwr, hc1, hc_h, stampRun, hc3, hc'recv⟩ :
        ∃ st0 c1 c_h c_ts c3 cwr,
          arrive.Conn.arrive_ack_with iR iM eR eM c sg
            (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (st0, c1) ∧
          alive.Conn.heard iR iM eR eM c1 c1.now = ok c_h ∧
          TcpEffect.GoStamp iR iM eR eM c_h sg inW c_ts ∧
          arrive.Conn.arrive_text iR iM eR eM
            { c_ts with incarnation.ecn := TcpEffect.ecnCleared c_ts cwr } sg bytes = ok c3 ∧
          c'.incarnation.recv = c3.incarnation.recv := by
      match run with
      | .go (checks := checks) (ackWith := ackWith) (tail := tail) .. =>
        have acc := readAcc checks
        match tail with
        | .run (row5 := row5) (heard := heard) (stamp := stamp) (mark := mark) (text := text)
            (owes := owes) .. =>
        match mark with
        | .marked (ce_ := ce_) .. => cases ce_
        | .unmarked .. =>
          rw [acc] at stamp owes
          refine ⟨_, _, _, _, _, _, ackWith, heard, stamp, text, ?_⟩
          have kept : (TcpEffect.answerOutside inW row5).incarnation.recv = row5.incarnation.recv := by
            unfold TcpEffect.answerOutside
            split
            · rfl
            · cases row5.incarnation.state <;> rfl
          refine Eq.trans ?_ kept
          match owes with
          | .closed .. => rfl
          | .live .. => split <;> rfl
      | .stopped (ackWith := ackWith) (notGo := notGo) .. =>
        exact absurd (arrive_ack_go iR iM eR eM c sg _ _ hU2 hst hsr hsy ackWith).1 notGo
      | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
      | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
      | .syn (checks := checks) (syn := syn) .. => rw [readSyn checks, hs] at syn; cases syn
      | .noAck (checks := checks) (noAck := noAck) .. => rw [readAck checks, ha] at noAck; cases noAck
      | .beforeSynAck (checks := checks) (unsent := unsent) .. => rw [readUnsent checks] at unsent; cases unsent
    obtain ⟨g1, g2, g3, gBuf, gEarly⟩ := arrive_ack_go iR iM eR eM c sg st0 c1 hU2 hst hsr hsy hc1
    subst g1
    obtain ⟨hhr, hhs, -, -, heardBuf, heardEarly⟩ := heard_frame iR iM eR eM _ _ _ hc_h
    have hts_rs : c_ts.incarnation.recv = c.incarnation.recv ∧
        (c_ts.incarnation.state = .Established ∨ c_ts.incarnation.state = .FinWait1 ∨
          c_ts.incarnation.state = .FinWait2) ∧
        c_ts.recv_buffer = c.recv_buffer ∧ c_ts.early = c.early := by
      match stampRun with
      | .kept .. => exact ⟨hhr.trans g2, by rw [hhs]; exact g3, heardBuf.trans gBuf, heardEarly.trans gEarly⟩
      | .noted (note := note) .. =>
        obtain ⟨f1, f2, -, -, -, -, -, -, tsBuf, tsEarly⟩ :=
          note_timestamp_full_frame iR iM eR eM _ _ sg note
        exact ⟨f1.trans (hhr.trans g2), by rw [f2, hhs]; exact g3,
          tsBuf.trans (heardBuf.trans gBuf), tsEarly.trans (heardEarly.trans gEarly)⟩
    set c2 : conn.Conn B E := { c_ts with incarnation.ecn := TcpEffect.ecnCleared c_ts cwr }
    have hr2 : c2.incarnation.recv = c.incarnation.recv := hts_rs.1
    have hs2 : c2.incarnation.state = .Established ∨ c2.incarnation.state = .FinWait1 ∨ c2.incarnation.state = .FinWait2 := hts_rs.2.1
    have hb2 : c2.recv_buffer = c.recv_buffer := hts_rs.2.2.1
    have he2 : c2.early = c.early := hts_rs.2.2.2
    have hqlt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hle' : (c.incarnation.recv.next.val % 4294967296 + 4294967296 - sg.seq.val) % 4294967296 < 2147483648 := by
      rw [le32_nat, hseq] at hle
      simp only [rcvNxt, ofNat32, decide_eq_true_eq, Nat.mod_eq_of_lt hqlt] at hle
      exact hle
    obtain ⟨il1, il2⟩ := inorder_lift c.incarnation.recv.next.val sg.seq.val hB hqlt hle'
    have hskv : skip = c.incarnation.recv.next.val - lifted c.incarnation.recv.next.val sg.seq.val := by
      rw [il2]
      simp only [skip, rcvNxt, UInt32.toNat_sub, ofNat32, hseqn]
    have hcap : cap = if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
        then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip := rfl
    rw [hcap, hskv, hdl'] at ⊢
    rw [hskv, hdl'] at hsk
    have hts_ef : c_ts.incarnation.recv_cold.early_fin = c_h.incarnation.recv_cold.early_fin := by
      match stampRun with
      | .kept .. => rfl
      | .noted (note := note) .. => exact (note_timestamp_ef iR iM eR eM _ _ sg note :)
    have hef2 : c2.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      hts_ef.trans ((heard_ef iR iM eR eM _ _ _ hc_h).trans
        (arrive_ack_go_ef iR iM eR eM c sg _ c1 hU2 hst hsr hsy hc1))
    obtain ⟨st, hst', hk⟩ := arrive_text_inorder iR iM eR eM c2 _ sg bytes hs2 (by rw [← hsyn]; exact hs)
      (by rw [hr2]; exact hB2) (by rw [hr2]; exact il1) (by rw [hr2]; exact hsk) htext
      (by rw [hr2]; exact hWndPos) hc3
    have hTC : ∀ a b, takenCount c2 a b = takenCount c a b := fun a b =>
      takenCount_congr c2 c a b (by rw [hr2]) (by rw [hr2]) (by rw [he2]) hef2
    simp only [hTC] at hk
    rw [hb2] at hst' hk
    rw [hr2, he2, hef2] at hk
    refine ⟨st, hst', fun y hy => ?_⟩
    obtain ⟨en, he0, he, hn⟩ := hk y hy
    refine ⟨en, ?_, ?_, ?_⟩
    · rw [hfin]; exact he0
    · rw [hfin]; exact he
    · rw [hc'recv, hfin]; exact hn
  refine ⟨?_, refused, rst_rfc, ?_, fun hv hr hs hst hop => ?_, ack_off, ack_sync,
    ack_synrcvd, text_taken⟩
  · -- RFC 7323 section 3.2: the TSval PAWS reads.
    simp only [TcpProtoSpec.PawsTsInput, tsVal]
    cases negotiated
    · simp
    · simp only [↓reduceIte]
      apply TcpSegmentRfc.choice_of_head
      rw [List.head?_map]
  · intro hr hs hn
    by_cases hv : verdict = .accept
    · obtain ⟨-, r2⟩ := syn_acc hv hr hs
      obtain ⟨r1, r3⟩ := r2 hn
      exact ⟨r1, fun hv' => absurd hv hv', fun _ => r3⟩
    · have hnz : ¬ zwAllow := fun hz => by dsimp only [zwAllow] at hz; rw [hs] at hz; exact absurd hz.2.1 (by decide)
      obtain ⟨r1, -, r3⟩ := refused hv hr hnz
      refine ⟨r1, fun _ => r3 ?_, fun hv' => absurd hv' hv⟩
      rintro ⟨-, -, -, hsy, -⟩
      rw [hs] at hsy
      exact absurd hsy (by simp)
  · obtain ⟨r1, -⟩ := syn_acc hv hr hs
    exact r1 ⟨hst, hop⟩

/-- RFC 9293 section 3.10.7.4 with RFC 7323 section 5.3 and RFC 5961, for
the octets `bytes` that `rfc/tcp` decodes to the segment `s`, decoded by the
translation (`hd`, `hsg`: the steps `Tcp::take` takes) and taken by a row
`c` in SYN-RECEIVED or a synchronized state (`h`, a step that completes; the
theorem does not prove it never panics). With `verdict` the PAWS and
acceptability verdict of `rfc/tcp` (TS.Recent valid, the TSval the first
Timestamps option when timestamps were agreed, Table 6 at RCV.NXT and
RCV.WND):

* the TSval read is one `PawsTsInput` allows;
* the receive-window refusal owes an ACK and can finish timestamp negotiation
  for a qualifying crossing SYN,ACK. In TIME-WAIT, the peer's FIN again
  (FIN, no SYN, the FIN already taken, and SEG.SEQ + SEG.LEN - 1 just before
  RCV.NXT) restarts the 2 MSL timer if PAWS allows it;
* an accepted reset at RCV.NXT is taken (CLOSED, or LISTEN from a passive
  SYN-RECEIVED the user has not closed); one elsewhere is answered with a challenge ACK; for a reset
  with no text (SEG.LEN = 0) this is RFC 5961 section 3.2 as `rfc/tcp`
  states it, the silent drop outside the current window included;
* a SYN, other than in a passive SYN-RECEIVED the user has not closed, is
  answered with a challenge ACK whatever its sequence number (RFC 5961
  section 4); in a passive SYN-RECEIVED the user has not closed an accepted
  SYN returns the row to LISTEN;
* an accepted segment without ACK is dropped;
* in a synchronized state an ACK `ackAction` (with mitigation) answers with
  an ACK is dropped and answered with an ACK; in SYN-RECEIVED one it answers
  with a reset gets `<SEQ=SEG.ACK><CTL=RST>`;
* an ACK `ackAction` processes, in a state that takes text, with text at or
  before RCV.NXT reaching past it: RCV.NXT moves on by the octets taken
  (as many as the text past RCV.NXT, RCV.WND, the receive buffer's room and
  a FIN kept ahead of RCV.NXT allow), over the early text they reach
  (`Runs::reached`), and by one for a FIN when the whole text was taken or
  when RCV.NXT then ends at the kept FIN (RFC 9293 section 3.10.7.4,
  SHLD-31).

Hypotheses, each true of every reachable row: RCV.NXT and SND.UNA are
positions lifted into `[2^32, 2^62)` (`seq.rs`: they start at `CYCLE` plus
the ISN and the row aborts before `LIMIT = 2^62`); RCV.WND is at most
`2^30` and MAX.SND.WND below `2^30` (a window field shifted by at most 14,
RFC 7323 section 2.3); SND.UNA ≤ SND.NXT ≤ SND.UNA + 2^30 (no more than a
window, the SYN and FIN outstanding), SND.NXT being the highest position
sent (`send.max`, rfc/tcp's SND.NXT; `send.next` is where the row resends
from). -/
theorem arrive_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok sg)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hU : 4294967296 ≤ c.incarnation.send.una.val) (hU2 : c.incarnation.send.una.val < 2 ^ 62)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hN2 : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + 1073741824)
    (hM : c.incarnation.send.max_window.val < 1073741824)
    (hsent : c.incarnation.state = .SynReceived → c.incarnation.send.max ≠ c.incarnation.send.iss)
    (h : arrive.Conn.arrive_open iR iM eR eM c sg bytes = ok (reply, c')) :
    let rcvNxt := UInt32.ofNat c.incarnation.recv.next.val
    let rcvWnd := c.incarnation.recv.edge.val - c.incarnation.recv.next.val
    let negotiated : Bool := match c.incarnation.agreed.stamps with | .On => true | .Off => false
    let tsVal : Option UInt32 := if negotiated then s.tsValues.head?.map (·.1) else none
    let ts : TcpProtoSpec.TsState :=
      { tsRecent := UInt32.ofNat c.incarnation.ts_recent.val,
        tsRecentValid := decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs),
        lastAckSent := UInt32.ofNat c.incarnation.last_ack_sent.val }
    let verdict := (TcpProtoSpec.paws ts s tsVal (TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s)).1
    let f := s.header.flags
    let una := UInt32.ofNat c.incarnation.send.una.val
    let nxt := UInt32.ofNat c.incarnation.send.max.val
    let synReceived : Bool := match c.incarnation.state with | .SynReceived => true | _ => false
    let skip := (rcvNxt - s.header.seq).toNat
    let cap : Nat := if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
      then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip
    let pacedNow : Bool :=
      decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
    let syncedNonTw : Bool := match c.incarnation.state with
      | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck => true
      | _ => false
    let oowPaceable : Bool := (f.syn && syncedNonTw) || (s.data.isEmpty && !f.syn && !f.fin)
    let oowPaced : Bool := oowPaceable && pacedNow
    let cPacedOow : conn.Conn B E :=
      if oowPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let challenge : conn.Conn B E :=
      if oowPaced then cPacedOow else { cPacedOow with incarnation.ack_owed := true, owes := true }
    let ackPaceable : Bool := s.data.isEmpty && !f.syn && !f.fin
    let ackPaced : Bool := ackPaceable && pacedNow
    let cPacedAck : conn.Conn B E :=
      if ackPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let rejected : Result (conn.Conn B E) :=
      if verdict = .outsideWindow ∧ sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
      else ok challenge
    let resetState : conn.State :=
      let restored := (c.reopen.saved.map (fun saved =>
        if (saved.timers.time_wait.val ≤ c.now.val ∧ saved.timers.time_wait.val < seq.FAR.val) ∨
            (c.now = seq.FAR ∧ saved.tw_at_far = true) then conn.State.Closed
          else conn.State.TimeWait)).getD .Closed
      match c.incarnation.state, c.incarnation.opened with
      | .SynReceived, .Passive =>
        if c.reopen.from_tw && c.reopen.saved.isSome then restored
        else if (match c.incarnation.send.fin with | .None => true | _ => false) then .Listen else .Closed
      | .SynReceived, .Active =>
        if c.reopen.from_tw && c.reopen.saved.isSome then restored else .Closed
      | _, _ => .Closed
    let restart : Prop := c.incarnation.state = .TimeWait ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) ∧ f.fin = true ∧
      f.syn = false ∧ c.incarnation.recv.fin = true ∧
      s.header.seq + UInt32.ofNat s.data.length + 1 = rcvNxt
    let zwAllow : Prop := rcvWnd = 0 ∧ f.syn = false ∧
      ((s.header.seq = rcvNxt ∧ (f.ack = true ∨ f.urg = true)) ∨
        (s.header.seq = rcvNxt + 1 ∧ f.ack = true)) ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true)
    TcpProtoSpec.PawsTsInput negotiated s tsVal ∧
    (verdict ≠ .accept → f.rst = false → ¬ zwAllow → reply = .None ∧
      (restart → conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ restart → rejected = ok c')) ∧
    (f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c)) ∧
    (f.rst = false → f.syn = true →
      ¬ (c.incarnation.state = .SynReceived ∧ ((c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) ∨ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true))) →
      reply = .None ∧
        (verdict ≠ .accept → rejected = ok c') ∧
        (verdict = .accept →
          ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
            (if c1.incarnation.ack_owed then
               (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                  (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
                else ok { c1 with owes := true })
             else ok c1) = ok c')) ∧
    (verdict = .accept → f.rst = false → f.syn = true → c.incarnation.state = .SynReceived →
      ((c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) ∨ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true)) →
      reply = .None ∧ c'.incarnation.state = resetState) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .replyAck →
      reply = .None ∧
        c' = if ackPaced then
          { cPacedAck with owes := cPacedAck.incarnation.ack_owed || cPacedAck.owes }
        else
          { cPacedAck with incarnation.ack_owed := true, owes := true }) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true → c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt reachOf⟦c⟧ s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes }) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0)) := by
  intro rcvNxt rcvWnd negotiated tsVal ts verdict f una nxt synReceived skip cap
    pacedNow syncedNonTw oowPaceable oowPaced cPacedOow challenge ackPaceable ackPaced cPacedAck
    rejected resetState restart zwAllow
  unfold arrive.Conn.arrive_open at h
  obtain ⟨⟨s0, b0⟩, hsb0, h⟩ := bind_ok_inv h
  have hs0 : s0 = c.incarnation.state ∧ (b0 = true → c.incarnation.state = .Established) := by
    cases hc : c.incarnation.state <;> simp only [hc] at hsb0 <;>
      (have e := Prod.mk.inj (ok_inj hsb0);
       exact ⟨e.1.symm, fun hb => by first | rfl | exact absurd (e.2.trans hb) (by decide)⟩)
  obtain ⟨rfl, hb0_est⟩ := hs0
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨i5, hi5, hi5v⟩ := wire_val c.incarnation.recv.next
  rw [hi5, bind_ok] at h
  obtain ⟨⟨f0, b1⟩, hfb1, h⟩ := bind_ok_inv h
  have hf0 : f0 = c.incarnation.send.fin := by
    cases hc : c.incarnation.send.fin <;> simp only [hc] at hfb1 <;>
      exact (Prod.mk.inj (ok_inj hfb1)).1.symm
  obtain rfl := hf0
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨i6, b2⟩, hi6b2, h⟩ := bind_ok_inv h
  have hi6 : i6 = c.incarnation.idle := by
    cases hc : c.incarnation.idle <;> simp only [hc] at hi6b2 <;>
      exact (Prod.mk.inj (ok_inj hi6b2)).1.symm
  obtain rfl := hi6
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s1, b4⟩, hs1b4, h⟩ := bind_ok_inv h
  have hs1_eq : s1 = c.incarnation.agreed.stamps ∧ b4 = negotiated := by
    cases hc : c.incarnation.agreed.stamps <;> simp only [hc] at hs1b4 <;>
      (have e := Prod.mk.inj (ok_inj hs1b4); exact ⟨e.1.symm, by simp [negotiated, hc, e.2]⟩)
  obtain ⟨rfl, rfl⟩ := hs1_eq
  have hrec : ({ c with incarnation.state := c.incarnation.state, incarnation.idle := c.incarnation.idle, incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps }, incarnation.send := { c.incarnation.send with fin := c.incarnation.send.fin } } : conn.Conn B E) = c := rfl
  simp only [uncurry_apply_pair, hrec] at h
  rw [paws_rejects_fields_eq, bind_ok] at h
  set P0 : Bool := (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else match c.incarnation.agreed.stamps with
          | .Off => false
          | .On => match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs))
    with hP0_def
  split at h
  · rename_i hpred
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpred
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0_t, hfl_pred⟩, hseq_pred⟩, hearly0⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hpaws_f⟩ := hpred
    have hst_est : c.incarnation.state = .Established := hb0_est hb0_t
    obtain ⟨hseq, hack, hfl, hdl, -, -, hts⟩ := decode_facts net bytes s d hdec hd
    obtain ⟨gseq, gack, gfl, -, gat, gtext, -, gst⟩ := seg_of_facts d _ sg hsg
    have hbl : (Slice.len bytes).val = bytes.length := by simp
    rw [hbl] at gtext
    rw [← gseq] at hseq
    rw [← gack] at hack
    rw [← gfl] at hfl
    have hdl' : s.data.length = sg.text.val := by rw [hdl, gtext]
    have hts' : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head? := by
      rw [gst, ← hts, Option.map_map]; rfl
    obtain ⟨hfin0, hsyn0, hrst0, hack1⟩ := predicted_flags_bits sg.flags hfl_pred
    have hf_fin : f.fin = false := by simp only [f, hfl, hfin0]
    have hf_syn : f.syn = false := by simp only [f, hfl, hsyn0]
    have hf_rst : f.rst = false := by simp only [f, hfl, hrst0]
    have hf_ack : f.ack = true := by simp only [f, hfl, hack1]
    have hseq_eq : s.header.seq = rcvNxt := by
      rw [hseq, hseq_pred]
      apply UInt32.toNat_inj.mp
      simp only [rcvNxt, ofNat32, hi5v]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hskip0 : skip = 0 := by simp [skip, hseq_eq]
    have hpaws_ts : TcpProtoSpec.PawsTsInput negotiated s tsVal := by
      simp only [TcpProtoSpec.PawsTsInput, tsVal]
      cases negotiated
      · simp
      · simp only [↓reduceIte]
        apply TcpSegmentRfc.choice_of_head
        rw [List.head?_map]
    have hpv := paws_value negotiated c.incarnation.ts_recent sg s hfl hts'
    have hno_paws : ¬ (f.rst = false ∧ ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      rintro ⟨hr0, htv, hex⟩
      have h1 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
          else if negotiated then (match sg.stamps with
              | none => false
              | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val))
            else false) = true := hpv.mpr ⟨hr0, hex⟩
      have h2 : P0 = true := by
        rw [hP0_def]
        cases hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
        · cases hs : c.incarnation.agreed.stamps
          · simp [negotiated, hr, hs] at h1
          · cases hst : sg.stamps
            · simp [negotiated, hr, hs, hst] at h1
            · simp only [negotiated, hr, hs, hst, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
              simpa [ts, h1] using htv
        · simp [hr] at h1
      exact hpaws_f h2
    split at h
    · rename_i htext_pos
      obtain ⟨i7, hi7, hi7v⟩ := wire_val c.incarnation.send.una
      rw [hi7, bind_ok] at h
      obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM c
      rw [hWe, bind_ok] at h
      obtain ⟨rm, hrm, h⟩ := bind_ok_inv h
      obtain ⟨st, hst, hrmv, hlen⟩ := room_val iR iM eR eM c rm hrm
      split at h
      · rename_i hdata
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdata
        obtain ⟨⟨⟨hack_eq, huna_le⟩, hle_win⟩, hle_room⟩ := hdata
        have htxt_cast : (UScalar.cast UScalarTy.U64 sg.text).val = sg.text.val := cast_usize_u64 sg.text
        have htxt_pos : 0 < sg.text.val := (uscalar_lt_iff 0#usize sg.text).mp htext_pos
        have htxt_win : sg.text.val ≤ rcvWnd := by
          have := (uscalar_le_iff _ _).mp hle_win
          omega
        have htxt_room : sg.text.val ≤ st.length - c.recv_buffer.len.val := by
          have := (uscalar_le_iff _ _).mp hle_room
          omega
        have hinW : TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s = true := by
          have hseglen : s.segLen = sg.text.val := by
            have hs0 : s.header.flags.syn = false := hf_syn
            have hf0 : s.header.flags.fin = false := hf_fin
            simp [TcpProtoSpec.Segment.segLen, hdl', hs0, hf0]
          unfold TcpProtoSpec.acceptableWith
          rw [hseglen]
          have hne0 : ¬ sg.text.val = 0 := by omega
          have hwne0 : ¬ rcvWnd = 0 := by omega
          simp only [hne0, hwne0, ↓reduceIte, Bool.or_eq_true]
          left; left
          rw [TcpLayerAcceptable.inRange32_eq, hseq_eq]
          simp only [decide_eq_true_eq]
          omega
        have hverdict : verdict = .accept := (paws_accept_gen ts s tsVal _).mpr ⟨hinW, hno_paws⟩
        have hsr_f : synReceived = false := by simp [synReceived, hst_est]
        have hack_proc : TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .process := by
          rw [hsr_f]
          have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
          rw [hack, ackAction_sync _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM]
          have hlft : lifted c.incarnation.send.una.val sg.ack.val = c.incarnation.send.una.val := by
            have := at_next c.incarnation.send.una.val sg.ack.val hU hw
            exact this.mpr (by rw [hack_eq, hi7v])
          rw [hlft]
          simp [hN, TcpEffect.ackLow_le_una c]
        -- Trace the fast-path data execution to get c'.incarnation.recv.next.val = c.incarnation.recv.next.val + sg.text.val.
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨c1r, c1s, -, c1buf⟩ := update_window_frame iR iM eR eM _ _ _ _ _ hc1
        obtain ⟨⟨s2, b6⟩, hs2b6, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨_, r_ts, _⟩, hr_ts, h⟩ := bind_ok_inv h
        have hr_ts_eq : r_ts = c.incarnation.recv := by
          split at hr_ts
          · cases hst2 : sg.stamps with
            | none => rw [hst2] at hr_ts; have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
            | some p =>
              rw [hst2] at hr_ts
              obtain ⟨⟨_, _⟩, _, hr_ts⟩ := bind_ok_inv hr_ts
              have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
          · have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
        simp only [uncurry_apply_pair] at h
        obtain ⟨i12, hi12, h⟩ := bind_ok_inv h
        obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
        obtain ⟨hsll, -, -⟩ := index_range_len _ _ _ _ hsl
        rw [add_ok _ _ _ hi12] at hsll
        obtain ⟨⟨taken, r⟩, hwr, h⟩ := bind_ok_inv h
        obtain ⟨st', hst', htk⟩ := ring_write_count iR iM _ _ _ _ hwr
        rw [c1buf, hst] at hst'
        obtain rfl := ok_inj hst'
        have htkv : taken.val = sg.text.val := by
          rw [htk]
          have hst_ne : st.length ≠ 0 := by omega
          simp only [hst_ne, ↓reduceIte, hsll, c1buf]
          omega
        obtain ⟨i14, hi14, h⟩ := bind_ok_inv h
        have hi14v : i14.val = c.incarnation.recv.next.val + sg.text.val := by
          rw [add_ok _ _ _ hi14, hr_ts_eq, cast_usize_u64, htkv]
        obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
        obtain ⟨hc3n, -, -, hc3s⟩ := text_taken_frame iR iM eR eM _ _ hc3
        have hc'n : c'.incarnation.recv.next.val = c.incarnation.recv.next.val + sg.text.val := by
          split at h
          · obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
            have e := ok_inj h; simp only [Prod.mk.injEq] at e
            rw [← e.2, reset_next iR iM eR eM _ _ (by rw [hc3s, c1s, hst_est]; simp) hc4, hc3n, hi14v]
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            split at h <;> (have e := ok_inj h; simp only [Prod.mk.injEq] at e; rw [← e.2, hc3n, hi14v])
        refine ⟨hpaws_ts,
          fun hv _ _ => absurd hverdict hv,
          fun hr => absurd hr (by simp [hf_rst]),
          fun _ hs _ => absurd hs (by simp [hf_syn]),
          fun _ _ hs _ _ => absurd hs (by simp [hf_syn]),
          fun _ _ _ ha => absurd ha (by simp [hf_ack]),
          fun _ _ _ _ hact => by rw [hack_proc] at hact; simp at hact,
          fun _ _ _ _ hsr _ => by rw [hst_est] at hsr; simp at hsr,
          fun _ _ _ _ _ _ _ _ => ?_⟩
        refine ⟨st, hst, fun y hy => ?_⟩
        have hcap : cap = s.data.length - skip := ite_eq_right_iff.mpr (fun hc => absurd hearly0 hc.1)
        have hy_eq : y.val = c.incarnation.recv.next.val + sg.text.val := by
          rw [hy, hcap, hskip0, hdl']; omega
        refine ⟨y, fun _ => rfl, fun hne => absurd hearly0 hne, ?_⟩
        · simp only [hf_fin, hearly0, Bool.false_eq_true, false_and, ne_eq, not_true_eq_false,
            or_self, ↓reduceIte, Nat.add_zero, max_self]
          rw [hc'n, hy_eq]
      · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent h
    · rename_i htext_zero
      have htxt0 : sg.text.val = 0 := by
        have := mt (uscalar_lt_iff 0#usize sg.text).mpr htext_zero
        change ¬ 0 < sg.text.val at this
        omega
      obtain ⟨ack, hack_lift, hack_val⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una sg.ack hU2)
      rw [hack_lift, bind_ok] at h
      split at h
      · rename_i hack_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hack_ok
        have huna_lt : c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val := by
          rw [← hack_val]; exact (uscalar_lt_iff _ _).mp hack_ok.1
        have hack_le : lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
          rw [← hack_val]; exact (uscalar_le_iff _ _).mp hack_ok.2
        have hinW : TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s = true := by
          have hseglen : s.segLen = 0 := by
            have hs0 : s.header.flags.syn = false := hf_syn
            have hf0 : s.header.flags.fin = false := hf_fin
            simp [TcpProtoSpec.Segment.segLen, hdl', htxt0, hs0, hf0]
          unfold TcpProtoSpec.acceptableWith
          rw [hseglen]
          simp only [↓reduceIte]
          by_cases hw0 : rcvWnd = 0
          · simp [hw0, hseq_eq]
          · simp only [hw0, ↓reduceIte, Bool.or_eq_true, TcpLayerAcceptable.inRange32_eq, hseq_eq,
              decide_eq_true_eq]
            left
            omega
        have hverdict : verdict = .accept := (paws_accept_gen ts s tsVal _).mpr ⟨hinW, hno_paws⟩
        have hsr_f : synReceived = false := by simp [synReceived, hst_est]
        have hack_proc : TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c⟧ s.header.ack = .process := by
          rw [hsr_f]
          have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
          rw [hack, ackAction_sync _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM]
          have h1 : TcpEffect.ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val :=
            Nat.le_trans (TcpEffect.ackLow_le_una c) huna_lt.le
          simp [h1, hack_le]
        refine ⟨hpaws_ts,
          fun hv _ _ => absurd hverdict hv,
          fun hr => absurd hr (by simp [hf_rst]),
          fun _ hs _ => absurd hs (by simp [hf_syn]),
          fun _ _ hs _ _ => absurd hs (by simp [hf_syn]),
          fun _ _ _ ha => absurd ha (by simp [hf_ack]),
          fun _ _ _ _ hact => by rw [hack_proc] at hact; simp at hact,
          fun _ _ _ _ hsr _ => by rw [hst_est] at hsr; simp at hsr,
          fun _ _ _ _ _ _ _ hsk => by rw [hdl', htxt0] at hsk; omega⟩
      · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent h
  · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent h

end TcpLayerArrive

#print axioms TcpLayerArrive.arrive_rfc
