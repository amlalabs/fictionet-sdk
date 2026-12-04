import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Alive.HeardOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopHandshakeSynRecvKeepsAwaited

/-! # The crossing marker through a segment without SYN or RST (`TcpLayerTopHandshakeSynRecvKeepsAwaited`)

`crossing_syn_ack_arrived` (`layers/tcp/src/arrive.rs`) is the only native
step that marks a row `Crossing::Arrived` (RFC 9293 section 3.10.7.4, the first
crossing SYN,ACK of a simultaneous open), and `restore_time_wait` the only one
that puts back a saved incarnation's marker. `arrive_open_general_with` on a
segment with neither SYN nor RST calls the first only for a SYN,ACK and the
second only through `reset` on a SYN-RECEIVED row, which the text step never
sees (the ACK check left SYN-RECEIVED before it).

* `Kc`: the marker and the state; the steps of the ACK check keep both
  (`*_kc`), but for `ack_of_syn` (SYN-RECEIVED to ESTABLISHED or FIN-WAIT-1)
  and `after_ack` (the FIN's states);
* `Keeps`: the marker kept, and a state outside SYN-RECEIVED kept outside it,
  for the text steps (`arrive_fin` moves the state);
* `arrive_ack_with_keeps`: the ACK check keeps the marker, and a `Go` leaves
  the row outside SYN-RECEIVED;
* `arrive_text_cr`: the text step keeps the marker of a row outside
  SYN-RECEIVED;
* `general_crossing`: `arrive_open_general_with` on a segment without SYN or
  RST keeps the marker;
* `generalKeepsAwaited`: `TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited`.
-/

/-- The crossing marker and the state of a row. -/
abbrev Kc {B E : Type} (x : conn.Conn B E) : conn.Crossing × conn.State :=
  (x.incarnation.send_cold.crossing, x.incarnation.state)

/-- The marker kept, and a state outside SYN-RECEIVED kept outside it. -/
abbrev Keeps {B E : Type} (x d : conn.Conn B E) : Prop :=
  d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
    (x.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived)

theorem Keeps.of_kc {B E : Type} {x d : conn.Conn B E} (h : Kc d = Kc x) : Keeps x d :=
  ⟨congrArg Prod.fst h, fun hne he => hne ((congrArg Prod.snd h).symm.trans he)⟩

theorem Keeps.trans {B E : Type} {x y z : conn.Conn B E} (h1 : Keeps x y) (h2 : Keeps y z) :
    Keeps x z :=
  ⟨h2.1.trans h1.1, fun hx => h2.2 (h1.2 hx)⟩

theorem syn_on_crossing_mask (flags : U8)
    (selected : flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)) :
    (TcpProtoSpec.Flags.ofNat flags.val).syn = true := by
  have bit := congrArg (fun x : U8 => x.val.testBit 1) selected
  have mask : (arrive.SYN ||| arrive.ACK).val.testBit 1 = true := by
    have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
      simp [UScalar.val_or, arrive.SYN, arrive.ACK]
    rw [bits]
    decide
  simpa only [TcpProtoSpec.Flags.ofNat, UScalar.val_and, Nat.testBit_and, mask, Bool.and_true] using bit

section ack
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## The steps of the ACK check -/

theorem set_retransmit_kc (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : Kc d = Kc x := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

theorem sample_kc (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.sample at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
    rfl

theorem refresh_cold_mask_kc (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : Kc d = Kc x := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  rfl

theorem sample_karn_kc (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
    rfl

theorem sample_from_ack_kc (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact (sample_karn_kc iR iM eR eM _ _ h :)
    · rw [← ok_inj h]
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      exact (sample_kc iR iM eR eM _ _ _ h :)

theorem advance_una_cubic_kc (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

theorem recovery_acked_kc (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) : Kc d = Kc x := by
  obtain ⟨h1, h2, h3⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  cases hr : x.incarnation.congestion.recovery with
  | Fast =>
    cases hp : x.incarnation.congestion.repair with
    | Partial => rw [h2 hr hp]
    | Sack =>
      obtain ⟨_, _, _, e, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d (h3 hr hp)
      rw [e]
  | None | Timeout =>
    rw [h1 (by rw [hr]; exact fun hf => nomatch hf)]

theorem recovery_ack_kc (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) : Kc d = Kc x := by
  obtain ⟨_, _, d1, _, _, hd1, hnp, hp⟩ := TcpLayerArrive.recovery_ack_steps iR iM eR eM x d acked ack h
  have p1 := recovery_acked_kc iR iM eR eM _ d1 hd1
  by_cases hlt : x.incarnation.congestion.recover.val < ack.val
  · obtain ⟨_, _, hd⟩ := hp hlt
    rw [hd]; exact p1
  · rw [hnp hlt]; exact p1

theorem clear_limited_kc (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : Kc d = Kc x := by
  unfold conn.Conn.clear_limited_transmit at h
  simp only [lift, bind_ok] at h
  split at h <;> rw [← ok_inj h]

theorem advance_una_cold_kc (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece_block = ok d) :
    Kc d = Kc x := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFin := clear_limited_kc iR iM eR eM x cleared clearRun
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have sampleFin := sample_from_ack_kc iR iM eR eM _ _ _ _ hx1
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  dsimp only at h
  obtain ⟨ep, epRun, h⟩ := bind_ok_inv h
  have epFin : Kc ep = Kc x1 := by
    split at epRun
    · obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_ack_result iR iM eR eM _ ep ack epRun
      rfl
    · rw [← ok_inj epRun]
  have a1 := epFin.trans (sampleFin.trans clearFin)
  obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
  have h2 : Kc x2 = Kc x := by
    split at hx2
    · split at hx2
      · split at hx2
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          rw [← ok_inj hx2]; exact a1
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          exact (recovery_acked_kc iR iM eR eM _ _ hx2).trans a1
      · rw [← ok_inj hx2]; exact a1
    · obtain ⟨x3, hx3, hx2⟩ := bind_ok_inv hx2
      have h3 : Kc x3 = Kc x := by
        cases hca : ep.settings.algorithm <;> simp only [hca] at hx3
        · obtain ⟨_, _, hx3⟩ := bind_ok_inv hx3
          rw [← ok_inj hx3]; exact a1
        · exact (advance_una_cubic_kc iR iM eR eM _ _ _ _ _ hx3).trans a1
      split at hx2
      · exact (recovery_acked_kc iR iM eR eM _ _ hx2).trans h3
      · rw [← ok_inj hx2]; exact h3
  obtain ⟨finished, finishRun, h⟩ := bind_ok_inv h
  have finishStorage : Kc finished = Kc x2 := by
    split at finishRun
    · obtain ⟨_, rfl, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM _ _ ack finishRun
      rfl
    · obtain ⟨_, _, finishRun⟩ := bind_ok_inv finishRun
      rw [← ok_inj finishRun]
  exact (refresh_cold_mask_kc iR iM eR eM _ _ h).trans (finishStorage.trans h2)

theorem handle_ece_kc (x d : conn.Conn B E) (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    Kc d = Kc x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : Kc x1 = Kc x := by
        split at hx1
        · exact (set_retransmit_kc iR iM eR eM _ _ _ hx1 :)
        · rw [← ok_inj hx1]
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      exact (refresh_cold_mask_kc iR iM eR eM _ _ h).trans h1
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      exact (refresh_cold_mask_kc iR iM eR eM _ _ h :)

theorem arm_idle_kc (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    Kc d = Kc x := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.incarnation.state := by
    cases hx : x.incarnation.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

theorem zwp_acked_kc (x d : conn.Conn B E) (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    Kc d = Kc x := by
  unfold alive.Conn.zwp_acked at h
  split at h
  · obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d h
    rfl
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d h
    rfl

theorem init_recovery_budget_kc (x d : conn.Conn B E) (flight una next : U64)
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x flight una next = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

theorem cap_successive_loss_kc (x d : conn.Conn B E) (una cwnd thresh : U64)
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cwnd thresh = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]

theorem update_window_scaled_kc (x d : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> rw [← ok_inj h]

theorem take_window_kc (x d : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_kc iR iM eR eM _ _ _ _ _ hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact (zwp_acked_kc iR iM eR eM _ _ h).trans a1
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

theorem ingest_sack_kc (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (inspect b : Bool)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack len inspect = ok (b, d)) : Kc d = Kc x := by
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨mid, run, h⟩ := bind_ok_inv h
  have midStorage : Kc mid = Kc x := by
    split at run
    · obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM _ _ _ run
      rfl
    · rw [← ok_inj run]
  obtain ⟨_, refresh, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
  exact (refresh_cold_mask_kc iR iM eR eM _ _ refresh).trans midStorage

theorem enter_sack_kc (x d : conn.Conn B E) (ece : Bool)
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) : Kc d = Kc x := by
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
          have capStorage : Kc capped = Kc x := by
            unfold arrive.Conn.cap_successive_loss at capRun
            split at capRun
            · rw [← ok_inj capRun]
            · iterate 3 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
              obtain ⟨⟨_, _⟩, _, capRun⟩ := bind_ok_inv capRun
              simp only [uncurry_apply_pair] at capRun
              iterate 2 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
              rw [← ok_inj capRun]
          obtain ⟨limited, limitRun, h⟩ := bind_ok_inv h
          have limitStorage : Kc limited = Kc x := by
            split at limitRun
            · obtain ⟨_, _, limitRun⟩ := bind_ok_inv limitRun
              rw [← ok_inj limitRun]; exact capStorage
            · rw [← ok_inj limitRun]; exact capStorage
          obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
          have clearStorage : Kc cleared = Kc x :=
            (clear_limited_kc iR iM eR eM _ _ clearRun).trans limitStorage
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨budget, budgetRun, h⟩ := bind_ok_inv h
          replace h := (TcpLayerArrive.sack_entry_refresh iR iM eR eM budget x.incarnation.send.max x.incarnation.send.una).symm.trans h
          exact (refresh_cold_mask_kc iR iM eR eM _ _ h).trans
            ((init_recovery_budget_kc iR iM eR eM _ _ _ _ _ budgetRun).trans clearStorage)
  · rw [← ok_inj h]

/-- `enter_time_wait` keeps the marker and enters TIME-WAIT. -/
theorem enter_time_wait_tw (x d : conn.Conn B E) (now : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM x now = ok d) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
      d.incarnation.state = .TimeWait := by
  unfold conn.Conn.enter_time_wait at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl⟩

/-- `close_row` keeps the marker and closes the row. -/
theorem close_row_closed (x d : conn.Conn B E) (h : arrive.Conn.close_row iR iM eR eM x = ok d) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
      d.incarnation.state = .Closed := by
  unfold arrive.Conn.close_row at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact ⟨rfl, rfl⟩

/-- The states' own steps after the ACK keep the marker; the state moves only out of the
FIN states (FIN-WAIT-1 to FIN-WAIT-2, CLOSING to TIME-WAIT, LAST-ACK to CLOSED). -/
theorem after_ack_keeps (x d : conn.Conn B E) (st : arrive.Step)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) : Keeps x d := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases hs : x.incarnation.state <;> simp only [hs] at h
    case FinWait1 =>
      obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨d1, run, h⟩ := bind_ok_inv h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        have k := arm_idle_kc iR iM eR eM _ _ run
        refine ⟨congrArg Prod.fst k, fun _ he => ?_⟩
        have k2 := (congrArg Prod.snd k).symm.trans he
        cases k2
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨rfl, fun _ he => by simp at he⟩
    case Closing =>
      obtain ⟨d1, run, h⟩ := bind_ok_inv h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨k1, k2⟩ := enter_time_wait_tw iR iM eR eM _ _ _ run
      exact ⟨k1, fun _ he => by rw [k2] at he; cases he⟩
    case LastAck =>
      obtain ⟨d1, run, h⟩ := bind_ok_inv h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨k1, k2⟩ := close_row_closed iR iM eR eM _ _ run
      exact ⟨k1, fun _ he => by rw [k2] at he; cases he⟩
    all_goals
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, fun hne => by simp_all⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, fun hne => hne⟩

/-- `ack_of_syn` keeps the marker; it moves SYN-RECEIVED to ESTABLISHED or FIN-WAIT-1 and
keeps any other state. -/
theorem ack_of_syn_moves (x d : conn.Conn B E) (q : U32) (w : U16) (a : U64)
    (h : arrive.Conn.ack_of_syn iR iM eR eM x q w a = ok d) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
      d.incarnation.state ≠ .SynReceived ∧
      (x.incarnation.state ≠ .SynReceived → d.incarnation.state = x.incarnation.state) := by
  unfold arrive.Conn.ack_of_syn at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  have hs : s = x.incarnation.state ∧ (b = true ↔ x.incarnation.state = .SynReceived) := by
    cases hx : x.incarnation.state <;> simp only [hx] at hsb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb) <;> simp
  obtain ⟨rfl, hb⟩ := hs
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s1, s2, b1⟩, hs1, h⟩ := bind_ok_inv h
  have hs1' : (b = true → s1 ≠ .SynReceived) ∧ (¬ b = true → s1 = x.incarnation.state) := by
    split at hs1
    · rename_i hbt
      obtain ⟨⟨f, b2⟩, -, hs1⟩ := bind_ok_inv hs1
      try simp only [uncurry_apply_pair] at hs1
      obtain ⟨s3, hs3, hs1⟩ := bind_ok_inv hs1
      have e := (Prod.mk.inj (ok_inj hs1)).1
      have hs3' : s3 ≠ .SynReceived := by
        split at hs3 <;> (rw [← ok_inj hs3]; exact fun he => nomatch he)
      exact ⟨fun _ => e ▸ hs3', fun hbf => absurd hbt hbf⟩
    · rename_i hbf
      have e := (Prod.mk.inj (ok_inj hs1)).1
      exact ⟨fun hbt => absurd hbt hbf, fun _ => e.symm⟩
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
  refine ⟨rfl, ?_, fun hx => hs1'.2 (fun hbt => hx (hb.mp hbt))⟩
  by_cases hbt : b = true
  · exact hs1'.1 hbt
  · show s1 ≠ .SynReceived
    rw [hs1'.2 hbt]
    exact fun hx => hbt (hb.mpr hx)

theorem ack_before_syn_ack_cr (x d : conn.Conn B E) (ack : U32) (r : arrive.Reply)
    (h : arrive.Conn.ack_before_syn_ack iR iM eR eM x ack = ok (r, d)) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing := by
  unfold arrive.Conn.ack_before_syn_ack at h
  split at h <;> rw [← (Prod.mk.inj (ok_inj h)).2]

theorem time_wait_again_cr (x d : conn.Conn B E) (flags : U8) (sq : U32) (text : Usize)
    (h : arrive.Conn.time_wait_again iR iM eR eM x flags sq text = ok d) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing := by
  unfold arrive.Conn.time_wait_again at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    try simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact (enter_time_wait_tw iR iM eR eM _ d _ h).1
    · rw [← ok_inj h]
  · rw [← ok_inj h]

/-! ## The `Go` tail before the text -/

theorem heard_kc (x d : conn.Conn B E) (now : U64) (h : alive.Conn.heard iR iM eR eM x now = ok d) :
    Kc d = Kc x := by
  unfold alive.Conn.heard at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · exact (arm_idle_kc iR iM eR eM _ d h :)
  · rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]

theorem note_timestamp_kc (x d : conn.Conn B E) (seg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x seg = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.note_timestamp at h
  cases hst : seg.stamps with
  | none => rw [hst] at h; rw [← ok_inj h]
  | some p =>
    rw [hst] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h <;> rw [← ok_inj h]
    · rw [← ok_inj h]

end ack

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## The text step -/

theorem note_urgent_kc (c c' : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') : Kc c' = Kc c := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
      rw [hm]
    · rw [← ok_inj h]
  · rw [← ok_inj h]

theorem write_uncovered_kc (c c' : conn.Conn B E) (pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') : Kc c' = Kc c := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
  · rw [← ok_inj h]

theorem record_sack_recent_kc (c c' : conn.Conn B E) (s e : U64)
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') : Kc c' = Kc c := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]

theorem evict_highest_run_kc (c c' : conn.Conn B E)
    (h : arrive.Conn.evict_highest_run iR iM eR eM c = ok c') : Kc c' = Kc c := by
  unfold arrive.Conn.evict_highest_run at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> rw [← ok_inj h]

/-- `arrive_fin` keeps the marker and moves the state only to CLOSE-WAIT, CLOSING or
TIME-WAIT. -/
theorem arrive_fin_keeps (c c' : conn.Conn B E) (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') :
    Keeps c c' := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
    have hs : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> simp only [hx] at hsb <;> exact (Prod.mk.inj (ok_inj hsb)).1.symm
    subst hs
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      obtain ⟨k1, k2⟩ := enter_time_wait_tw iR iM eR eM _ c1 _ hc1
      rw [← ok_inj h]
      exact ⟨k1, fun _ he => by rw [k2] at he; cases he⟩
    · rw [← ok_inj h]
      exact ⟨rfl, fun hne => hne⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc1
    rw [hm] at h
    cases hst : c.incarnation.state <;> simp only [hst] at h
    case SynReceived | Established =>
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · have k := arm_idle_kc iR iM eR eM _ c' h
        refine ⟨congrArg Prod.fst k, fun _ he => ?_⟩
        have k2 := (congrArg Prod.snd k).symm.trans he
        cases k2
      · rw [← ok_inj h]
        exact ⟨rfl, fun _ he => by simp at he⟩
    case FinWait1 =>
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨k1, k2⟩ := enter_time_wait_tw iR iM eR eM _ c' _ h
        exact ⟨k1, fun _ he => by rw [k2] at he; cases he⟩
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h
        · have k := arm_idle_kc iR iM eR eM _ c' h
          refine ⟨congrArg Prod.fst k, fun _ he => ?_⟩
          have k2 := (congrArg Prod.snd k).symm.trans he
          cases k2
        · rw [← ok_inj h]
          exact ⟨rfl, fun _ he => by simp at he⟩
    case FinWait2 =>
      obtain ⟨k1, k2⟩ := enter_time_wait_tw iR iM eR eM _ c' _ h
      exact ⟨k1, fun _ he => by rw [k2] at he; cases he⟩
    all_goals
      rw [← ok_inj h]
      exact ⟨rfl, fun hne => by simp_all⟩

theorem text_taken_kc (c c' : conn.Conn B E) (h : arrive.Conn.text_taken iR iM eR eM c = ok c') :
    Kc c' = Kc c := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
      · rw [← ok_inj h]

/-- A reset outside SYN-RECEIVED closes the row and keeps the crossing marker. -/
theorem reset_marker_closed (x d : conn.Conn B E) (hne : x.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM x = ok d) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
      d.incarnation.state = .Closed := by
  unfold arrive.Conn.reset at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  have hs : s = x.incarnation.state ∧ b = false := by
    cases hx : x.incarnation.state <;> simp only [hx] at hsb <;>
      first
      | exact absurd hx hne
      | exact ⟨(Prod.mk.inj (ok_inj hsb)).1.symm, (Prod.mk.inj (ok_inj hsb)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨isSynReceived, hState, h⟩ := bind_ok_inv h
  have hNotSynReceived : isSynReceived = false := by
    cases hx : x.incarnation.state <;> simp only [hx] at hState <;>
      first
      | exact absurd hx hne
      | exact (ok_inj hState).symm
  subst isSynReceived
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
  have h4 : c4.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
      c4.incarnation.state = .Closed := by
    obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
    obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
    obtain ⟨c_cl, hc_cl, hc4⟩ := bind_ok_inv hc4
    have hcl := close_row_closed iR iM eR eM _ _ hc_cl
    obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
    obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
    obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
    obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
    rw [← ok_inj hc4]; exact hcl
  obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
  obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c4 c5 hc5
  rw [← ok_inj h, hm]
  exact h4

end text

section general
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A run through an `if`: its condition and the branch taken. A cheap split for large
runs (`split` simplifies the whole hypothesis). -/
theorem ite_ok_cases {α : Type} {c : Prop} [Decidable c] {x y : Result α} {r : α}
    (h : (if c then x else y) = ok r) : (c ∧ x = ok r) ∨ (¬ c ∧ y = ok r) := by
  by_cases hc : c
  · have e : (if c then x else y) = x := by simp [hc]
    exact Or.inl ⟨hc, by rw [e] at h; exact h⟩
  · have e : (if c then x else y) = y := by simp [hc]
    exact Or.inr ⟨hc, by rw [e] at h; exact h⟩

end general
end TcpLayerTopHandshakeSynRecvKeepsAwaited
