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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Alive.HeardOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- What `seg_of` keeps of the decoded segment. -/
theorem seg_of_facts (d : fictionet_proto_tcp.segment.Decoded) (len : Usize) (sg : arrive.Seg)
    (h : arrive.seg_of d len = ok sg) :
    sg.seq = d.fields.sequence ∧ sg.ack = d.fields.acknowledgment ∧ sg.flags = d.fields.flags ∧
      sg.window = d.fields.window ∧ sg.at.val = 4 * d.fields.data_offset.val ∧
      sg.text.val = len.val - 4 * d.fields.data_offset.val ∧ 4 * d.fields.data_offset.val ≤ len.val ∧
      sg.stamps = d.options.timestamps.map (fun t => (t.value, t.echo)) := by
  unfold arrive.seg_of at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have e := ok_inj h
  subst e
  have hdo := d.fields.data_offset.hBounds
  have hiv : i.val = d.fields.data_offset.val := by
    rw [← ok_inj hi, UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    have : d.fields.data_offset.val < 256 := by simpa using hdo
    have hpw : 256 ≤ 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    omega
  have hav : a.val = 4 * d.fields.data_offset.val := by
    rw [mul_ok _ _ _ ha, hiv]; rfl
  have htv := sub_ok _ _ _ ht
  refine ⟨rfl, rfl, rfl, rfl, hav, ?_, ?_, ?_⟩
  · show t.val = _; omega
  · omega
  show st = _
  cases hts : d.options.timestamps with
  | none => rw [hts] at hst; rw [← ok_inj hst]; rfl
  | some t => rw [hts] at hst; rw [← ok_inj hst]; rfl

section frames

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem sample_frame (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.sample at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

theorem sample_karn_frame (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

theorem sample_from_ack_frame (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · obtain ⟨r1, r2, r3⟩ := sample_karn_frame iR iM eR eM _ _ h; exact ⟨r1, r2, r3⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      obtain ⟨r1, r2, r3⟩ := sample_frame iR iM eR eM _ _ _ h; exact ⟨r1, r2, r3⟩

/-- `Conn::sack_recovery` changes `resend`, cwnd (`congestion.sack_window`),
`send_cold.room`, and clears `send_cold.sack_resent`. -/
theorem sack_recovery_changes (x d : conn.Conn B E)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    ∃ (r : conn.Resend) (cwnd room : U64),
      d = { x with
              incarnation.resend := r,
              incarnation.congestion := { x.incarnation.congestion with cwnd := cwnd },
              incarnation.send_cold := { x.incarnation.send_cold with room := room, sack_resent := 0#u64 } } ∧
      cwnd.val ≤ x.incarnation.congestion.cwnd.val := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  unfold congestion.sack_window at hc
  obtain ⟨_, _, hc⟩ := bind_ok_inv hc
  obtain ⟨_, _, hc⟩ := bind_ok_inv hc
  obtain ⟨w, minimum, hc⟩ := bind_ok_inv hc
  have bound : w.val ≤ x.incarnation.congestion.cwnd.val := by
    unfold seq.min64 at minimum
    split at minimum
    · rw [← ok_inj minimum]
    · rename_i notSmaller
      rw [← ok_inj minimum]
      exact Nat.le_of_not_gt notSmaller
  have ec := ok_inj hc
  subst ec
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]; exact ⟨r, w, x.incarnation.send_cold.room, rfl, bound⟩
  · split at h
    · rw [← ok_inj h]; exact ⟨.No, w, x.incarnation.send_cold.room, rfl, bound⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨.No, w, x.incarnation.send_cold.room, rfl, bound⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]; exact ⟨.No, w, x.incarnation.send_cold.room, rfl, bound⟩
        · obtain ⟨room, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]; exact ⟨.Lost, w, room, rfl, bound⟩

theorem sack_recovery_frame (x d : conn.Conn B E)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨_, _, _, e, -⟩ := sack_recovery_changes iR iM eR eM x d h
  rw [e]; exact ⟨rfl, rfl, rfl⟩

/-- `Conn::recovery_acked`, case by case. Outside fast recovery it changes
only `resend`, to `No`. In fast recovery without SACK (`Repair::Partial`,
RFC 6582) it records the partial ACK and sets `resend` to `First` when
SND.UNA has reached `rxt` (one retransmission per partial ACK, RFC 6582
§3.2 step 3) or to `No` otherwise; `karn` is kept (RFC 6298 §3).
In fast recovery with SACK (`Repair::Sack`, RFC 6675) it is
`Conn::sack_recovery`. -/
theorem recovery_acked_cases (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    (x.incarnation.congestion.recovery ≠ .Fast → d = { x with incarnation.resend := .No }) ∧
    (x.incarnation.congestion.recovery = .Fast → x.incarnation.congestion.repair = .Partial →
      d = { x with
        incarnation.resend := if x.incarnation.send.una >= x.incarnation.send_cold.rxt then .First else .No,
        incarnation.send_cold := { x.incarnation.send_cold with ep_partial := .Seen } }) ∧
    (x.incarnation.congestion.recovery = .Fast → x.incarnation.congestion.repair = .Sack →
      arrive.Conn.sack_recovery iR iM eR eM x = ok d) := by
  unfold arrive.Conn.recovery_acked at h
  cases hr : x.incarnation.congestion.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    refine ⟨fun hn => absurd rfl hn, fun _ hp => ?_, fun _ hp => ?_⟩
    · simp only [hp, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      have hx : ({ x.incarnation.congestion with
          recovery := congestion.Recovery.Fast,
          repair := congestion.Repair.Partial } : congestion.Congestion) = x.incarnation.congestion := by
        rw [← hr, ← hp]
      rw [hx] at h
      split at h <;> rename_i hbud
      · simp only [hbud, ↓reduceIte]; exact (ok_inj h).symm
      · simp only [hbud, ↓reduceIte]; exact (ok_inj h).symm
    · simp only [hp, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      have hx : ({ x.incarnation.congestion with
          recovery := congestion.Recovery.Fast,
          repair := congestion.Repair.Sack } : congestion.Congestion) = x.incarnation.congestion := by
        rw [← hr, ← hp]
      rw [hx] at h
      exact h
  | None | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨fun _ => ?_, (fun hf => nomatch hf), (fun hf => nomatch hf)⟩
    have hx : ∀ r', x.incarnation.congestion.recovery = r' →
        ({ x.incarnation.congestion with recovery := r' } : congestion.Congestion) = x.incarnation.congestion := by
      intro r' hr'; rw [← hr']
    rw [hx _ hr] at h
    rw [← ok_inj h]

theorem recovery_acked_frame (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨h1, h2, h3⟩ := recovery_acked_cases iR iM eR eM x d h
  cases hr : x.incarnation.congestion.recovery with
  | Fast =>
    cases hp : x.incarnation.congestion.repair with
    | Partial => rw [h2 hr hp]; exact ⟨rfl, rfl, rfl⟩
    | Sack => exact sack_recovery_frame iR iM eR eM x d (h3 hr hp)
  | None | Timeout =>
    rw [h1 (by rw [hr]; exact fun hf => nomatch hf)]; exact ⟨rfl, rfl, rfl⟩

theorem finish_fast_recovery_result (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d) :
    ∃ endEst,
      d = { x with
        incarnation.congestion.round_end := x.incarnation.send.max,
        incarnation.send_cold.prev_loss_start := ack,
        incarnation.send_cold.prev_loss_end := endEst,
        incarnation.send_cold.sack_resent := 0#u64,
        incarnation.send_cold.ep_seg_budget := 0#u64,
        incarnation.send_cold.ep_seg_sent := 0#u64 } ∧
      (x.incarnation.send.max.val ≤ ack.val → endEst = 0#u64) := by
  unfold arrive.Conn.finish_fast_recovery at h
  split at h
  · rename_i flight
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨endEst, _, h⟩ := bind_ok_inv h
    exact ⟨endEst, (ok_inj h).symm, fun drained => False.elim (Nat.not_le_of_lt flight drained)⟩
  · exact ⟨0#u64, (ok_inj h).symm, fun _ => rfl⟩

theorem init_recovery_budget_ack_storage (x d : conn.Conn B E) (flight una next : U64)
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x flight una next = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

theorem cap_successive_loss_receive_frame (x d : conn.Conn B E) (una cwnd thresh : U64)
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cwnd thresh = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send ∧
      ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem update_window_frame (x d : conn.Conn B E) (p a : U64) (w : U16)
    (h : arrive.Conn.update_window iR iM eR eM x p a w = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una ∧
      d.recv_buffer = x.recv_buffer := by
  unfold arrive.Conn.update_window at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact update_window_scaled_frame iR iM eR eM _ _ _ _ _ h

theorem note_timestamp_full_frame (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.opened = x.incarnation.opened ∧ d.incarnation.send = x.incarnation.send ∧
    d.incarnation.ack_owed = x.incarnation.ack_owed ∧ d.owes = x.owes ∧ d.incarnation.agreed = x.incarnation.agreed ∧ d.incarnation.ecn = x.incarnation.ecn ∧
    d.recv_buffer = x.recv_buffer ∧ d.early = x.early := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sample_ack_storage (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.sample at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    rfl

private theorem sample_karn_ack_storage (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, rfl⟩ := observe_rtt_result iR iM eR eM _ _ _ h
    rfl

theorem sample_from_ack_ack_storage (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact (sample_karn_ack_storage iR iM eR eM full _ _ h :)
    · rw [← ok_inj h]
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      exact (sample_ack_storage iR iM eR eM full _ _ _ h :)

theorem recovery_acked_ack_storage (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  obtain ⟨h1, h2, h3⟩ := recovery_acked_cases iR iM eR eM x d h
  cases hr : x.incarnation.congestion.recovery with
  | Fast =>
    cases hp : x.incarnation.congestion.repair with
    | Partial => rw [h2 hr hp]
    | Sack =>
      obtain ⟨_, _, _, e, -⟩ := sack_recovery_changes iR iM eR eM x d (h3 hr hp)
      rw [e]
  | None | Timeout =>
    rw [h1 (by rw [hr]; exact fun hf => nomatch hf)]

theorem arm_idle_ef (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin :=
  (Prod.mk.inj (arm_idle_ack_storage iR iM eR eM true x d h)).1

theorem note_timestamp_ef (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> rw [← ok_inj h]
    · rw [← ok_inj h]

end frames

theorem ack_mitigation (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hM : M < 1073741824) (hw : w < 4294967296) :
    (U - M ≤ lifted U w ∧ lifted U w ≤ N) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [le32_nat, le32_nat, UInt32.toNat_sub]
  simp only [ofNat32, decide_eq_true_eq, Nat.reducePow]
  have hMv : M % 4294967296 = M := Nat.mod_eq_of_lt (by omega)
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hMv, hwv]
  unfold lifted dist
  split <;> omega

theorem ack_acceptable (U N w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hw : w < 4294967296) :
    (U < lifted U w ∧ lifted U w ≤ N) ↔
      (TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [lt32_nat, le32_nat]
  simp only [ofNat32, decide_eq_true_eq]
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hwv]
  unfold lifted dist
  split <;> omega

/-- RFC 9293 section 3.10.7.4's fifth check with RFC 5961 section 5.2's
mitigation, in a synchronized state (`rfc/tcp`'s `ackAction`). -/
theorem ackAction_sync (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hM : M < 1073741824) (hw : w < 4294967296) :
    TcpProtoSpec.ackAction true false (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ lifted U w ∧ lifted U w ≤ N then .process else .replyAck := by
  have e := ack_mitigation U N M w hU hN hN2 hM hw
  unfold TcpProtoSpec.ackAction
  by_cases hr : U - M ≤ lifted U w ∧ lifted U w ≤ N
  · have hr' := e.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte, Bool.false_eq_true]
    have : TcpProtoSpec.lt32 (UInt32.ofNat N) (UInt32.ofNat w) = false := by
      have h2 := hr'.2
      rw [le32_nat] at h2
      rw [lt32_nat]
      simp only [ofNat32, decide_eq_true_eq] at h2
      simp only [ofNat32, decide_eq_false_iff_not, not_and, not_lt]
      have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
      rw [hwv] at h2 ⊢
      intro h0; omega
    simp [this]
  · have hr' : ¬ (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (e.mpr x)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hr'⟩), ite_eq_right_of_eq_false _ _ (eq_false hr)]

/-- The same in SYN-RECEIVED. -/
theorem ackAction_synReceived (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741824) (hM : M < 1073741824) (hw : w < 4294967296) :
    TcpProtoSpec.ackAction true true (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ lifted U w ∧ lifted U w ≤ N then
        (if U < lifted U w ∧ lifted U w ≤ N then .process else .replyRst)
      else .replyAck := by
  have e := ack_mitigation U N M w hU hN hN2 hM hw
  have e2 := ack_acceptable U N w hU hN hN2 hw
  unfold TcpProtoSpec.ackAction
  by_cases hr : U - M ≤ lifted U w ∧ lifted U w ≤ N
  · have hr' := e.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte]
    by_cases ha : U < lifted U w ∧ lifted U w ≤ N
    · simp [ha, e2.mp ha]
    · have ha' : ¬ (TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
          TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => ha (e2.mpr x)
      have n1 : ¬ U < lifted U w := fun x => ha ⟨x, hr.2⟩
      have n2 : ¬ TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true := fun x => ha' ⟨x, hr'.2⟩
      simp [n1, n2]
  · have hr' : ¬ (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (e.mpr x)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hr'⟩), ite_eq_right_of_eq_false _ _ (eq_false hr)]

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem after_ack_go (x d : conn.Conn B E) (st : arrive.Step)
    (hst : x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨ x.incarnation.state = .FinWait2)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) :
    st = .Go ∧ d.incarnation.recv = x.incarnation.recv ∧
      (d.incarnation.state = .Established ∨ d.incarnation.state = .FinWait1 ∨ d.incarnation.state = .FinWait2) := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, hf, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rcases hst with hs | hs | hs <;> simp only [hs] at h
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      simp [hs]
    · obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨r1, r2, -⟩ := arm_idle_frame iR iM eR eM _ s1 hs1
        have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, r1, Or.inr (Or.inr r2)⟩
      · have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      simp [hs]
  · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
    simp only [true_and]
    exact hst

theorem after_ack_ack_storage (x d : conn.Conn B E) (st : arrive.Step)
    (hst : x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨ x.incarnation.state = .FinWait2)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  simp only [uncurry_apply_pair] at h
  split at h
  · rcases hst with hs | hs | hs <;> simp only [hs] at h
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      rfl
    · obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        have r1 := arm_idle_ack_storage iR iM eR eM full _ s1 hs1
        have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        exact r1
      · have e := Prod.mk.inj (ok_inj h); obtain ⟨rfl, rfl⟩ := e
        rfl
    · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
      rfl
  · have e := ok_inj h; simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; subst e1 e2
    rfl

theorem after_ack_go_storage (x d : conn.Conn B E)
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.after_ack at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  simp only [uncurry_apply_pair] at h
  split at h
  · cases hs : x.incarnation.state <;> simp only [hs] at h
    all_goals try
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      rfl
    · obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨d1, run, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have storage := arm_idle_ack_storage iR iM eR eM full _ _ run
        exact storage
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        rfl
    · obtain ⟨d1, run, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      have storage := enter_time_wait_ack_storage iR iM eR eM full _ _ _ run
      exact storage
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact arrive.Step.noConfusion (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    rfl

/-- The SACK blocks' loop hands back the sender's record it was given. -/
theorem ingest_sack_loop_send
    (s s' : conn.Sending) (r r' : assemble.Runs E)
    (a : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspectNew : Bool)
    (limit : Usize) (last : U64) (covered learned covered' learned' : Bool) (i : Usize)
    (fuel : Nat) (hfuel : limit.val - i.val ≤ fuel)
    (h : arrive.Conn.ingest_sack_blocks_loop eR eM s r a inspectNew limit last
      covered i learned = ok (s', r', covered', learned')) :
    s' = s := by
  induction fuel generalizing r covered learned i with
  | zero =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    have hge : ¬ (i < limit) := fun hlt => by
      have : i.val < limit.val := hlt
      omega
    simp only [hge, ↓reduceIte] at h
    exact (Prod.mk.inj (ok_inj h)).1.symm
  | succ fuel ih =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    split at h
    · rename_i hlt
      have hltv : i.val < limit.val := hlt
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      exact ih _ _ _ _ (by omega) h
    · exact (Prod.mk.inj (ok_inj h)).1.symm

end ackcheck

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## In-order text -/

/-- `Ring::write` takes as much as the room holds. -/
theorem ring_write_count (r r' : ring.Ring B) (data : Slice U8) (taken : Usize)
    (h : ring.Ring.write iR iM r data = ok (taken, r')) :
    ∃ st, iR.as_ref r.storage = ok st ∧
      taken.val = (if st.length = 0 then 0 else min data.length (st.length - r.len.val)) := by
  unfold ring.Ring.write at h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  refine ⟨st, hst, ?_⟩
  dsimp only at h
  split at h
  · rename_i h0
    have e := ok_inj h
    simp only [Prod.mk.injEq] at e
    rw [← e.1]
    have : st.length = 0 := by
      have := congrArg (fun x : Usize => x.val) h0; simpa using this
    simp [this]
  · rename_i h0
    have hne : st.length ≠ 0 := by
      intro e; apply h0; apply UScalar.eq_of_val_eq; simpa using e
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    obtain ⟨hle, hrv⟩ := sub_ok _ _ _ hroom
    obtain ⟨count, hcount, h⟩ := bind_ok_inv h
    have hcv : count.val = min data.length (st.length - r.len.val) := by
      split at hcount
      · rename_i hlt; rw [← ok_inj hcount]
        have : data.len.val < room.val := by scalar_tac
        simp only [Slice.len_val] at this hrv
        rw [Slice.len_val]; omega
      · rename_i hlt; rw [← ok_inj hcount]
        have : ¬ data.len.val < room.val := by scalar_tac
        simp only [Slice.len_val] at this hrv
        omega
    iterate 11 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    have e := ok_inj h
    simp only [Prod.mk.injEq] at e
    rw [← e.1, hcv]
    simp [hne]

theorem room_val (x : conn.Conn B E) (v : U64) (h : conn.Conn.room iR iM eR eM x = ok v) :
    ∃ st, iR.as_ref x.recv_buffer.storage = ok st ∧
      v.val = st.length - x.recv_buffer.len.val ∧ x.recv_buffer.len.val ≤ st.length := by
  unfold conn.Conn.room ring.Ring.room at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, hi⟩ := bind_ok_inv hi
  obtain ⟨hle, hv⟩ := sub_ok _ _ _ hi
  refine ⟨st, hst, ?_, by simpa using hle⟩
  rw [← ok_inj h, UScalar.cast_val_eq, hv]
  simp only [Slice.len_val, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have hb : i.val < 2 ^ 64 := usize_lt i
  simp only [Slice.len_val] at hv
  omega

theorem text_taken_frame (y d : conn.Conn B E) (h : arrive.Conn.text_taken iR iM eR eM y = ok d) :
    d.incarnation.recv.next = y.incarnation.recv.next ∧ d.incarnation.recv.fin = y.incarnation.recv.fin ∧ d.incarnation.recv.edge = y.incarnation.recv.edge ∧ d.incarnation.state = y.incarnation.state := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem write_uncovered_frame (y d : conn.Conn B E) (start_pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM y start_pos data = ok d) :
    d.incarnation.recv.next = y.incarnation.recv.next ∧ d.early = y.early ∧
    d.incarnation.recv.fin = y.incarnation.recv.fin ∧ d.incarnation.recv.edge = y.incarnation.recv.edge ∧ d.incarnation.state = y.incarnation.state := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, _, h⟩ := bind_ok_inv_pair h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem write_uncovered_recv_cold (y d : conn.Conn B E) (start_pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM y start_pos data = ok d) :
    d.incarnation.recv_cold = y.incarnation.recv_cold := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, _, h⟩ := bind_ok_inv_pair h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
  · rw [← ok_inj h]

end text

theorem heard_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send ∧ d.incarnation.agreed = x.incarnation.agreed ∧
    d.recv_buffer = x.recv_buffer ∧ d.early = x.early := by
  unfold alive.Conn.heard at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · unfold alive.Conn.arm_idle at h
    obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
    have hseq : s = x.incarnation.state := by
      cases hx : x.incarnation.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
    subst hseq
    simp only [uncurry_apply_pair] at h
    iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem heard_ef {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
  unfold alive.Conn.heard at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · exact (arm_idle_ef iR iM eR eM _ _ h :)
  · rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]

section keptfin

/-- With no FIN kept ahead of RCV.NXT inside the window, the cap at the
kept FIN leaves a count inside the window as it was. -/
theorem take_text_cap_nokept {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {α : Type} (c : conn.Conn B E) (cnt : Usize)
    (hcnt_win : cnt.val ≤ c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
    (hnk : ¬ KeptFin c) (K : Usize → Result α) :
    (do
      let i5 ← lift (UScalar.cast .U64 cnt)
      let i6 ← arrive.Conn.fin_room iR iM eR eM c
      let i7 ← seq.min64 i5 i6
      let count1 ← lift (UScalar.cast .Usize i7)
      K count1) = K cnt := by
  obtain ⟨fr, hfr, hfrv⟩ := fin_room_spec iR iM eR eM c
  have hfr_ge : cnt.val ≤ fr.val := by
    have := usize_lt cnt
    rw [hfrv]; unfold KeptFin at hnk; split <;> omega
  have hcnt64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_usize_u64 cnt
  obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 cnt) fr = ok m := by
    unfold seq.min64; split <;> exact ⟨_, rfl⟩
  have hmv := min64_val _ _ _ hm
  have hmc : UScalar.cast .Usize m = cnt := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hmv, hcnt64, Nat.min_eq_left hfr_ge]
    exact Nat.mod_eq_of_lt (by simpa using cnt.hBounds)
  simp only [lift, bind_ok, hfr, hm, hmc]

end keptfin
end TcpLayerArrive
