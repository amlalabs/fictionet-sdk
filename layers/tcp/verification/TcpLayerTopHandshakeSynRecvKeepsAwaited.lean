import TcpLayerTopHandshakeSynRecvAwaited
import TcpLayerArrive
import TcpLayerTier1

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopHandshakeSynRecvKeepsAwaited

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

private theorem syn_on_crossing_mask (flags : U8)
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
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]

theorem refresh_cold_mask_kc (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : Kc d = Kc x := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  rfl

theorem sample_karn_kc (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]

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

theorem advance_una_inner_kc (x d : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece_block = ok d) :
    Kc d = Kc x := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : Kc y = Kc x := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]
    · rw [← ok_inj hy]
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : Kc x1 = Kc x := by
    split at hx1
    · exact (advance_una_cold_kc iR iM eR eM _ _ _ _ _ _ _ hx1).trans hy1
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have r1 := sample_from_ack_kc iR iM eR eM _ _ _ _ hx2
      obtain ⟨⟨_, _⟩, _, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · exact (recovery_ack_kc iR iM eR eM _ _ _ _ hx1).trans (r1.trans hy1)
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]; exact r1.trans hy1
  split at h
  · split at h
    · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have r1 := set_retransmit_kc iR iM eR eM _ _ _ hx2
      rw [← ok_inj h]; exact r1.trans h1
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          have r1 := set_retransmit_kc iR iM eR eM _ _ _ hx2
          rw [← ok_inj h]; exact r1.trans h1
        · rw [← ok_inj h]; exact h1
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        have r1 := set_retransmit_kc iR iM eR eM _ _ _ hx2
        rw [← ok_inj h]; exact r1.trans h1
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    have h2 : Kc x2 = Kc x := by
      split at hx2
      · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
      · split at hx2
        · split at hx2
          · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
          · split at hx2
            · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
            · rw [← ok_inj hx2]; exact h1
        · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (rw [← ok_inj h]; exact h2)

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

theorem duplicate_kc (x d : conn.Conn B E) (window : U16) (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨first, firstRun, h⟩ := bind_ok_inv h
  have firstFrame : Kc first = Kc x := by
    split at firstRun
    · obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM _ first false firstRun
      rfl
    · rw [← ok_inj firstRun]
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      rw [hd]
      exact firstFrame
    · rw [← ok_inj h]
      exact firstFrame
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨sc, _⟩, scRun, h⟩ := bind_ok_inv h
    have hsc : sc = first.incarnation.send_cold := by
      split at scRun
      · obtain ⟨_, _, scRun⟩ := bind_ok_inv scRun
        exact (Prod.mk.inj (ok_inj scRun)).1.symm
      · exact (Prod.mk.inj (ok_inj scRun)).1.symm
    subst hsc
    obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨credited, creditRun, h⟩ := bind_ok_inv h
    have creditFrame : Kc credited = Kc x := by
      split at creditRun
      · unfold conn.Conn.end_limited_credit at creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
      · obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨_, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨third, thirdRun, h⟩ := bind_ok_inv h
    have thirdFrame : Kc third = Kc x := by
      split at thirdRun
      · obtain ⟨cleared, clearedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have clearedFrame : Kc cleared = Kc x :=
          (clear_limited_kc iR iM eR eM _ cleared clearedRun).trans creditFrame
        obtain ⟨prepared, preparedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have preparedFrame : Kc prepared = Kc x := by
          split at preparedRun
          · rw [← ok_inj preparedRun]
            exact clearedFrame
          · exact (init_recovery_budget_kc iR iM eR eM _ prepared _ _ _ preparedRun).trans clearedFrame
        obtain ⟨capped, cappedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have cappedFrame : Kc capped = Kc x := by
          split at cappedRun
          · rw [← ok_inj cappedRun]
            exact preparedFrame
          · exact (cap_successive_loss_kc iR iM eR eM _ capped _ _ _ cappedRun).trans preparedFrame
        obtain ⟨eced, ecedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have ecedFrame : Kc eced = Kc x := by
          split at ecedRun
          · iterate 3 (obtain ⟨_, _, ecedRun⟩ := bind_ok_inv ecedRun)
            rw [← ok_inj ecedRun]
            exact cappedFrame
          · rw [← ok_inj ecedRun]
            exact cappedFrame
        obtain ⟨⟨_, _⟩, _, thirdRun⟩ := bind_ok_inv thirdRun
        obtain ⟨⟨send, _⟩, sendRun, thirdRun⟩ := bind_ok_inv thirdRun
        have sameSend : send = eced.send := by
          split at sendRun <;> exact (Prod.mk.inj (ok_inj sendRun)).1.symm
        subst send
        obtain ⟨mask, final⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ third thirdRun
        rw [final]
        exact ecedFrame
      · rw [← ok_inj thirdRun]
        exact creditFrame
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      rw [hd]
      exact thirdFrame
    · rw [← ok_inj h]
      exact thirdFrame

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

theorem una_step_kc (x0 : conn.Conn B E) (sg : arrive.Seg) (p : U64) (c1 : Bool) (c2 : Bool → Bool)
    (bece new_sack : Bool) (y : conn.Conn B E)
    (h : (if c1 = true then
        arrive.Conn.advance_una_inner iR iM eR eM x0 p sg.stamps bece
      else do
        let b5 ← arrive.has sg.flags arrive.FIN
        if c2 b5 = true then arrive.Conn.duplicate iR iM eR eM x0 sg.window bece new_sack else ok x0) = ok y) :
    Kc y = Kc x0 := by
  split at h
  · exact advance_una_inner_kc iR iM eR eM _ _ _ _ _ h
  · obtain ⟨b5, -, h⟩ := bind_ok_inv h
    split at h
    · exact duplicate_kc iR iM eR eM _ _ _ _ _ h
    · rw [← ok_inj h]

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
    · unfold arrive.Conn.ep_round_check at run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      split at run <;> rw [← ok_inj run]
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
          replace h := (TcpLayerArrive.sack_entry_refresh iR iM eR eM budget x.incarnation.send.max).symm.trans h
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

/-- `accept_ack` keeps the marker, and a state outside SYN-RECEIVED stays outside it. -/
theorem accept_ack_keeps (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (ack : U64)
    (st : arrive.Step)
    (h : arrive.Conn.accept_ack iR iM eR eM x seg sack len ack = ok (st, d)) : Keeps x d := by
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.incarnation.state := by
    cases hx : x.incarnation.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, fun hne => hne⟩
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨recorded, learned⟩, recordedRun, h⟩ := bind_ok_inv h
    have recordedStorage : Kc recorded = Kc x := by
      split at recordedRun
      · obtain ⟨⟨_, _⟩, ingestRun, recordedRun⟩ := bind_ok_inv recordedRun
        simp only [uncurry_apply_pair] at recordedRun
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        exact (ingest_sack_kc iR iM eR eM _ _ _ _ _ _ ingestRun :)
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        rfl
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨eceRow, eceRun, h⟩ := bind_ok_inv h
    have eceStorage : Kc eceRow = Kc x := by
      split at eceRun
      · exact (handle_ece_kc iR iM eR eM _ _ eceRun).trans recordedStorage
      · rw [← ok_inj eceRun]; exact recordedStorage
    obtain ⟨⟨_, _⟩, endedRun, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, -⟩ := TcpLayerArrive.recovery_ended_read _ _ _ _ _ _ endedRun
    rw [TcpLayerArrive.conn_congestion_self] at h
    obtain ⟨advanced, advanceRun, h⟩ := bind_ok_inv h
    have advanceStorage : Kc advanced = Kc x :=
      (una_step_kc iR iM eR eM eceRow seg ack _ _ _ learned advanced advanceRun).trans eceStorage
    obtain ⟨entered, enterRun, h⟩ := bind_ok_inv h
    have enterStorage : Kc entered = Kc x := by
      split at enterRun
      · split at enterRun
        · split at enterRun
          · exact (enter_sack_kc iR iM eR eM _ _ _ enterRun).trans advanceStorage
          · rw [← ok_inj enterRun]; exact advanceStorage
        · rw [← ok_inj enterRun]; exact advanceStorage
      · rw [← ok_inj enterRun]; exact advanceStorage
    obtain ⟨window, windowRun, h⟩ := bind_ok_inv h
    have windowStorage : Kc window = Kc x := by
      split at windowRun
      · obtain ⟨_, _, windowRun⟩ := bind_ok_inv windowRun
        exact (take_window_kc iR iM eR eM _ _ _ _ _ _ windowRun).trans enterStorage
      · rw [← ok_inj windowRun]; exact enterStorage
    obtain ⟨probe, probeRun, h⟩ := bind_ok_inv h
    have probeStorage : Kc probe = Kc x := by
      split at probeRun
      · exact (zwp_acked_kc iR iM eR eM _ _ probeRun).trans windowStorage
      · rw [← ok_inj probeRun]; exact windowStorage
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨idle, idleRun, h⟩ := bind_ok_inv h
    have idleStorage : Kc idle = Kc x := by
      split at idleRun
      · exact (arm_idle_kc iR iM eR eM _ _ idleRun).trans probeStorage
      · rw [← ok_inj idleRun]; exact probeStorage
    exact (Keeps.of_kc idleStorage).trans (after_ack_keeps iR iM eR eM _ _ _ h)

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

/-- **The ACK check keeps the marker**, and a `Go` leaves the row outside SYN-RECEIVED:
there SEG.ACK at or below SND.UNA is answered with a reset, and one above it takes
`ack_of_syn` (RFC 9293 section 3.10.7.4, fifth check). -/
theorem arrive_ack_with_keeps (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (st : arrive.Step)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (st, d)) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
      (st = .Go → d.incarnation.state ≠ .SynReceived) := by
  unfold arrive.Conn.arrive_ack_with at h
  obtain ⟨ack, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, fun hg => arrive.Step.noConfusion hg⟩
  · obtain ⟨⟨s, sr⟩, hssr, h⟩ := bind_ok_inv h
    have hs : s = x.incarnation.state ∧ (sr = true ↔ x.incarnation.state = .SynReceived) := by
      cases hx : x.incarnation.state <;> simp only [hx] at hssr <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hssr) <;> simp
    obtain ⟨rfl, hsr⟩ := hs
    try simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, fun hg => arrive.Step.noConfusion hg⟩
    · rename_i hn
      obtain ⟨self1, h1, h⟩ := bind_ok_inv h
      have k1 : self1.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
          self1.incarnation.state ≠ .SynReceived := by
        split at h1
        · obtain ⟨c1, c2, _⟩ := ack_of_syn_moves iR iM eR eM _ _ _ _ _ h1
          exact ⟨c1, c2⟩
        · rename_i hn2
          rw [← ok_inj h1]
          refine ⟨rfl, fun hsrx => ?_⟩
          have hsrt : sr = true := hsr.mpr hsrx
          simp only [hsrt, Bool.true_and, Bool.true_or, decide_eq_true_eq] at hn hn2
          rw [TcpLayerArrive.uscalar_le_iff] at hn
          rw [TcpLayerArrive.uscalar_lt_iff] at hn2
          omega
      have k2 := accept_ack_keeps iR iM eR eM _ _ _ _ _ _ _ h
      exact ⟨k2.1.trans k1.1, fun _ => k2.2 k1.2⟩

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
  · rw [← ok_inj h]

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

theorem hold_early_kc (c c' : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (pos : U64)
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') : Kc c' = Kc c := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_kc iR iM eR eM _ c1 _ _ hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
        rw [hm]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_kc iR iM eR eM _ c1 _ _ hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨inserted, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases inserted with
      | none =>
        dsimp only at h
        obtain ⟨snapshot, snapshotRun, h⟩ := bind_ok_inv h
        obtain ⟨c2, evict, snapshotRun⟩ := bind_ok_inv snapshotRun
        have h2 := evict_highest_run_kc iR iM eR eM _ c2 evict
        obtain ⟨⟨added, _⟩, -, snapshotRun⟩ := bind_ok_inv snapshotRun
        simp only [uncurry_apply_pair] at snapshotRun
        rw [← ok_inj snapshotRun] at h
        cases added with
        | none => rw [← ok_inj h]; exact h2.trans h1
        | some idx =>
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
          have h3 := record_sack_recent_kc iR iM eR eM _ c3 _ _ hc3
          obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
          rw [hm]
          exact h3.trans (h2.trans h1)
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_kc iR iM eR eM _ c2 _ _ hc2
        obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
        rw [hm]; exact h2.trans h1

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

theorem join_early_held_keeps (c c' : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') : Keeps c c' := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have e1 : Kc c1 = Kc c := by
    split at hc1
    · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      simp only [lift, bind_ok] at hc1
      obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc1
      rw [hm]
    · rw [← ok_inj hc1]
  split at h
  · exact (Keeps.of_kc e1).trans (arrive_fin_keeps iR iM eR eM _ c' h)
  · rw [← ok_inj h]; exact Keeps.of_kc e1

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

theorem take_text_keeps (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (w : Bool) (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) : Keeps c c' := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_kc iR iM eR eM _ c1 _ _ _ _ hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact Keeps.of_kc h1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact Keeps.of_kc rfl
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : Keeps c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair, lift, bind_ok] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact Keeps.of_kc rfl
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_kc iR iM eR eM _ c2 _ _ hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : Keeps c2 c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact Keeps.of_kc rfl
            · exact (join_early_held_keeps iR iM eR eM _ c3 hc3 :)
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact (Keeps.of_kc h2).trans h3
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_kc iR iM eR eM _ c2 hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact h1.trans (Keeps.of_kc h2)

/-- A reset outside SYN-RECEIVED closes the row and keeps the crossing marker. -/
private theorem reset_marker_closed (x d : conn.Conn B E) (hne : x.incarnation.state ≠ .SynReceived)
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

/-- A reset outside SYN-RECEIVED preserves the crossing marker. -/
theorem reset_cr (x d : conn.Conn B E) (hne : x.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM x = ok d) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing :=
  (reset_marker_closed iR iM eR eM x d hne h).1

/-- The text step keeps the crossing marker and cannot enter SYN-RECEIVED
from a row already outside it. -/
theorem arrive_text_keeps (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hne : c.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    Keeps c c' := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s, _⟩, hst, h⟩ := bind_ok_inv h
  have hs : s = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hst <;> exact (Prod.mk.inj (ok_inj hst)).1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : Kc c1 = Kc c := by
    split at hc1
    · exact (note_urgent_kc iR iM eR eM _ c1 _ _ hc1 :)
    · rw [← ok_inj hc1]
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : Keeps c1 c2 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_keeps iR iM eR eM _ c3 _ _ _ _ hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact Keeps.of_kc rfl
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact Keeps.of_kc rfl
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact Keeps.of_kc rfl
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : Keeps c2 c3 := by
    split at hc3
    · split at hc3
      · exact (arrive_fin_keeps iR iM eR eM _ c3 hc3 :)
      · rw [← ok_inj hc3]; exact Keeps.of_kc rfl
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hc3
        exact Keeps.of_kc rfl
      · rw [← ok_inj hc3]; exact Keeps.of_kc rfl
  have k : Keeps c c3 := ((Keeps.of_kc h1).trans h2).trans h3
  split at h
  · obtain ⟨marker, closed⟩ := reset_marker_closed iR iM eR eM c3 c' (k.2 hne) h
    exact ⟨marker.trans k.1, fun _ state => conn.State.noConfusion (closed.symm.trans state)⟩
  · rw [← ok_inj h]
    exact k

/-- The text step keeps the crossing marker of a row outside SYN-RECEIVED. -/
theorem arrive_text_cr (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hne : c.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    c'.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing :=
  (arrive_text_keeps iR iM eR eM c c' seg bytes hne h).1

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

/-- **`arrive_open_general_with` on a segment with neither SYN nor RST keeps the crossing
marker**: the RST and SYN checks do not run, the out-of-window check marks only a SYN,ACK,
and the text step runs only after a `Go` of the ACK check, outside SYN-RECEIVED. -/
theorem general_crossing (c c1 : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (reply : arrive.Reply)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce = ok (reply, c1)) :
    c1.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing := by
  unfold arrive.Conn.arrive_open_general_with at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have hbf : b = false := by
    rw [TcpLayerArrive.has_rst] at hb
    rw [← ok_inj hb]; exact hrst
  subst hbf
  rcases ite_ok_cases h with ⟨hbt, -⟩ | ⟨-, h⟩
  · exact absurd hbt Bool.false_ne_true
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [← (Prod.mk.inj (ok_inj h)).2]
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  have hb4f : b4 = false := by
    rw [TcpLayerArrive.has_syn] at hb4
    rw [← ok_inj hb4]; exact hsyn
  subst hb4f
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  try simp only [lift, bind_ok] at h
  rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← (Prod.mk.inj (ok_inj h)).2]
    · try simp only [lift, bind_ok] at h
      obtain ⟨self1, h1, h⟩ := bind_ok_inv h
      have e1 : self1.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing := by
        rcases ite_ok_cases h1 with ⟨hmask, h1⟩ | ⟨-, h1⟩
        · exact absurd (syn_on_crossing_mask _ hmask) (by rw [hsyn]; exact Bool.false_ne_true)
        · rw [← ok_inj h1]
      obtain ⟨self2, h2, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact (time_wait_again_cr iR iM eR eM _ _ _ _ _ h2).trans e1
  · rcases ite_ok_cases h with ⟨hb4t, -⟩ | ⟨-, h⟩
    · exact absurd hb4t Bool.false_ne_true
    rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact (ack_before_syn_ack_cr iR iM eR eM _ _ _ _ h :)
      · obtain ⟨⟨reply1, self1⟩, h1, h⟩ := bind_ok_inv h
        try simp only [uncurry_apply_pair] at h
        obtain ⟨k1, kgo⟩ := arrive_ack_with_keeps iR iM eR eM _ _ _ _ _ _ h1
        obtain ⟨b7, hb7, h⟩ := bind_ok_inv h
        rcases ite_ok_cases h with ⟨hb7t, h⟩ | ⟨-, h⟩
        · have hgo : reply1 = .Go := by
            cases reply1
            · rfl
            · rw [← ok_inj hb7] at hb7t; cases hb7t
            · rw [← ok_inj hb7] at hb7t; cases hb7t
          have hne := kgo hgo
          obtain ⟨self2, h2, h⟩ := bind_ok_inv h
          have e2 := heard_kc iR iM eR eM _ _ _ h2
          obtain ⟨self3, h3, h⟩ := bind_ok_inv h
          have e3 : Kc self3 = Kc self2 := by
            rcases ite_ok_cases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
            · obtain ⟨⟨_, _⟩, -, h3⟩ := bind_ok_inv h3
              try simp only [uncurry_apply_pair] at h3
              rcases ite_ok_cases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
              · exact (note_timestamp_kc iR iM eR eM _ _ _ h3 :)
              · rw [← ok_inj h3]
            · rw [← ok_inj h3]
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
          try simp only [uncurry_apply_pair] at h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨self4, h4, h⟩ := bind_ok_inv h
          have e4 : Kc self4 = Kc self3 := by
            rcases ite_ok_cases h4 with ⟨-, h4⟩ | ⟨-, h4⟩
            · exact (refresh_cold_mask_kc iR iM eR eM _ _ h4 :)
            · rw [← ok_inj h4]
          have e41 : Kc self4 = Kc self1 := e4.trans (e3.trans e2)
          have hne4 : self4.incarnation.state ≠ .SynReceived :=
            fun he => hne ((congrArg Prod.snd e41).symm.trans he)
          have ec4 : self4.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing :=
            (congrArg Prod.fst e41).trans k1
          obtain ⟨self5, h5, h⟩ := bind_ok_inv h
          have e5 := arrive_text_cr iR iM eR eM _ _ _ _ hne4 h5
          obtain ⟨self6, h6, h⟩ := bind_ok_inv h
          have e6 : self6.incarnation.send_cold.crossing = self5.incarnation.send_cold.crossing := by
            rcases ite_ok_cases h6 with ⟨-, h6⟩ | ⟨-, h6⟩
            · rw [← ok_inj h6]
            · obtain ⟨⟨_, _⟩, -, h6⟩ := bind_ok_inv h6
              try simp only [uncurry_apply_pair] at h6
              obtain ⟨_, -, h6⟩ := bind_ok_inv h6
              rw [← ok_inj h6]
          have ec6 := e6.trans (e5.trans ec4)
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
          try simp only [uncurry_apply_pair] at h
          rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
          · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ec6
          · obtain ⟨_, -, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
            try simp only [uncurry_apply_pair] at h
            obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
            try simp only [uncurry_apply_pair] at h
            obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
            try simp only [uncurry_apply_pair] at h
            rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
              (rw [← (Prod.mk.inj (ok_inj h)).2]; exact ec6)
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          split at h <;> (rw [← (Prod.mk.inj (ok_inj h)).2]; exact k1)
    · rw [← (Prod.mk.inj (ok_inj h)).2]

end general

/-- **`GeneralKeepsAwaited`**: a run of `arrive_open_general_with` on a SYN-RECEIVED row not
marked `Arrived`, of a segment with neither SYN nor RST, leaves the row unmarked. -/
theorem generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited := by
  intro B E iR iM eR eM c c1 sg bytes sack sackLen ce reply _ hna hsyn hrst h
  rw [general_crossing iR iM eR eM c c1 sg bytes sack sackLen ce reply hsyn hrst h]
  exact hna

end TcpLayerTopHandshakeSynRecvKeepsAwaited

#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_ack_with_keeps
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_text_cr
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_text_keeps
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.general_crossing
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited
