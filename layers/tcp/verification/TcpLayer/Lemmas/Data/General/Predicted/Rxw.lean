import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Arrive.SampleFromAck

/-! # `advance_una` never reads the last ACK's window field (`TcpLayerTopDataGeneralPredictedRxw`)

`arrive_open`'s predicted pure-ACK branch records the segment's window field
(`has_rx_ack_window`, `last_rx_ack_window`) before it calls `advance_una`;
`arrive_ack_with`, on the general path, records it after `advance_una_inner`.
Neither `advance_una_inner` nor any function it calls reads those two fields,
so the order does not matter:

* `advance_una_inner_rxw`, `advance_una_rxw`: running on a row with the two
  fields set (`rxw a b x`) answers the row the run on `x` answers, with the
  two fields set the same way.
* `TcpLayerTopDataGeneralPredictedRxwKeeps` has what the run keeps.

Every lemma unfolds only its own function; the functions it calls are used
through their own lemmas here, or are value readers (`rxw` reads through).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopDataGeneralPredictedRxw

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- The row with the last ACK's window field recorded as `a`, `b`. -/
@[reducible] def rxw {B E : Type} (a : Bool) (b : U16) (x : conn.Conn B E) : conn.Conn B E :=
  { x with incarnation := { x.incarnation with has_rx_ack_window := a, last_rx_ack_window := b } }

theorem rxw_self {B E : Type} (x : conn.Conn B E) :
    rxw x.has_rx_ack_window x.last_rx_ack_window x = x := by
  cases x; rfl

theorem rxw_rxw {B E : Type} (a a' : Bool) (b b' : U16) (x : conn.Conn B E) :
    rxw a b (rxw a' b' x) = rxw a b x := by
  cases x; rfl

/-- A `do` block whose first step answers `v` answers what its rest answers on `v`. -/
theorem bind_ok_step {α β : Type} {m : Result α} {f : α → Result β} {v : α} {y : β}
    (hm : m = Result.ok v) (hf : f v = Result.ok y) : (do let x ← m; f x) = Result.ok y := by
  rw [hm, bind_ok]; exact hf

section rxw
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## Value readers -/

theorem tx_tsval_rxw (x : conn.Conn B E) (a : Bool) (b : U16) :
    conn.Conn.tx_tsval iR iM eR eM (rxw a b x) = conn.Conn.tx_tsval iR iM eR eM x := by
  rewrite [conn.Conn.tx_tsval_eq]; rfl

theorem rto_ms_rxw (x : conn.Conn B E) (a : Bool) (b : U16) :
    conn.Conn.rto_ms iR iM eR eM (rxw a b x) = conn.Conn.rto_ms iR iM eR eM x := by
  rw [TcpEffect.rto_ms_eq, TcpEffect.rto_ms_eq]; rfl

theorem unsent_rxw (x : conn.Conn B E) (a : Bool) (b : U16) :
    conn.Conn.unsent iR iM eR eM (rxw a b x) = conn.Conn.unsent iR iM eR eM x := by
  simp only [conn.Conn.unsent_eq] <;> rfl

theorem idle_on_rxw (x : conn.Conn B E) (a : Bool) (b : U16) :
    alive.Conn.idle_on iR iM eR eM (rxw a b x) = alive.Conn.idle_on iR iM eR eM x := by
  rw [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idle_on_eq]; rfl

/-! ## Row writers -/

theorem set_retransmit_rxw (x d : conn.Conn B E) (t : U64) (a : Bool) (b : U16)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) :
    conn.Conn.set_retransmit iR iM eR eM (rxw a b x) t = ok (rxw a b d) := by
  rewrite [conn.Conn.set_retransmit_eq] at h ⊢
  dsimp only [rxw]
  obtain ⟨t1, ht1, h⟩ := bind_ok_inv h
  refine bind_ok_step ht1 ?_
  obtain rfl := ok_inj h
  rfl

theorem observe_rtt_rxw (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) (r : U64) (a : Bool) (b : U16)
    (h : arrive.Conn.observe_rtt iR iM eR eM x ob = ok (r, d)) :
    arrive.Conn.observe_rtt iR iM eR eM (rxw a b x) ob = ok (r, rxw a b d) := by
  cases (TcpEffect.observe_rtt_effect iR iM eR eM x d ob r).mp h with
  | run elapsedOf observe =>
    exact (TcpEffect.observe_rtt_effect iR iM eR eM _ _ ob r).mpr (.run elapsedOf observe)

theorem sample_rxw (x d : conn.Conn B E) (echo : U32) (r : U64) (a : Bool) (b : U16)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok (r, d)) :
    arrive.Conn.sample iR iM eR eM (rxw a b x) echo = ok (r, rxw a b d) := by
  cases (TcpEffect.sample_effect iR iM eR eM x d echo r).mp h with
  | rejected clock old =>
    exact (TcpEffect.sample_effect iR iM eR eM _ _ echo _).mpr (.rejected clock old)
  | observed clock fresh observe =>
    exact (TcpEffect.sample_effect iR iM eR eM _ _ echo r).mpr
      (.observed clock fresh (observe_rtt_rxw iR iM eR eM _ _ _ r a b observe))

theorem sample_karn_rxw (x d : conn.Conn B E) (r : U64) (a : Bool) (b : U16)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok (r, d)) :
    arrive.Conn.sample_karn iR iM eR eM (rxw a b x) = ok (r, rxw a b d) := by
  cases (TcpEffect.sample_karn_effect iR iM eR eM x d r).mp h with
  | early before =>
    exact (TcpEffect.sample_karn_effect iR iM eR eM _ _ _).mpr (.early before)
  | observed after observe =>
    exact (TcpEffect.sample_karn_effect iR iM eR eM _ _ r).mpr
      (.observed after (observe_rtt_rxw iR iM eR eM _ _ _ r a b observe))

private theorem rxw_rounded (x : conn.Conn B E) (ack : U64) (pass : Bool) (a : Bool) (b : U16) :
    rxw a b (TcpEffect.rounded x ack pass) = TcpEffect.rounded (rxw a b x) ack pass := by
  cases pass <;> rfl

private theorem rxw_sampled (x : conn.Conn B E) (pass : Bool) (r : U64) (a : Bool) (b : U16) :
    rxw a b (TcpEffect.sampled x pass r) = TcpEffect.sampled (rxw a b x) pass r := by
  unfold TcpEffect.sampled; split <;> rfl

theorem sample_from_ack_rxw (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (a : Bool) (b : U16)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    arrive.Conn.sample_from_ack iR iM eR eM (rxw a b x) stamps ack = ok (rxw a b d) := by
  cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
  | @echoed _ r _ _ _ first skip on carried sample =>
    rw [rxw_sampled]
    exact (TcpEffect.sample_from_ack_effect iR iM eR eM _ _ stamps ack).mpr
      (.echoed first skip on carried (rxw_rounded x ack _ a b ▸ sample_rxw iR iM eR eM _ _ _ r a b sample))
  | unechoed first skip on none =>
    rw [rxw_rounded]
    exact (TcpEffect.sample_from_ack_effect iR iM eR eM _ _ stamps ack).mpr (.unechoed first skip on none)
  | @timed _ r _ first active reached sample =>
    rw [rxw_sampled]
    exact (TcpEffect.sample_from_ack_effect iR iM eR eM _ _ stamps ack).mpr
      (.timed first active reached (rxw_rounded x ack _ a b ▸ sample_karn_rxw iR iM eR eM _ _ r a b sample))
  | untimed first skip off =>
    rw [rxw_rounded]
    exact (TcpEffect.sample_from_ack_effect iR iM eR eM _ _ stamps ack).mpr (.untimed first skip off)

theorem refresh_cold_mask_rxw (x d : conn.Conn B E) (a : Bool) (b : U16)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    conn.Conn.refresh_cold_mask iR iM eR eM (rxw a b x) = ok (rxw a b d) := by
  simp only [conn.Conn.refresh_cold_mask_eq] at h ⊢
  dsimp only [rxw]
  obtain ⟨⟨r0, f0⟩, h0, h⟩ := bind_ok_inv h
  refine bind_ok_step h0 ?_
  obtain ⟨kt, ht, h⟩ := bind_ok_inv h
  refine bind_ok_step ht ?_
  obtain ⟨⟨o1, f1⟩, h1, h⟩ := bind_ok_inv h
  refine bind_ok_step h1 ?_
  obtain ⟨⟨e2, f2⟩, h2, h⟩ := bind_ok_inv h
  refine bind_ok_step h2 ?_
  obtain ⟨⟨e3, f3⟩, h3, h⟩ := bind_ok_inv h
  refine bind_ok_step h3 ?_
  obtain ⟨⟨s4, f4⟩, h4, h⟩ := bind_ok_inv h
  refine bind_ok_step h4 ?_
  obtain ⟨⟨s5, f5⟩, h5, h⟩ := bind_ok_inv h
  refine bind_ok_step h5 ?_
  obtain ⟨⟨g6, f6⟩, h6, h⟩ := bind_ok_inv h
  refine bind_ok_step h6 ?_
  obtain ⟨k7, h7, h⟩ := bind_ok_inv h
  refine bind_ok_step h7 ?_
  obtain ⟨k8, h8, h⟩ := bind_ok_inv h
  refine bind_ok_step h8 ?_
  obtain ⟨k9, h9, h⟩ := bind_ok_inv h
  refine bind_ok_step h9 ?_
  obtain ⟨k10, h10, h⟩ := bind_ok_inv h
  refine bind_ok_step h10 ?_
  obtain ⟨k11, h11, h⟩ := bind_ok_inv h
  refine bind_ok_step h11 ?_
  obtain ⟨k12, h12, h⟩ := bind_ok_inv h
  refine bind_ok_step h12 ?_
  obtain ⟨k13, h13, h⟩ := bind_ok_inv h
  refine bind_ok_step h13 ?_
  obtain ⟨k14, h14, h⟩ := bind_ok_inv h
  refine bind_ok_step h14 ?_
  obtain ⟨k15, h15, h⟩ := bind_ok_inv h
  refine bind_ok_step h15 ?_
  obtain ⟨k16, h16, h⟩ := bind_ok_inv h
  refine bind_ok_step h16 ?_
  obtain rfl := ok_inj h
  rfl

theorem advance_una_cubic_rxw (x d : conn.Conn B E) (ack acked next : U64) (a : Bool) (b : U16)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    arrive.Conn.advance_una_cubic iR iM eR eM (rxw a b x) ack acked next = ok (rxw a b d) := by
  unfold arrive.Conn.advance_una_cubic at h ⊢
  dsimp only [rxw]
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  refine bind_ok_step ho ?_
  obtain ⟨rt, hrt, h⟩ := bind_ok_inv h
  refine bind_ok_step hrt ?_
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  refine bind_ok_step hfl ?_
  obtain ⟨u, hu, h⟩ := bind_ok_inv h
  refine bind_ok_step hu ?_
  obtain ⟨⟨cg, cb⟩, hcg, h⟩ := bind_ok_inv h
  refine bind_ok_step hcg ?_
  obtain rfl := ok_inj h
  rfl

theorem sack_recovery_rxw (x d : conn.Conn B E) (a : Bool) (b : U16)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    arrive.Conn.sack_recovery iR iM eR eM (rxw a b x) = ok (rxw a b d) := by
  unfold arrive.Conn.sack_recovery at h ⊢
  dsimp only [rxw]
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  refine bind_ok_step hedge ?_
  obtain ⟨pipe, hpipe, h⟩ := bind_ok_inv h
  refine bind_ok_step hpipe ?_
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  refine bind_ok_step hfl ?_
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  refine bind_ok_step hcg ?_
  obtain ⟨⟨r, bb⟩, hr, h⟩ := bind_ok_inv h
  refine bind_ok_step hr ?_
  try simp only [uncurry_apply_pair] at h ⊢
  try dsimp only at h ⊢
  cases bb
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      obtain rfl := ok_inj h
      rfl
    · rename_i hc
      simp only [hc, ↓reduceIte]
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      refine bind_ok_step hi ?_
      split at h
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        obtain rfl := ok_inj h
        rfl
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        refine bind_ok_step hi1 ?_
        obtain ⟨⟨i2, i3⟩, hi2, h⟩ := bind_ok_inv h
        refine bind_ok_step hi2 ?_
        try simp only [uncurry_apply_pair] at h ⊢
        try dsimp only at h ⊢
        split at h
        · rename_i hc3
          simp only [hc3, ↓reduceIte]
          obtain rfl := ok_inj h
          rfl
        · rename_i hc3
          simp only [hc3, ↓reduceIte]
          obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
          refine bind_ok_step hi4 ?_
          obtain rfl := ok_inj h
          rfl
  · simp only [↓reduceIte] at h ⊢
    obtain rfl := ok_inj h
    rfl

theorem recovery_acked_rxw (x d : conn.Conn B E) (a : Bool) (b : U16)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    arrive.Conn.recovery_acked iR iM eR eM (rxw a b x) = ok (rxw a b d) := by
  unfold arrive.Conn.recovery_acked at h ⊢
  dsimp only [rxw]
  obtain ⟨⟨r, bb⟩, hr, h⟩ := bind_ok_inv h
  refine bind_ok_step hr ?_
  try simp only [uncurry_apply_pair] at h ⊢
  try dsimp only at h ⊢
  cases bb
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain rfl := ok_inj h
    rfl
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨⟨r1, b1⟩, hr1, h⟩ := bind_ok_inv h
    refine bind_ok_step hr1 ?_
    try simp only [uncurry_apply_pair] at h ⊢
    try dsimp only at h ⊢
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · rename_i hc
        simp only [hc, ↓reduceIte]
        obtain rfl := ok_inj h
        rfl
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        obtain rfl := ok_inj h
        rfl
    · simp only [↓reduceIte] at h ⊢
      exact sack_recovery_rxw iR iM eR eM _ _ a b h

private theorem clear_limited_transmit_rxw (x d : conn.Conn B E) (a : Bool) (b : U16)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    conn.Conn.clear_limited_transmit iR iM eR eM (rxw a b x) = ok (rxw a b d) := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at h ⊢
  simp only [rxw, lift, bind_ok]
  simp only [lift, bind_ok] at h
  split at h <;> rename_i hbit <;> simp only [hbit, ↓reduceIte] <;>
    rw [← ok_inj h]; rfl

private theorem ep_round_check_rxw (x d : conn.Conn B E) (covered a : Bool) (b : U16)
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) :
    arrive.Conn.ep_round_check iR iM eR eM (rxw a b x) covered = ok (rxw a b d) := by
  unfold arrive.Conn.ep_round_check at h ⊢
  dsimp only [rxw]
  cases hrp : x.incarnation.congestion.repair <;>
    simp only [hrp, bind_ok, uncurry_apply_pair] at h ⊢ <;>
    split at h <;> rename_i ht <;> simp only [ht, ↓reduceIte] <;>
    rw [← ok_inj h] <;> rfl

private theorem ep_round_ack_rxw (x d : conn.Conn B E) (ack : U64) (a : Bool) (b : U16)
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) :
    arrive.Conn.ep_round_ack iR iM eR eM (rxw a b x) ack = ok (rxw a b d) := by
  unfold arrive.Conn.ep_round_ack at h ⊢
  exact ep_round_check_rxw iR iM eR eM x d _ a b h

private theorem finish_fast_recovery_rxw (x d : conn.Conn B E) (ack : U64)
    (a : Bool) (b : U16) (h : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d) :
    arrive.Conn.finish_fast_recovery iR iM eR eM (rxw a b x) ack = ok (rxw a b d) := by
  unfold arrive.Conn.finish_fast_recovery at h ⊢
  dsimp only [rxw]
  split at h
  · rename_i flight
    simp only [flight, ↓reduceIte]
    obtain ⟨_, bound, h⟩ := bind_ok_inv h
    refine bind_ok_step bound ?_
    simp only [lift, bind_ok] at h ⊢
    obtain ⟨_, endRun, h⟩ := bind_ok_inv h
    refine bind_ok_step endRun ?_
    rw [← ok_inj h]
  · rename_i flight
    simp only [flight, ↓reduceIte]
    rw [← ok_inj h]

theorem recovery_ack_rxw (x d : conn.Conn B E) (acked ack : U64) (a : Bool) (b : U16)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    arrive.Conn.recovery_ack iR iM eR eM (rxw a b x) acked ack = ok (rxw a b d) := by
  unfold arrive.Conn.recovery_ack at h ⊢
  dsimp only [rxw]
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  refine bind_ok_step (ep_round_ack_rxw iR iM eR eM x i ack a b hi) ?_
  dsimp only [rxw]
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  refine bind_ok_step hcg ?_
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  refine bind_ok_step (recovery_acked_rxw iR iM eR eM _ _ a b hs1) ?_
  dsimp only [rxw]
  split at h
  · rename_i hg
    simp only [hg, ↓reduceIte]
    obtain ⟨finished, run, h⟩ := bind_ok_inv h
    refine bind_ok_step (finish_fast_recovery_rxw iR iM eR eM s1 finished ack a b run) ?_
    exact refresh_cold_mask_rxw iR iM eR eM _ _ a b h
  · rename_i hg
    simp only [hg, ↓reduceIte]
    obtain rfl := ok_inj h
    rfl

theorem advance_una_cold_rxw (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool) (a : Bool) (b : U16)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece_block = ok d) :
    arrive.Conn.advance_una_cold iR iM eR eM (rxw a b x) una ack acked stamps ece_block =
      ok (rxw a b d) := by
  unfold arrive.Conn.advance_una_cold at h ⊢
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  refine bind_ok_step (clear_limited_transmit_rxw iR iM eR eM x cleared a b clearRun) ?_
  dsimp only [rxw]
  obtain ⟨bu, hbu, h⟩ := bind_ok_inv h
  refine bind_ok_step hbu ?_
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  refine bind_ok_step hr ?_
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  refine bind_ok_step (sample_from_ack_rxw iR iM eR eM _ _ _ _ a b hx1) ?_
  dsimp only [rxw]
  obtain ⟨⟨r1, fast⟩, hr1, h⟩ := bind_ok_inv h
  refine bind_ok_step hr1 ?_
  dsimp only at h ⊢
  obtain ⟨ep, hep, h⟩ := bind_ok_inv h
  refine bind_ok_step (v := rxw a b ep) ?_ ?_
  · split at hep
    · rename_i hfast
      simp only [hfast, ↓reduceIte]
      exact ep_round_ack_rxw iR iM eR eM _ _ _ a b hep
    · rename_i hfast
      simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      rw [← ok_inj hep]
  · dsimp only [rxw]
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    refine bind_ok_step (v := rxw a b x2) ?_ ?_
    · split at hx2
      · rename_i hece
        simp only [hece, ↓reduceIte]
        split at hx2
        · rename_i hf
          simp only [hf, ↓reduceIte]
          split at hx2
          · rename_i hg
            simp only [hg, ↓reduceIte]
            obtain ⟨cap, hcap, hx2⟩ := bind_ok_inv hx2
            refine bind_ok_step hcap ?_
            obtain ⟨cap2, hcap2, hx2⟩ := bind_ok_inv hx2
            refine bind_ok_step hcap2 ?_
            obtain rfl := ok_inj hx2
            rfl
          · rename_i hg
            simp only [hg, ↓reduceIte]
            -- A partial ACK with ECE takes the deflated cwnd when smaller.
            obtain ⟨cc, hcc, hx2⟩ := bind_ok_inv hx2
            refine bind_ok_step hcc ?_
            obtain ⟨i1, hi1, hx2⟩ := bind_ok_inv hx2
            refine bind_ok_step hi1 ?_
            exact recovery_acked_rxw iR iM eR eM _ _ a b hx2
        · rename_i hf
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          obtain rfl := ok_inj hx2
          rfl
      · rename_i hece
        simp only [hece, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨x3, hx3, hx2⟩ := bind_ok_inv hx2
        refine bind_ok_step (v := rxw a b x3) ?_ ?_
        · cases hca : ep.settings.algorithm <;> simp only [hca] at hx3 ⊢
          · obtain ⟨cn, hcn, hx3⟩ := bind_ok_inv hx3
            refine bind_ok_step hcn ?_
            obtain rfl := ok_inj hx3
            rfl
          · exact advance_una_cubic_rxw iR iM eR eM _ _ _ _ _ a b hx3
        · dsimp only [rxw]
          split at hx2
          · rename_i hf
            simp only [hf, ↓reduceIte]
            exact recovery_acked_rxw iR iM eR eM _ _ a b hx2
          · rename_i hf
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            obtain rfl := ok_inj hx2
            rfl
    · dsimp only [rxw]
      obtain ⟨finished, run, h⟩ := bind_ok_inv h
      refine bind_ok_step (v := rxw a b finished) ?_ ?_
      · split at run
        · rename_i active
          simp only [active, ↓reduceIte]
          exact finish_fast_recovery_rxw iR iM eR eM _ _ ack a b run
        · rename_i active
          simp only [active, ↓reduceIte]
          obtain ⟨_, prev, run⟩ := bind_ok_inv run
          refine bind_ok_step prev ?_
          rw [← ok_inj run]
      · exact refresh_cold_mask_rxw iR iM eR eM _ _ a b h

/-- `left_handshake_edge` (SND.UNA leaving ISS or ISS + 1) never reads the
window field. -/
theorem left_handshake_edge_rxw (x d : conn.Conn B E) (una ack : U64) (a : Bool) (b : U16)
    (h : arrive.Conn.left_handshake_edge iR iM eR eM x una ack = ok d) :
    arrive.Conn.left_handshake_edge iR iM eR eM (rxw a b x) una ack = ok (rxw a b d) := by
  unfold arrive.Conn.left_handshake_edge at h ⊢
  dsimp only [rxw]
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  refine bind_ok_step ht ?_
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  refine bind_ok_step hi ?_
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  refine bind_ok_step hi4 ?_
  obtain rfl := ok_inj h
  rfl

theorem advance_una_inner_rxw (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (ece : Bool) (a : Bool) (b : U16)
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d) :
    arrive.Conn.advance_una_inner iR iM eR eM (rxw a b x) ack stamps ece = ok (rxw a b d) := by
  unfold arrive.Conn.advance_una_inner at h ⊢
  dsimp only [rxw]
  obtain ⟨⟨f, fa⟩, hf, h⟩ := bind_ok_inv h
  refine bind_ok_step hf ?_
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  refine bind_ok_step hi ?_
  obtain ⟨ts, hts, h⟩ := bind_ok_inv h
  refine bind_ok_step hts ?_
  obtain ⟨te, hte, h⟩ := bind_ok_inv h
  refine bind_ok_step hte ?_
  obtain ⟨acked, hacked, h⟩ := bind_ok_inv h
  refine bind_ok_step hacked ?_
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  refine bind_ok_step hr ?_
  obtain ⟨⟨fb, f1⟩, hfl, h⟩ := bind_ok_inv h
  refine bind_ok_step hfl ?_
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  refine bind_ok_step hb1 ?_
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  refine bind_ok_step hi2 ?_
  obtain ⟨x0, hx0, h⟩ := bind_ok_inv h
  have hx0' : (if x.send.una <= i then
      arrive.Conn.left_handshake_edge iR iM eR eM
        (rxw a b { x with
          incarnation := { x.incarnation with send := { x.incarnation.send with una := ack, next := i2, fin := f } },
          owes := b1, flight := f1, send_buffer := r })
        x.send.una ack
    else ok (rxw a b { x with
          incarnation := { x.incarnation with send := { x.incarnation.send with una := ack, next := i2, fin := f } },
          owes := b1, flight := f1, send_buffer := r })) =
      ok (rxw a b x0) := by
    split at hx0
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact left_handshake_edge_rxw iR iM eR eM _ _ _ _ a b hx0
    · rename_i hc
      simp only [hc, ↓reduceIte]
      obtain rfl := ok_inj hx0
      rfl
  refine bind_ok_step hx0' ?_
  dsimp only [rxw]
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  refine bind_ok_step (v := rxw a b x1) ?_ ?_
  · split at hx1
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact advance_una_cold_rxw iR iM eR eM _ _ _ _ _ _ _ a b hx1
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      refine bind_ok_step (sample_from_ack_rxw iR iM eR eM _ _ _ _ a b hx2) ?_
      dsimp only [rxw]
      obtain ⟨⟨r1, bb⟩, hr1, hx1⟩ := bind_ok_inv hx1
      refine bind_ok_step hr1 ?_
      try simp only [uncurry_apply_pair] at hx1 ⊢
      try dsimp only at hx1 ⊢
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx1 ⊢
        obtain ⟨cn, hcn, hx1⟩ := bind_ok_inv hx1
        refine bind_ok_step hcn ?_
        obtain rfl := ok_inj hx1
        rfl
      · simp only [↓reduceIte] at hx1 ⊢
        exact recovery_ack_rxw iR iM eR eM _ _ _ _ a b hx1
  · dsimp only [rxw]
    split at h
    · rename_i hg
      simp only [hg, ↓reduceIte]
      split at h
      · rename_i h0
        simp only [h0, ↓reduceIte]
        obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        refine bind_ok_step (set_retransmit_rxw iR iM eR eM _ _ _ a b hx2) ?_
        obtain rfl := ok_inj h
        rfl
      · rename_i h0
        simp only [h0, ↓reduceIte]
        split at h
        · rename_i hth
          simp only [hth, ↓reduceIte]
          obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
          refine bind_ok_step hi5 ?_
          split at h
          · rename_i hc
            simp only [hth, Bool.not_true, Bool.and_false, Bool.false_or] at hc ⊢
            simp only [hc, ↓reduceIte]
            obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
            refine bind_ok_step (set_retransmit_rxw iR iM eR eM _ _ _ a b hx2) ?_
            obtain rfl := ok_inj h
            rfl
          · rename_i hc
            simp only [hth, Bool.not_true, Bool.and_false, Bool.false_or] at hc ⊢
            simp only [hc, ↓reduceIte]
            obtain rfl := ok_inj h
            rfl
        · rename_i hth
          simp only [hth, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          refine bind_ok_step (set_retransmit_rxw iR iM eR eM _ _ _ a b hx2) ?_
          obtain rfl := ok_inj h
          rfl
    · rename_i hg
      simp only [hg, ↓reduceIte]
      obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
      refine bind_ok_step hi4 ?_
      obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      refine bind_ok_step (v := rxw a b x2) ?_ ?_
      · split at hx2
        · rename_i h0
          simp only [h0, ↓reduceIte]
          exact set_retransmit_rxw iR iM eR eM _ _ _ a b hx2
        · rename_i h0
          simp only [h0, ↓reduceIte]
          split at hx2
          · rename_i hth
            simp only [hth, ↓reduceIte]
            split at hx2
            · rename_i hfar
              simp [hth] at hfar
            · rename_i hfar
              simp only [hth, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              split at hx2
              · rename_i hgt
                simp only [hgt, ↓reduceIte]
                exact set_retransmit_rxw iR iM eR eM _ _ _ a b hx2
              · rename_i hgt
                simp only [hgt, ↓reduceIte]
                obtain rfl := ok_inj hx2
                rfl
          · rename_i hth
            simp only [hth, Bool.false_eq_true, ↓reduceIte]
            exact set_retransmit_rxw iR iM eR eM _ _ _ a b hx2
      · dsimp only [rxw]
        obtain ⟨bi, hbi, h⟩ := bind_ok_inv h
        refine bind_ok_step hbi ?_
        split at h
        · rename_i hc
          simp only [hc, ↓reduceIte]
          obtain rfl := ok_inj h
          rfl
        · rename_i hc
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          obtain rfl := ok_inj h
          rfl

theorem advance_una_rxw (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (a : Bool) (b : U16)
    (h : arrive.Conn.advance_una iR iM eR eM x ack stamps = ok d) :
    arrive.Conn.advance_una iR iM eR eM (rxw a b x) ack stamps = ok (rxw a b d) := by
  unfold arrive.Conn.advance_una at h ⊢
  exact advance_una_inner_rxw iR iM eR eM { x with recovery_exit := none } d ack stamps false a b h

end rxw

#print axioms advance_una_inner_rxw
#print axioms advance_una_rxw

end TcpLayerTopDataGeneralPredictedRxw
