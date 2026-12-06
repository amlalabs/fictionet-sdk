import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants

/-!
# Phase 4 (`TcpLayerTopTimersBurstSent`): `sent_burst_lt`, `offer_burst_le`, `choose_len_burst_le`

Proves:
- `PlanProgress`: exact 5-way progress classification of `output.Conn.plan c = ok (.Segment pl)`
- `sent_burst_lt`: `output.Conn.sent c built now = ok c1 → rowBurstLt now c c1`
- `offer_burst_le`, `choose_rows_cold_burst_le`, `choose_len_burst_le`: host `burst`
  never increases during `Tcp.choose_len` (when every row satisfies `BurstRowWf`).
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersBurstSentBits`: timer, arithmetic and flag-bit helpers
- `TcpLayerTopTimersBurstSentPlanFacts`: PlanFacts, PlanKind and PlanCursor
- `TcpLayerTopTimersBurstSentPlan`: the classification of output.Conn.plan: the facts of every plan and the plan walk
- `TcpLayerTopTimersBurstSentSentFields`: the fields after a FIN, Karn's state and the cold tail sent keeps
- `TcpLayerTopTimersBurstSentColdTail`: textColdTail: the cold transmit state of a text send
- `TcpLayerTopTimersBurstSentSentTup`: the tuple step of sent: its timer facts and the sender cursor through it
- `TcpLayerTopTimersBurstSentCursorSteps`: the sender cursor through the other steps of sent
- `TcpLayerTopTimersBurstSentSentCursor`: SentCursor, the cold end of sent and the state sent finishes in
- `TcpLayerTopTimersBurstSentSentWalkPrefix`: the walk prefix of sent: last send and retry fields
- `TcpLayerTopTimersBurstSentSentWalk`: sent_walk
- `TcpLayerTopTimersBurstSentSentFacts`: the burst, the cursor, the FIN frame and the retransmit timer after sent
- `TcpLayerTopTimersBurstSentSynOnly`: a SYN-only send: the row fields a SYN-SENT row's reads name
-/

/-! # TcpLayerTopTimersBurstSent: timer, arithmetic and flag-bit helpers -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open TcpLayerTopInv TcpLayerTopTimersBurst

open TcpLayerStepClock


open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! ## Helper bit & arithmetic lemmas -/

theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  rw [core.num.U64.saturating_add_val_eq, Nat.min_comm]
  simp [U64.max]

theorem timerReached_of_not (t clk : U64) (h : ¬ (t.val < seq.FAR.val ∧ t.val ≤ clk.val)) :
    timerReached t clk = 0 := by
  unfold timerReached; simp [h]

theorem timerReached_far (clk : U64) : timerReached seq.FAR clk = 0 := by
  unfold timerReached; simp

theorem timerReached_sat_add_pos (now d : U64) (hd : 0 < d.val) :
    timerReached (core.num.U64.saturating_add now d) now = 0 := by
  apply timerReached_of_not
  rw [sat_add_val, seq.FAR_val]
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  intro ⟨h1, h2⟩
  omega

theorem timerReached_mono_ge (t1 t2 clk : U64) (hle : t1.val ≤ t2.val) :
    timerReached t2 clk ≤ timerReached t1 clk := by
  unfold timerReached
  split
  · rename_i h2
    have h1 : t1.val < seq.FAR.val ∧ t1.val ≤ clk.val := ⟨by omega, by omega⟩
    simp [h1]
  · exact Nat.zero_le _

theorem rto_ms_val' {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (rto : U64)
    (h : conn.Conn.rto_ms iR iM eR eM c = ok rto) :
    rto.val = min c.incarnation.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hrv : r.val = c.incarnation.rtt.rto.val := by
    have hsp := RttProofs.tcp_rto_spec c.incarnation.rtt
    rw [hr] at hsp
    simpa [RttProofs.tcp] using hsp
  simp only [lift, bind_ok] at h
  have hfar128 : (UScalar.cast UScalarTy.U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]
    have hlt : seq.FAR.val < 2 ^ UScalarTy.U128.numBits := by
      rw [seq.FAR_val]; decide
    exact Nat.mod_eq_of_lt hlt
  split at h
  · rename_i hgt; obtain rfl := ok_inj h
    have : seq.FAR.val < r.val := by rw [← hfar128]; exact hgt
    omega
  · rename_i hle; obtain rfl := ok_inj h
    have hlev : r.val ≤ seq.FAR.val := by
      have : ¬ (UScalar.cast UScalarTy.U128 seq.FAR).val < r.val := hle
      rw [hfar128] at this; omega
    rw [UScalar.cast_val_eq]
    have hlt64 : r.val < 2 ^ UScalarTy.U64.numBits := by
      have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
      omega
    rw [Nat.mod_eq_of_lt hlt64, hrv]; omega

theorem add_ok_val64 (a b c : U64) (h : a + b = ok c) : c.val = a.val + b.val :=
  add_ok a b c h

theorem sub_ok_val64 (a b c : U64) (h : a - b = ok c) : b.val ≤ a.val ∧ c.val = a.val - b.val :=
  sub_ok a b c h

theorem from_u64_bool_val (b : Bool) :
    (core.convert.num.FromU64Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

private theorem syn_fin_bits_syn : ((arrive.SYN : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.SYN := by
  rewrite [arrive.SYN_eq, arrive.FIN_eq]; decide

private theorem syn_ack_bits_syn : (((arrive.SYN ||| arrive.ACK) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.SYN := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide

private theorem fin_ack_bits_fin : (((arrive.FIN ||| arrive.ACK) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.FIN := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide

theorem ack_bits_syn_fin : ((arrive.ACK : U8) &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide

private theorem ack_psh_bits_syn_fin : (((arrive.ACK ||| arrive.PSH) : U8) &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.PSH_eq, arrive.FIN_eq]; decide

private theorem ack_psh_fin_bits_fin :
    ((((arrive.ACK ||| arrive.PSH) ||| arrive.FIN) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.FIN := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.PSH_eq, arrive.FIN_eq]; decide

theorem syn_fin_nonzero_has_bit (flags : U8)
    (hne : (flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true ∨
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
  by_contra h
  have h1 : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 := by
    by_contra h1; apply h; left; simpa [bne_iff_ne] using h1
  have h2 : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = 0#u8 := by
    by_contra h2; apply h; right; simpa [bne_iff_ne] using h2
  apply hne; apply UScalar.eq_of_val_eq
  have hbv : (flags &&& (arrive.SYN ||| arrive.FIN)).bv = 0#8 := by
    apply BitVec.eq_of_getElem_eq; intro k hk
    have hs1 := congrArg (fun x : BitVec 8 => x[k]) (congrArg UScalar.bv h1)
    have hf1 := congrArg (fun x : BitVec 8 => x[k]) (congrArg UScalar.bv h2)
    have hs_k : ∀ m : Fin 8, arrive.SYN.bv[m.val]'(m.isLt) = decide (m.val = 1) := by
      rewrite [arrive.SYN_eq]; decide
    have hf_k : ∀ m : Fin 8, arrive.FIN.bv[m.val]'(m.isLt) = decide (m.val = 0) := by
      rewrite [arrive.FIN_eq]; decide
    simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or] at hs1 hf1 ⊢
    rw [hs_k ⟨k, hk⟩, hf_k ⟨k, hk⟩] at hs1 hf1 ⊢
    have h0k : (0#u8).bv[k] = false := by
      have h0 : ∀ m : Fin 8, (0#u8).bv[m.val]'(m.isLt) = false := by decide
      exact h0 ⟨k, hk⟩
    have h0k' : (0#8 : BitVec 8)[k] = false := by simp
    rw [h0k] at hs1 hf1; rw [h0k']
    by_cases hk0 : k = 0
    · subst hk0; simpa using hf1
    · by_cases hk1 : k = 1
      · subst hk1; simpa using hs1
      · simp [hk0, hk1]
  exact congrArg BitVec.toNat hbv

private theorem ack_fin_bits_fin :
    (((arrive.ACK ||| arrive.FIN) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.FIN := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide

end TcpLayerTopTimersBurstSent
