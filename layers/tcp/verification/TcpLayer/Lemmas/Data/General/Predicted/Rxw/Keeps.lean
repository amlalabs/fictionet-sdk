import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.SetRetransmit

/-! # What `advance_una` keeps (`TcpLayerTopDataGeneralPredictedRxwKeeps`)

`advance_una_inner_keeps`, `advance_una_keeps`: a run of `advance_una_inner`
(or `advance_una`) keeps the send window, the FIN, the idle switch, the
state, the receive side, the agreed options and SND.MAX. Each lemma is the frame of
its own function, in the style of `TcpLayerArrive`'s frames, and unfolds
only that function.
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

/-! ## What `advance_una` keeps -/

/-- The parts of a row `advance_una` keeps. -/
def Keeps {B E : Type} (d x : conn.Conn B E) : Prop :=
  d.send.window = x.send.window ∧ d.send.fin = x.send.fin ∧ d.idle = x.idle ∧
    d.state = x.state ∧ d.recv = x.recv ∧ d.agreed = x.agreed ∧ d.send.max = x.send.max ∧ d.settings = x.settings ∧
    d.incarnation.last_keep_alive = x.incarnation.last_keep_alive

theorem Keeps.trans {B E : Type} {p q r : conn.Conn B E} (h1 : Keeps p q) (h2 : Keeps q r) :
    Keeps p r :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

section keeps
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem set_retransmit_keeps (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : Keeps d x := by
  rewrite [conn.Conn.set_retransmit_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sample_keeps (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) : Keeps d x := by
  unfold arrive.Conn.sample at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem refresh_cold_mask_keeps (c d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok d) : Keeps d c := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c d h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sample_karn_keeps (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) : Keeps d x := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sample_from_ack_keeps (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) : Keeps d x := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, hs, h⟩ := bind_ok_inv h
  have hs_eq : s = x.agreed.stamps := by
    cases hx : x.agreed.stamps <;> rw [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hs_eq
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact (sample_karn_keeps iR iM eR eM _ _ h :)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      exact (sample_keeps iR iM eR eM _ _ _ h :)

theorem advance_una_cubic_keeps (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) : Keeps d x := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recovery_acked_keeps (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) : Keeps d x := by
  obtain ⟨h1, h2, h3⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  cases hr : x.congestion.recovery with
  | Fast =>
    cases hp : x.congestion.repair with
    | Partial => rw [h2 hr hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Sack =>
      obtain ⟨_, _, _, e, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d (h3 hr hp)
      rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | None | Timeout =>
    rw [h1 (by rw [hr]; exact fun hf => nomatch hf)]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recovery_ack_keeps (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) : Keeps d x := by
  obtain ⟨_, _, d1, _, _, hd1, hnp, hp⟩ := TcpLayerArrive.recovery_ack_steps iR iM eR eM x d acked ack h
  have p := recovery_acked_keeps iR iM eR eM _ d1 hd1
  by_cases hlt : x.congestion.recover.val < ack.val
  · obtain ⟨_, _, hd⟩ := hp hlt
    rw [hd]; exact p
  · rw [hnp hlt]; exact p

theorem advance_una_cold_keeps (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece_block = ok d) :
    Keeps d x := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearedKeeps : Keeps cleared x := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have sampleKeeps := sample_from_ack_keeps iR iM eR eM _ _ _ _ hx1
  obtain ⟨⟨r1, fast⟩, _, h⟩ := bind_ok_inv h
  dsimp only at h
  obtain ⟨ep, epRun, h⟩ := bind_ok_inv h
  have roundKeeps : Keeps ep x1 := by
    split at epRun
    · obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_ack_result iR iM eR eM _ ep ack epRun
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj epRun]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a := roundKeeps.trans (sampleKeeps.trans clearedKeeps)
  obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
  have h2 : Keeps x2 x := by
    split at hx2
    · split at hx2
      · split at hx2
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          rw [← ok_inj hx2]; exact a
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          exact (recovery_acked_keeps iR iM eR eM _ _ hx2).trans a
      · rw [← ok_inj hx2]; exact a
    · obtain ⟨x3, hx3, hx2⟩ := bind_ok_inv hx2
      have h3 : Keeps x3 x := by
        cases hca : ep.settings.algorithm <;> simp only [hca] at hx3
        · obtain ⟨_, _, hx3⟩ := bind_ok_inv hx3
          rw [← ok_inj hx3]; exact a
        · exact (advance_una_cubic_keeps iR iM eR eM _ _ _ _ _ hx3).trans a
      split at hx2
      · exact (recovery_acked_keeps iR iM eR eM _ _ hx2).trans h3
      · rw [← ok_inj hx2]; exact h3
  obtain ⟨finished, finishRun, h⟩ := bind_ok_inv h
  have keep : Keeps finished x2 := by
    split at finishRun
    · obtain ⟨_, rfl, _⟩ :=
        TcpLayerArrive.finish_fast_recovery_result iR iM eR eM _ _ ack finishRun
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, finishRun⟩ := bind_ok_inv finishRun
      rw [← ok_inj finishRun]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact (refresh_cold_mask_keeps iR iM eR eM _ _ h).trans (keep.trans h2)

theorem left_handshake_edge_keeps (x d : conn.Conn B E) (una ack : U64)
    (h : arrive.Conn.left_handshake_edge iR iM eR eM x una ack = ok d) : Keeps d x := by
  unfold arrive.Conn.left_handshake_edge at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem advance_una_inner_full_keeps (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (ece : Bool) (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d) :
    Keeps d x := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, hf, h⟩ := bind_ok_inv h
  have hf_eq : f = x.send.fin := by
    cases hx : x.send.fin <;> simp only [hx] at hf <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hf) <;>
      rfl
  subst hf_eq
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨x0, hx0, h⟩ := bind_ok_inv h
  have h0 : Keeps x0 x := by
    split at hx0
    · exact (left_handshake_edge_keeps iR iM eR eM _ _ _ _ hx0).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj hx0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : Keeps x1 x := by
    refine Keeps.trans ?_ h0
    split at hx1
    · exact (advance_una_cold_keeps iR iM eR eM _ _ _ _ _ _ _ hx1 :)
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have r := sample_from_ack_keeps iR iM eR eM _ _ _ _ hx2
      obtain ⟨⟨_, _⟩, _, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · exact (recovery_ack_keeps iR iM eR eM _ _ _ _ hx1).trans r
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]; exact r
  split at h
  · split at h
    · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have r := set_retransmit_keeps iR iM eR eM _ _ _ hx2
      rw [← ok_inj h]; exact r.trans h1
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          have r := set_retransmit_keeps iR iM eR eM _ _ _ hx2
          rw [← ok_inj h]; exact r.trans h1
        · rw [← ok_inj h]; exact h1
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        have r := set_retransmit_keeps iR iM eR eM _ _ _ hx2
        rw [← ok_inj h]; exact r.trans h1
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    have h2 : Keeps x2 x := by
      split at hx2
      · exact (set_retransmit_keeps iR iM eR eM _ _ _ hx2).trans h1
      · split at hx2
        · split at hx2
          · exact (set_retransmit_keeps iR iM eR eM _ _ _ hx2).trans h1
          · split at hx2
            · exact (set_retransmit_keeps iR iM eR eM _ _ _ hx2).trans h1
            · rw [← ok_inj hx2]; exact h1
        · exact (set_retransmit_keeps iR iM eR eM _ _ _ hx2).trans h1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (rw [← ok_inj h]; exact h2)

theorem advance_una_inner_keeps (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (ece : Bool) (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d) :
    d.send.window = x.send.window ∧ d.send.fin = x.send.fin ∧ d.idle = x.idle ∧ d.state = x.state ∧
      d.recv = x.recv ∧ d.agreed = x.agreed ∧ d.send.max = x.send.max := by
  obtain ⟨window, fin, idle, state, recv, agreed, maximum, _, _⟩ :=
    advance_una_inner_full_keeps iR iM eR eM x d ack stamps ece h
  exact ⟨window, fin, idle, state, recv, agreed, maximum⟩

theorem advance_una_keeps (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (h : arrive.Conn.advance_una iR iM eR eM x ack stamps = ok d) :
    d.send.window = x.send.window ∧ d.send.fin = x.send.fin ∧ d.idle = x.idle ∧ d.state = x.state ∧
      d.recv = x.recv ∧ d.agreed = x.agreed ∧ d.send.max = x.send.max :=
  advance_una_inner_keeps iR iM eR eM { x with recovery_exit := none } d ack stamps false h

/-- `advance_una` keeps the last keep-alive sent. -/
theorem advance_una_keeps_keep_alive (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (h : arrive.Conn.advance_una iR iM eR eM x ack stamps = ok d) :
    d.incarnation.last_keep_alive = x.incarnation.last_keep_alive :=
  (advance_una_inner_full_keeps iR iM eR eM { x with recovery_exit := none } d ack stamps false h).2.2.2.2.2.2.2.2

end keeps

#print axioms advance_una_inner_keeps
#print axioms advance_una_keeps
#print axioms advance_una_keeps_keep_alive

end TcpLayerTopDataGeneralPredictedRxw
