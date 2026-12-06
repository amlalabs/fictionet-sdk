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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Seq.Min64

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

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

/-- An ACK the check passes, in SYN-RECEIVED or a state that takes text:
the segment goes on, the receiving side as it was, in a state that takes
text. -/
private theorem arrive_ack_go_receive (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    st = .Go ∧ x1.incarnation.recv = x.incarnation.recv ∧
      (x1.incarnation.state = .Established ∨ x1.incarnation.state = .FinWait1 ∨ x1.incarnation.state = .FinWait2) := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with at h
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok] at h
  obtain ⟨lo, hlo, hlov⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  rw [hlo, bind_ok] at h
  have hin : x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ p.val ∧ p.val ≤ x.incarnation.send.max.val := by
    rw [hpv]
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, a2⟩ := hsr hs; exact ⟨by omega, a2⟩
    · exact hsy hs
  have hc2 : (decide (p < lo) || decide (p > x.incarnation.send.max)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨s, sr⟩, hssr, h⟩ := bind_ok_inv h
  have hsv : s = x.incarnation.state ∧ (x.incarnation.state = .SynReceived → sr = true) ∧
      (x.incarnation.state ≠ .SynReceived → sr = false) := by
    cases hx : x.incarnation.state <;> rw [hx] at hssr <;>
      refine ⟨(Prod.mk.inj (ok_inj hssr)).1.symm, fun e => ?_, fun e => ?_⟩ <;>
      first
      | exact (Prod.mk.inj (ok_inj hssr)).2.symm
      | cases e
      | exact absurd rfl e
  obtain ⟨rfl, hsrt, hsrf⟩ := hsv
  try simp only [uncurry_apply_pair] at h
  have hnreset : ¬ ((sr && decide (p ≤ x.incarnation.send.una)) = true) := by
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, -⟩ := hsr hs
      rw [← hpv] at a1
      have : x.incarnation.send.una.val < p.val := a1
      have : p.val ≤ x.incarnation.send.una.val := hc.2
      omega
    · rw [hsrf hs] at hc; exact Bool.false_ne_true hc.1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnreset)] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 : y1.incarnation.recv = x.incarnation.recv ∧
      (y1.incarnation.state = .Established ∨ y1.incarnation.state = .FinWait1 ∨ y1.incarnation.state = .FinWait2) := by
    split at hy1
    · obtain ⟨a, b, c⟩ := ack_of_syn_frame iR iM eR eM _ _ _ _ _ hy1
      refine ⟨a, ?_⟩
      by_cases hs : x.incarnation.state = .SynReceived
      · rcases b hs with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · rw [c hs]
        rcases hst with e | e | e | e
        · exact absurd e hs
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
    · rename_i hnot
      rw [← ok_inj hy1]
      refine ⟨rfl, ?_⟩
      rcases hst with e | e | e | e
      · exfalso
        apply hnot
        obtain ⟨a1, -⟩ := hsr e
        rw [← hpv] at a1
        have hlt : x.incarnation.send.una < p := a1
        simp only [hsrt e, Bool.true_or, Bool.true_and, decide_eq_true_eq]
        exact hlt
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  obtain ⟨off, -, h⟩ := bind_ok_inv h
  obtain ⟨i1, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1, b2⟩, hb2, h⟩ := bind_ok_inv h
  have hs1b : s1 = y1.incarnation.state ∧ b2 = false := by
    rcases f1.2 with e | e | e <;> rw [e] at hb2 ⊢ <;>
      exact ⟨(Prod.mk.inj (ok_inj hb2)).1.symm, (Prod.mk.inj (ok_inj hb2)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hs1b
  have h0gt : ¬ (0#u8 > 0#u8) := by decide
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨s2, b3⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, decide_eq_false h0gt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨e0, b4⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨y0, hy0, h⟩ := bind_ok_inv h
  have hy0f : y0.incarnation.recv = x.incarnation.recv ∧ (y0.incarnation.state = .Established ∨ y0.incarnation.state = .FinWait1 ∨ y0.incarnation.state = .FinWait2) := by
    split at hy0
    · obtain ⟨a, b, -⟩ := handle_ece_frame iR iM eR eM _ _ hy0
      exact ⟨a.trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy0]; exact f1
  refine ack_tail_go iR iM eR eM x sg p _ _ st x1 _ ?_ _ h
  intro y hy
  obtain ⟨a, b⟩ := una_step_frame iR iM eR eM y0 sg p _ _ (b4 && b5) false y hy
  exact ⟨a.trans hy0f.1, by rw [b]; exact hy0f.2⟩

private theorem arrive_ack_go_ack_storage (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    ackReceiveStorage true x1 = ackReceiveStorage true x := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with at h
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok] at h
  obtain ⟨lo, hlo, hlov⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  rw [hlo, bind_ok] at h
  have hin : x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ p.val ∧ p.val ≤ x.incarnation.send.max.val := by
    rw [hpv]
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, a2⟩ := hsr hs; exact ⟨by omega, a2⟩
    · exact hsy hs
  have hc2 : (decide (p < lo) || decide (p > x.incarnation.send.max)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨s, sr⟩, hssr, h⟩ := bind_ok_inv h
  have hsv : s = x.incarnation.state ∧ (x.incarnation.state = .SynReceived → sr = true) ∧
      (x.incarnation.state ≠ .SynReceived → sr = false) := by
    cases hx : x.incarnation.state <;> rw [hx] at hssr <;>
      refine ⟨(Prod.mk.inj (ok_inj hssr)).1.symm, fun e => ?_, fun e => ?_⟩ <;>
      first
      | exact (Prod.mk.inj (ok_inj hssr)).2.symm
      | cases e
      | exact absurd rfl e
  obtain ⟨rfl, hsrt, hsrf⟩ := hsv
  try simp only [uncurry_apply_pair] at h
  have hnreset : ¬ ((sr && decide (p ≤ x.incarnation.send.una)) = true) := by
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hs : x.incarnation.state = .SynReceived
    · obtain ⟨a1, -⟩ := hsr hs
      rw [← hpv] at a1
      have : x.incarnation.send.una.val < p.val := a1
      have : p.val ≤ x.incarnation.send.una.val := hc.2
      omega
    · rw [hsrf hs] at hc; exact Bool.false_ne_true hc.1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnreset)] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 : y1.incarnation.recv = x.incarnation.recv ∧
      (y1.incarnation.state = .Established ∨ y1.incarnation.state = .FinWait1 ∨ y1.incarnation.state = .FinWait2) := by
    split at hy1
    · obtain ⟨a, b, c⟩ := ack_of_syn_frame iR iM eR eM _ _ _ _ _ hy1
      refine ⟨a, ?_⟩
      by_cases hs : x.incarnation.state = .SynReceived
      · rcases b hs with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · rw [c hs]
        rcases hst with e | e | e | e
        · exact absurd e hs
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
    · rename_i hnot
      rw [← ok_inj hy1]
      refine ⟨rfl, ?_⟩
      rcases hst with e | e | e | e
      · exfalso
        apply hnot
        obtain ⟨a1, -⟩ := hsr e
        rw [← hpv] at a1
        have hlt : x.incarnation.send.una < p := a1
        simp only [hsrt e, Bool.true_or, Bool.true_and, decide_eq_true_eq]
        exact hlt
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
  have f1e : ackReceiveStorage true y1 = ackReceiveStorage true x := by
    split at hy1
    · exact ack_of_syn_ack_storage iR iM eR eM true _ _ _ _ _ hy1
    · rw [← ok_inj hy1]
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  obtain ⟨off, -, h⟩ := bind_ok_inv h
  obtain ⟨i1, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1, b2⟩, hb2, h⟩ := bind_ok_inv h
  have hs1b : s1 = y1.incarnation.state ∧ b2 = false := by
    rcases f1.2 with e | e | e <;> rw [e] at hb2 ⊢ <;>
      exact ⟨(Prod.mk.inj (ok_inj hb2)).1.symm, (Prod.mk.inj (ok_inj hb2)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hs1b
  have h0gt : ¬ (0#u8 > 0#u8) := by decide
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨s2, b3⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, decide_eq_false h0gt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨e0, b4⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨y0, hy0, h⟩ := bind_ok_inv h
  have hy0f : y0.incarnation.recv = x.incarnation.recv ∧ (y0.incarnation.state = .Established ∨ y0.incarnation.state = .FinWait1 ∨ y0.incarnation.state = .FinWait2) := by
    split at hy0
    · obtain ⟨a, b, -⟩ := handle_ece_frame iR iM eR eM _ _ hy0
      exact ⟨a.trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy0]; exact f1
  have hy0e : ackReceiveStorage true y0 = ackReceiveStorage true x := by
    split at hy0
    · exact (handle_ece_ack_storage iR iM eR eM true _ _ hy0).trans f1e
    · rw [← ok_inj hy0]; exact f1e
  refine ack_tail_ack_storage iR iM eR eM true x sg p _ _ st x1 _ ?_ _ h
  intro y hy
  obtain ⟨-, b⟩ := una_step_frame iR iM eR eM y0 sg p _ _ (b4 && b5) false y hy
  exact ⟨(una_step_ack_storage iR iM eR eM true y0 sg p _ _ (b4 && b5) false y hy
    (fun h => Bool.noConfusion h)).trans hy0e, by rw [b]; exact hy0f.2⟩

theorem arrive_ack_go (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    st = .Go ∧ x1.incarnation.recv = x.incarnation.recv ∧
      (x1.incarnation.state = .Established ∨ x1.incarnation.state = .FinWait1 ∨ x1.incarnation.state = .FinWait2) ∧
      x1.recv_buffer = x.recv_buffer ∧ x1.early = x.early := by
  obtain ⟨go, recv, state⟩ := arrive_ack_go_receive iR iM eR eM x sg st x1 hU2 hst hsr hsy h
  have stores := arrive_ack_go_ack_storage iR iM eR eM x sg st x1 hU2 hst hsr hsy h
  have buffers := (Prod.mk.inj stores).2
  exact ⟨go, recv, state, (Prod.mk.inj buffers).1, (Prod.mk.inj (Prod.mk.inj buffers).2).1⟩

theorem arrive_ack_go_ef (x : conn.Conn B E) (sg : arrive.Seg) (st : arrive.Step) (x1 : conn.Conn B E)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hst : x.incarnation.state = .SynReceived ∨ x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨
      x.incarnation.state = .FinWait2)
    (hsr : x.incarnation.state = .SynReceived → x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hsy : x.incarnation.state ≠ .SynReceived →
      x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (h : arrive.Conn.arrive_ack iR iM eR eM x sg = ok (st, x1)) :
    x1.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin :=
  (Prod.mk.inj (arrive_ack_go_ack_storage iR iM eR eM x sg st x1 hU2 hst hsr hsy h)).1

end ackcheck

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The text of a segment at or before RCV.NXT, with octets past it: as
many as the window, the buffer's room and a FIN kept ahead of RCV.NXT allow
are taken (`takenCount`), RCV.NXT moves on by them and over the early text
they reach, and by one more when it then ends at the kept FIN inside the
window, which is taken (RFC 9293 section 3.10.7.4, SHLD-31); the text was
all taken exactly when as many were taken as were offered. -/
theorem take_text_inorder (x d : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (position : U64) (whole : Bool)
    (hpos : position.val ≤ x.incarnation.recv.next.val)
    (hsk : x.incarnation.recv.next.val - position.val < sg.text.val) (htext : sg.text.val < 65536)
    (h : arrive.Conn.take_text iR iM eR eM x sg bytes position = ok (whole, d)) :
    ∃ st, iR.as_ref x.recv_buffer.storage = ok st ∧
      ∀ y : U64, y.val = x.incarnation.recv.next.val + takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) →
      let finHere := (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
        takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val) ∧
        y.val < x.incarnation.recv.edge.val
      ∃ en : U64, (x.early.len = 0#usize ∨ finHere → en = y) ∧
        (x.early.len ≠ 0#usize → ¬ finHere →
          ∃ r, assemble.Runs.reached eR eM x.early y = ok (en, r)) ∧
        d.incarnation.recv.next.val = max en.val y.val +
          (if (x.early.len ≠ 0#usize ∧ ¬ finHere ∧
              en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val) ∧ x.incarnation.recv.fin = false
            then 1 else 0) ∧
        (¬ (x.early.len ≠ 0#usize ∧ ¬ finHere ∧
            en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val) →
          d.incarnation.recv.fin = x.incarnation.recv.fin ∧ d.incarnation.state = x.incarnation.state) ∧
        ((x.early.len ≠ 0#usize ∧ ¬ finHere ∧
            en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val) → d.incarnation.recv.fin = true) ∧
        d.incarnation.recv.edge = x.incarnation.recv.edge ∧ (x.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived) ∧
        whole = decide (takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val)) := by
  unfold arrive.Conn.take_text at h
  have hp : ¬ position > x.incarnation.recv.next := by scalar_tac
  simp only [hp, ↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨-, hiv⟩ := sub_ok _ _ _ hi
  obtain ⟨skip, hskip, h⟩ := bind_ok_inv h
  have hskv : skip.val = x.incarnation.recv.next.val - position.val := by
    rw [← ok_inj hskip, cast_u64_usize _ (by omega), hiv]
  have hs2 : ¬ skip ≥ sg.text := by scalar_tac
  simp only [hs2, ↓reduceIte] at h
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  obtain ⟨w', hw', hwv⟩ := receive_window_eq iR iM eR eM x
  rw [hw] at hw'
  have e1 := ok_inj hw'
  subst e1
  obtain ⟨off, hoff, h⟩ := bind_ok_inv h
  obtain ⟨-, hoffv⟩ := sub_ok _ _ _ hoff
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v : i1.val = off.val := by rw [← ok_inj hi1, cast_usize_u64]
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2v := TcpEffect.min64_val hi2
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, hi3v, hlen⟩ := room_val iR iM eR eM _ _ hi3
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  have hi4v := TcpEffect.min64_val hi4
  obtain ⟨count, hcount, h⟩ := bind_ok_inv h
  have hcv : count.val = i4.val := by
    rw [← ok_inj hcount, cast_u64_usize _ (by omega)]
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  obtain ⟨self1, taken, hbr, h⟩ := bind_ok_inv_pair h
  obtain ⟨y2, hy2, h_end⟩ := bind_ok_inv h
  obtain ⟨t1, t2, t3, t4⟩ := text_taken_frame iR iM eR eM _ _ hy2
  have hW : count.val = min (min (sg.text.val - (x.incarnation.recv.next.val - position.val))
      (x.incarnation.recv.edge.val - x.incarnation.recv.next.val)) (st.length - x.recv_buffer.len.val) := by
    rw [hcv, hi4v, hi2v, hi1v, hoffv, hskv, hwv, hi3v]
  split at hbr
  · rename_i he0
    have hn : count.val = takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) := by
      rw [hW]; unfold takenCount
      rw [ite_eq_right (fun hc => hc.1 he0)]
      omega
    obtain ⟨i5, hi5, hbr⟩ := bind_ok_inv hbr
    obtain ⟨sl, hsl, hbr⟩ := bind_ok_inv hbr
    obtain ⟨hsll, -, -⟩ := index_range_len _ _ _ _ hsl
    rw [add_ok _ _ _ hi5] at hsll
    obtain ⟨⟨n, r⟩, hwr, hbr⟩ := bind_ok_inv hbr
    obtain ⟨st', hst', htk⟩ := ring_write_count iR iM _ _ _ _ hwr
    rw [hst] at hst'
    have e2 := ok_inj hst'
    subst e2
    have htkv : n.val = count.val := by
      rw [htk]
      split
      · rename_i h0; rw [hcv, hi4v, hi3v, h0]; simp
      · rw [hsll]; omega
    obtain ⟨i6, hi6, hbr⟩ := bind_ok_inv hbr
    obtain ⟨i7, hi7, hbr⟩ := bind_ok_inv hbr
    have hi7v : i7.val = x.incarnation.recv.next.val + count.val := by
      rw [add_ok _ _ _ hi7, ← ok_inj hi6, cast_usize_u64, htkv]
    obtain ⟨hs1, htk_eq⟩ := Prod.mk.inj (ok_inj hbr)
    subst hs1; subst htk_eq
    refine ⟨st, hst, fun y hy => ⟨y, fun _ => rfl, fun hne _ => absurd he0 hne, ?_, fun _ => ⟨?_, ?_⟩,
      fun hj => absurd he0 hj.1, ?_, fun hs => ?_, ?_⟩⟩
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t1]
      simp only [he0, ne_eq, eq_self_iff_true, not_true_eq_false, false_and,
        ↓reduceIte, Nat.add_zero, max_self]
      rw [hi7v, hn, ← hy]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t2]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t3]
    · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4]; exact hs
    · rw [← (Prod.mk.inj (ok_inj h_end)).1, ← hn]
      simp only [decide_eq_decide]
      constructor
      · intro he; have := congrArg (fun z : Usize => z.val) he; omega
      · intro he; apply UScalar.eq_of_val_eq; omega
  · rename_i hne0
    obtain ⟨c64, hc64, hbr⟩ := bind_ok_inv hbr
    have hc64v : c64.val = count.val := by rw [← ok_inj hc64, cast_usize_u64]
    obtain ⟨frm, hfrm, hbr⟩ := bind_ok_inv hbr
    have hfrmv := fin_room_val iR iM eR eM x frm hfrm
    obtain ⟨cm, hcm, hbr⟩ := bind_ok_inv hbr
    have hcmv := TcpEffect.min64_val hcm
    obtain ⟨count1, hcount1, hbr⟩ := bind_ok_inv hbr
    have hc1v : count1.val = cm.val := by
      rw [← ok_inj hcount1, cast_u64_usize _ (by omega)]
    have hn : count1.val = takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) := by
      rw [hc1v, hcmv, hc64v, hW]
      unfold takenCount
      by_cases hle : x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
      · rw [hfrmv, ite_eq_left hle, ite_eq_left ⟨hne0, hle⟩]
      · rw [hfrmv, ite_eq_right hle, ite_eq_right (fun hc => hle hc.2)]
        omega
    obtain ⟨i5, hi5, hbr⟩ := bind_ok_inv hbr
    obtain ⟨sl, hsl, hbr⟩ := bind_ok_inv hbr
    obtain ⟨s2, hs2w, hbr⟩ := bind_ok_inv hbr
    obtain ⟨w1, w2, w3, w4, w5⟩ := write_uncovered_frame iR iM eR eM _ _ _ _ hs2w
    obtain ⟨r, hr, hbr⟩ := bind_ok_inv hbr
    obtain ⟨i6, hi6, hbr⟩ := bind_ok_inv hbr
    obtain ⟨i7, hi7, hbr⟩ := bind_ok_inv hbr
    have hi7v : i7.val = x.incarnation.recv.next.val + count1.val := by
      rw [add_ok _ _ _ hi7, w1, ← ok_inj hi6, cast_usize_u64]
    obtain ⟨bf, hbf, hbr⟩ := bind_ok_inv hbr
    have hbf_eq : bf = (TcpProtoSpec.Flags.ofNat sg.flags.val).fin := by
      rw [has_fin] at hbf; exact (ok_inj hbf).symm
    obtain ⟨s3, hs3, hbr⟩ := bind_ok_inv hbr
    obtain ⟨hs1, htk_eq⟩ := Prod.mk.inj (ok_inj hbr)
    subst hs1; subst htk_eq
    have hwhole_eq : decide (count1 = off) =
        decide (takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val)) := by
      rw [← hn]
      simp only [decide_eq_decide]
      constructor
      · intro he; have := congrArg (fun z : Usize => z.val) he; omega
      · intro he; apply UScalar.eq_of_val_eq; omega
    split at hs3
    · rename_i hfh_b
      have hs3_eq := ok_inj hs3
      subst hs3_eq
      have hhere : ∀ y : U64, y.val = x.incarnation.recv.next.val + takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) →
          (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val) ∧
          y.val < x.incarnation.recv.edge.val := by
        intro y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq, hbf_eq] at hfh_b
        have hce : count1.val = sg.text.val - (x.incarnation.recv.next.val - position.val) := by
          have := congrArg (fun z : Usize => z.val) hfh_b.1.2
          omega
        have hlt : y.val < x.incarnation.recv.edge.val := by
          have h1 : i7.val < s2.recv.edge.val := hfh_b.2
          rw [w4, hi7v, hn] at h1
          omega
        exact ⟨hfh_b.1.1, by rw [← hn]; exact hce, hlt⟩
      refine ⟨st, hst, fun y hy => ⟨y, fun _ => rfl, fun _ hnf => absurd (hhere y hy) hnf, ?_,
        fun _ => ⟨?_, ?_⟩, fun hj => absurd (hhere y hy) hj.2.1, ?_, fun hs => ?_, ?_⟩⟩
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t1]
        obtain ⟨hh1, hh2, hh3⟩ := hhere y hy
        simp only [hh1, hh2, hh3, and_self, not_true_eq_false, false_and, and_false,
          ↓reduceIte, Nat.add_zero, max_self]
        rw [hi7v, hn, ← hy]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t2, w3]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4, w5]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t3, w4]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4, w5]; exact hs
      · rw [← (Prod.mk.inj (ok_inj h_end)).1]; exact hwhole_eq
    · rename_i hfh_b
      obtain ⟨en, hre, j3, jsr, jno, jyes⟩ := join_early_held_val iR iM eR eM _ _ hs3
      have wrc := write_uncovered_recv_cold iR iM eR eM _ _ _ _ hs2w
      simp only at hre j3 jsr jno jyes
      rw [w2] at hre; rw [w4] at j3 jno jyes; rw [w5] at jsr jno; rw [w3] at jno jyes
      rw [wrc] at jno jyes
      have hnot : ∀ y : U64, y.val = x.incarnation.recv.next.val + takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) →
          ¬ ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - position.val)) (st.length - x.recv_buffer.len.val) = sg.text.val - (x.incarnation.recv.next.val - position.val) ∧
          y.val < x.incarnation.recv.edge.val) := by
        rintro y hy ⟨hf1, hf2, hf3⟩
        apply hfh_b
        simp only [Bool.and_eq_true, decide_eq_true_eq, hbf_eq]
        refine ⟨⟨hf1, UScalar.eq_of_val_eq (by omega)⟩, ?_⟩
        show i7.val < s2.recv.edge.val
        rw [w4, hi7v, hn]; omega
      refine ⟨st, hst, fun y hy => ?_⟩
      have hy7 : i7.val = y.val := by rw [hy, hi7v, hn]
      refine ⟨en, fun hor => ?_, fun _ _ => ?_, ?_, fun hj => ⟨?_, ?_⟩, fun hj => ?_, ?_, fun hs => ?_, ?_⟩
      · exfalso
        rcases hor with h0 | hf
        · exact hne0 h0
        · exact hnot y hy hf
      · have : y = i7 := UScalar.eq_of_val_eq (by rw [hy7])
        subst this
        exact hre
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t1]
        have hnh := hnot y hy
        by_cases hk : en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val
        · obtain ⟨n1, -⟩ := jyes hk
          rw [n1, hy7]
          split_ifs with h1 h2 h2
          all_goals first
            | rfl
            | exact absurd (h1.symm.trans h2.2) (by decide)
            | exact absurd ⟨⟨hne0, hnh, hk⟩, by simpa using h1⟩ h2
        · obtain ⟨n1, -, -⟩ := jno hk
          rw [n1]
          simp [hk, hy7]
      · obtain ⟨-, n2, n3⟩ := jno (fun hk' => hj ⟨hne0, hnot y hy, hk'⟩)
        rw [← (Prod.mk.inj (ok_inj h_end)).2, t2, n2]
      · obtain ⟨-, n2, n3⟩ := jno (fun hk' => hj ⟨hne0, hnot y hy, hk'⟩)
        rw [← (Prod.mk.inj (ok_inj h_end)).2, t4, n3]
      · obtain ⟨-, f1⟩ := jyes hj.2.2
        rw [← (Prod.mk.inj (ok_inj h_end)).2, t2, f1]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t3, j3]
      · rw [← (Prod.mk.inj (ok_inj h_end)).2, t4]; exact jsr hs
      · rw [← (Prod.mk.inj (ok_inj h_end)).1]; exact hwhole_eq

/-- The seventh and eighth checks for a segment whose text reaches past
RCV.NXT, in a state that takes text. RCV.NXT moves by the octets taken
(`takenCount`), over the early text they reach, and by one for a FIN when
the whole text was taken, or when it then ends at a FIN kept ahead of
RCV.NXT (RFC 9293 section 3.10.7.4, SHLD-31). -/
theorem arrive_text_inorder (x d : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (hst : x.incarnation.state = .Established ∨ x.incarnation.state = .FinWait1 ∨ x.incarnation.state = .FinWait2)
    (hsyn0 : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hB2 : x.incarnation.recv.next.val < 2 ^ 62)
    (hpos : lifted x.incarnation.recv.next.val sg.seq.val ≤ x.incarnation.recv.next.val)
    (hsk : x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val < sg.text.val)
    (htext : sg.text.val < 65536)
    (hWndPos : 0 < x.incarnation.recv.edge.val - x.incarnation.recv.next.val)
    (h : arrive.Conn.arrive_text iR iM eR eM x sg bytes = ok d) :
    ∃ st, iR.as_ref x.recv_buffer.storage = ok st ∧
      ∀ y : U64, y.val = x.incarnation.recv.next.val +
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) →
      let finHere := (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
        takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
          sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
        y.val < x.incarnation.recv.edge.val
      ∃ en : U64, (x.early.len = 0#usize ∨ finHere → en = y) ∧
        (x.early.len ≠ 0#usize → ¬ finHere →
          ∃ r, assemble.Runs.reached eR eM x.early y = ok (en, r)) ∧
        d.incarnation.recv.next.val = max en.val y.val +
          (if (finHere ∨ (x.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val)) ∧ x.incarnation.recv.fin = false
            then 1 else 0) := by
  have hstate := hst
  have takes : TcpEffect.takesText x.incarnation.state = true := by
    rcases hst with hs | hs | hs <;> rw [hs] <;> rfl
  cases (TcpEffect.arrive_text_effect iR iM eR eM x sg bytes d).mp h with
  | @run p0 tp _ wh' u1 y1' y2 _ liftSeq readSyn textAt urgent text finStep limit =>
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.recv.next sg.seq hB2)
  obtain rfl := ok_inj (hp.symm.trans liftSeq)
  have hfin : arrive.has sg.flags arrive.FIN = ok (TcpProtoSpec.Flags.ofNat sg.flags.val).fin :=
    has_fin sg.flags
  have hsyn : arrive.has sg.flags arrive.SYN = ok false := by rw [has_syn, hsyn0]
  obtain rfl := ok_inj (hsyn.symm.trans readSyn)
  have hfb : core.convert.num.FromU64Bool.from false = 0#u64 := rfl
  have hp0 : p + 0#u64 = ok p := by
    have ⟨r, hr, hrv⟩ := ok_of_spec (UScalar.add_spec (x := p) (y := 0#u64) (by scalar_tac))
    rw [hr]; congr 1
    have h0 : (0#u64).val = 0 := rfl
    exact UScalar.eq_of_val_eq (by omega)
  rw [hfb] at textAt
  obtain rfl := ok_inj (hp0.symm.trans textAt)
  have hu1f : u1.incarnation.recv.next = x.incarnation.recv.next ∧ u1.incarnation.recv.edge = x.incarnation.recv.edge ∧
      u1.recv_buffer = x.recv_buffer ∧ u1.early = x.early ∧
      u1.incarnation.recv.fin = x.incarnation.recv.fin ∧ u1.incarnation.state = x.incarnation.state := by
    cases urgent with
    | noted _ _ _ note => exact note_urgent_frame iR iM eR eM _ _ _ _ note
    | kept => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1ef : u1.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
    cases urgent with
    | noted _ _ _ note => exact note_urgent_early_fin iR iM eR eM _ _ _ _ note
    | kept => rfl
  obtain ⟨W, hW, hWv⟩ := receive_window_eq iR iM eR eM u1
  have hWpos : W > 0#u64 := by
    show 0 < W.val; rw [hWv, hu1f.1, hu1f.2.1]; exact hWndPos
  have ht : arrive.Conn.take_text iR iM eR eM u1 sg bytes p = ok (wh', y1') := by
    cases text with
    | taken _ _ _ _ take => exact take
    | shut _ _ readWindow shut =>
      obtain rfl := ok_inj (hW.symm.trans readWindow)
      rw [shut] at hWpos
      exact absurd hWpos (by decide)
    | atNext _ empty | away _ empty => simp [empty] at hsk
    | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
  obtain ⟨st, hst, hk⟩ := take_text_inorder iR iM eR eM _ _ sg bytes p wh'
    (by rw [hu1f.1, hpv]; exact hpos) (by rw [hu1f.1, hpv]; exact hsk) htext ht
  rw [hu1f.2.2.1] at hst
  refine ⟨st, hst, fun y hy => ?_⟩
  have hTC : ∀ a b, takenCount u1 a b = takenCount x a b := fun a b =>
    takenCount_congr u1 x a b hu1f.2.1 hu1f.1 (by rw [hu1f.2.2.2.1]) hu1ef
  simp only [hTC] at hk
  obtain ⟨en, he0, he, k1, k2, k2f, k2e, k3, k4⟩ :=
    hk y (by rw [hu1f.1, hu1f.2.2.1, hpv]; exact hy)
  simp only [hu1f.1, hu1f.2.1, hu1f.2.2.1, hu1f.2.2.2.1, hpv, hu1ef, hu1f.2.2.2.2.1,
    hu1f.2.2.2.2.2] at he0 he k1 k2 k2f k2e k4
  refine ⟨en, he0, he, ?_⟩
  have hy1ns : y1'.incarnation.state ≠ .SynReceived := k3 (by rw [hu1f.2.2.2.2.2]; rcases hstate with hs | hs | hs <;> rw [hs] <;> simp)
  have hy2f : ((((TcpProtoSpec.Flags.ofNat sg.flags.val).fin && wh') = false) ∧
        (y2 = y1' ∨ ∃ mask rc tbl len, y2 = { y1' with incarnation.cold_mask := mask, incarnation.recv_cold := rc, early.rows := tbl, early.len := len })) ∨
      (((TcpProtoSpec.Flags.ofNat sg.flags.val).fin && wh') = true ∧
        ((arrive.Conn.arrive_fin iR iM eR eM y1' = ok y2 ∧
          (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = true) ∨
         (y2 = { y1' with incarnation.ack_owed := true } ∧
          (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = false))) := by
    cases finStep with
    | arrived readFin whole_ pending arrive =>
      have hf := ok_inj (hfin.symm.trans readFin)
      refine Or.inr ⟨by rw [hf, whole_]; rfl, Or.inl ⟨arrive, ?_⟩⟩
      rcases pending with e | e <;> simp [e]
    | acked readFin whole_ noFin atEdge =>
      have hf := ok_inj (hfin.symm.trans readFin)
      refine Or.inr ⟨by rw [hf, whole_]; rfl, Or.inr ⟨rfl, ?_⟩⟩
      simp only [noFin, Bool.false_or, decide_eq_false_iff_not]
      exact fun below => absurd atEdge (Nat.not_le_of_gt below)
    | held _ part _ _ hold =>
      obtain ⟨mask, rc, tbl, len, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hold
      exact Or.inl ⟨by rw [part]; simp, Or.inr ⟨mask, rc, tbl, len, rfl⟩⟩
    | @kept flag readFin skip =>
      have hf := ok_inj (hfin.symm.trans readFin)
      refine Or.inl ⟨?_, Or.inl rfl⟩
      rw [hf]
      rcases skip with e | ⟨e, _⟩ <;> rw [e] <;> simp
  have hy2ns : y2.incarnation.state ≠ .SynReceived := by
    rcases hy2f with ⟨-, rfl | ⟨_, _, _, _, rfl⟩⟩ | ⟨-, ⟨hf2, -⟩ | ⟨rfl, -⟩⟩
    · exact hy1ns
    · exact hy1ns
    · exact (arrive_fin_next iR iM eR eM _ _ hf2).2 hy1ns
    · exact hy1ns
  have hFH : ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
            sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
          y.val < x.incarnation.recv.edge.val) ↔ ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin && wh') = true ∧
      y.val < x.incarnation.recv.edge.val := by
    rw [k4]; simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hy2v := inorder_next_after_take iR iM eR eM x y1' y2 _ wh' en y ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
            sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
          y.val < x.incarnation.recv.edge.val)
    (x.early.len ≠ 0#usize ∧ ¬ ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
          takenCount x (sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val)) (st.length - x.recv_buffer.len.val) =
            sg.text.val - (x.incarnation.recv.next.val - lifted x.incarnation.recv.next.val sg.seq.val) ∧
          y.val < x.incarnation.recv.edge.val) ∧
      en = x.incarnation.recv_cold.early_fin ∧ en.val < x.incarnation.recv.edge.val)
    hFH (fun hf => he0 (Or.inr hf)) k1 (fun hj => (k2 hj).1) k2f k2e hy2f
  cases limit with
  | reset _ reset => rw [reset_next iR iM eR eM _ _ hy2ns reset]; exact hy2v
  | below => exact hy2v

end text
end TcpLayerArrive
