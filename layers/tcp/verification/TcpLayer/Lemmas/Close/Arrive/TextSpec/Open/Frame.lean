import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.FinMask
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Take.Open
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveText

/-! # TcpLayerTopCloseArriveTextSpec: arrive_text in an open frame and the ESTABLISHED timer mask -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
export TcpLayerTier1 (hold_fin_cases)

/-- **The text stage of an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row is one
`OpenTextStep`** (RFC 9293 section 3.10.7.4, seventh and eighth checks;
`arrive_text`), with or without a FIN held beyond RCV.NXT: the URG step keeps
the state (`note_urgent_total_spec`); the text is held, taken, or owes an ACK
(`take_text_open_frame`); a FIN in order is taken by `arrive_fin` (first:
`arrive_fin_open_step`; after held text reached a kept FIN:
`OpenTextStep.repeat_fin`), at the edge owes an ACK, out of order is offered
to `hold_fin`; RCV.NXT stays at most the receive edge, so the closing `reset`
does not run. -/
theorem arrive_text_open_frame
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final) :
    OpenTextStep c final := by
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have bounded := Nat.lt_of_le_of_lt window edge
  have bufferBound : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have used := ring.2.1
    have storage := ring.1
    have usizeBound : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.numBits, bits]
    omega
  have notTw : c.state ≠ .TimeWait := by
    rcases state with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  cases (TcpEffect.arrive_text_effect iR iM eR eM c seg bytes final).mp run with
  | @run position textPos _ _ input body next _ liftRun _ posRun urgent text finStep limitStep =>
  have takes : TcpEffect.takesText c.incarnation.state = true := by
    rcases state with h | h | h <;> (change c.incarnation.state = _ at h; rw [h]; rfl)
  have inputFrame : KeepTextStep c input ∧ input.recv.next = c.recv.next ∧
      input.recv_buffer = c.recv_buffer ∧ input.early = c.early := by
    cases urgent with
    | noted _ _ _ urgentRun =>
      obtain ⟨_, _, _, _, actual, _, sound, _⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next bounded bufferBound mask
      rw [urgentRun] at actual
      obtain rfl := TcpLayerArrive.ok_inj actual
      exact ⟨⟨rfl, rfl, rfl, rfl, fun h => h, sound, window, Or.inl state, fun _ => ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩
    | kept => exact ⟨⟨rfl, rfl, rfl, rfl, fun h => h, mask, window, Or.inl state, fun _ => ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩
  obtain ⟨inputKeep, inputNext, inputRing, inputEarly⟩ := inputFrame
  have inputEdge : input.recv.edge = c.recv.edge := (tailFrame_facts inputKeep.frame).1
  have inputState : input.state = .Established ∨ input.state = .FinWait1 ∨
      input.state = .FinWait2 := by rw [inputKeep.state]; exact state
  have localSkip : input.recv.next.val - textPos.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [inputNext]
    obtain ⟨actual, lifted, value⟩ := ok_of_spec
      (lift_seq_spec c.recv.next seg.seq (by rwa [← limit]))
    rw [liftRun] at lifted
    obtain rfl := TcpLayerArrive.ok_inj lifted
    have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
    have offset := TcpLayerArrive.add_ok position _ textPos posRun
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
    split at value <;> omega
  have bodyStep : OpenTextStep c body := by
    cases text with
    | taken _ _ _ _ takeRun =>
      obtain ⟨_, result, resultRun, resultStep, _⟩ := take_text_open_frame iR iM eR eM lwB lwE
        input seg bytes textPos inputState inputKeep.sound
        (by rw [inputRing]; exact ring)
        (by rw [inputEarly, inputRing, inputNext, inputEdge]; exact runs)
        (by rw [inputNext, inputEdge]; exact window)
        (by rw [inputEdge]; exact edge.le) fits localSkip
      rw [takeRun] at resultRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj resultRun)
      exact inputKeep.then_open resultStep
    | shut | atNext => exact openTextStep_of_keep inputKeep
    | @away fin _ _ _ _ =>
      have owedMono : input.ack_owed = true →
          (if fin && decide (textPos > input.incarnation.recv.next) then true
            else input.incarnation.ack_owed) = true := by
        intro h
        split
        · rfl
        · exact h
      exact openTextStep_of_keep (inputKeep.trans
        ⟨rfl, rfl, rfl, rfl, owedMono, inputKeep.sound, by rw [inputEdge]; exact inputKeep.next,
          Or.inl inputState, fun _ => ⟨rfl, rfl⟩⟩)
    | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
  have bodyEdge : body.recv.edge = c.recv.edge := (tailFrame_facts bodyStep.frame).1
  have bodyNext : body.recv.next.val ≤ body.recv.edge.val := by rw [bodyEdge]; exact bodyStep.next
  have bodyLim : body.recv.next.val < seq.LIMIT.val := Nat.lt_of_le_of_lt bodyStep.next edge
  have nextStep : OpenTextStep c next := by
    cases finStep with
    | arrived _ _ pending finRun =>
      rcases bodyStep.fin with ⟨bs, bf⟩ | ⟨bf, -, -⟩
      · have bodyKeep := bodyStep.toKeep bs bf notTw
        refine bodyKeep.then_open (arrive_fin_open_step iR iM eR eM (by rw [bs]; exact state)
          bodyNext ?_ bodyLim bodyStep.sound finRun)
        intro fresh
        have fresh' : body.incarnation.recv.fin = false := fresh
        rcases pending with p | p
        · exact absurd (fresh'.symm.trans p) (by decide)
        · exact p
      · exact bodyStep.repeat_fin iR iM eR eM bf bodyLim finRun
    | acked =>
      exact bodyStep.keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, bodyStep.sound, bodyNext,
        Or.inr (Nat.le_refl _), fun _ => ⟨rfl, rfl⟩⟩
    | @held positionFin _ _ _ _ _ finRun =>
      obtain ⟨heldMask, -⟩ := hold_fin_mask iR iM eR eM body next positionFin finRun
      obtain ⟨_, _, _, _, held⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM body next positionFin finRun
      exact bodyStep.keep ⟨by rw [held]; rfl, by rw [held], by rw [held], by rw [held],
        fun h => by rw [held]; exact h, heldMask bodyStep.sound, by rw [held]; exact bodyNext,
        Or.inr (hold_fin_early_le iR iM eR eM finRun), fun _ => by rw [held]; exact ⟨rfl, rfl⟩⟩
    | kept => exact bodyStep
  have nextBound : next.recv.next.val < seq.LIMIT.val := Nat.lt_of_le_of_lt nextStep.next edge
  cases limitStep with
  | reset over _ => exact absurd over (Nat.not_le_of_gt nextBound)
  | below => exact nextStep

/-- The actual text result of an open synchronized row retains its flight bounds. -/
theorem arrive_text_open_preserves_planning_flight
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (flight : PlanningFlightWf lwE c)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final) :
    PlanningFlightWf lwE final :=
  (arrive_text_open_frame iR iM eR eM lwB lwE state mask ring runs window edge fits run).frame.planning_flight flight

#print axioms arrive_text_open_frame

/-- A successful receive on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row
preserves the cold mask and its RTO, except where a FIN-WAIT row enters
TIME-WAIT (`arrive_text_open_frame`; from ESTABLISHED the text stage leaves
ESTABLISHED or CLOSE-WAIT, never TIME-WAIT). -/
theorem arrive_text_established_timer_mask_frame
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) (mask : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final) :
    final.now = c.now ∧ final.rtt = c.rtt ∧ ColdMaskSound final ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        c.state ≠ .Established ∧ final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  have step := arrive_text_open_frame iR iM eR eM lwB lwE state mask ring runs window
    edge fits run
  have facts := tailFrame_facts step.frame
  refine ⟨facts.2.2.1, facts.2.2.2, step.sound, ?_⟩
  rcases step.timer with t | ⟨tw, far⟩
  · exact Or.inl t
  · refine Or.inr ⟨?_, tw, far⟩
    intro est
    rcases step.state with e | ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [tw, est] at e
      cases e
    · rw [tw] at e
      cases e
    all_goals (rw [est] at h; cases h)

#print axioms arrive_text_established_timer_mask_frame

end ConnText

end TcpLayerTopCloseArriveTextSpec
