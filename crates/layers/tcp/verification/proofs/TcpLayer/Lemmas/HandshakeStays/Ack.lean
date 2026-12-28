import RfcFormTcp.Theorems
import RfcFormTcpHeldListen
import TcpLayer.Lemmas.Arrive.AckCheckUna
import TcpLayer.Lemmas.Close.FinNeedsClose
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.HandshakeStays.Checked

/-! # A handshake is done where the connection processed an ACK

RFC 9293 3.10.7.3 and 3.10.7.4: a connection processes a segment with ACK only when it acknowledges the SYN, in
SYN-SENT and SYN-RECEIVED, or after the handshake.

* `ack_of_established`: a log that is ESTABLISHED processed one.
* `synchronized_of_ack`: a log that processed one is synchronized.
* `established_or_closeCall`: a synchronized log is ESTABLISHED, or its user called CLOSE in SYN-RECEIVED (3.10.4). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerHandshakeStays

/-- The connection processed the segment, and it has an ACK. -/
def TakesAck (x : Rx) : Prop := x.d.action = .process ∧ x.seg.header.flags.ack = true

theorem ack_of_established {a : Agreed} {p : List Event} (done : established a p = true) :
    ∃ x, .received x ∈ p ∧ TakesAck x := by
  have acked := (Bool.and_eq_true_iff.mp done).2
  clear done
  induction p using List.reverseRecOn with
  | nil => cases acked
  | append_singleton q e ih =>
    by_cases before : (sndState a q).synAcked = true
    · obtain ⟨x, member, takes⟩ := ih before
      exact ⟨x, List.mem_append_left _ member, takes⟩
    · rw [ZeroWindow.sndState_append] at acked
      unfold sndStep at acked
      cases e with
      | received x =>
        refine ⟨x, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        unfold TakesAck
        grind
      | _ => grind

/-- An ACK in the flight of the SYN goes past the sequence number of the SYN. -/
private theorem past_syn {iss next ack : UInt32} (some_ : 0 < (next - iss).toNat) (half : (next - iss).toNat < 2 ^ 31)
    (low : le32 ack iss = false) (high : lt32 next ack = false) : lt32 iss ack = true ∧ le32 ack next = true := by
  have := iss.toNat_lt
  have := next.toNat_lt
  have := ack.toNat_lt
  have differ : ack.toNat ≠ iss.toNat := fun same => by simp [le32, UInt32.toNat_inj.mp same] at low
  simp only [le32, SendStream.lt32_toNat, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq, UInt32.toNat_sub, ← UInt32.toNat_inj] at *
  omega

/-- A synchronized connection stays so. -/
theorem synchronized_append {a : Agreed} {p : List Event} (synced : phase a p = .synchronized) (q : List Event) :
    phase a (p ++ q) = .synchronized := by
  by_cases done : established a p = true
  · exact phase_synchronized_of_established (SendStream.established_append a p q done)
  · refine phase_synchronized_append a (peerSyn_of_phase (.inr synced)) ?_ q
    unfold phase at synced
    grind

/-- What SYN-RECEIVED processes acknowledges the SYN. -/
private theorem acks_syn {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (action : ActionOk net cfg a p x) (process : x.d.action = .process) (now : phase a p = .synReceived) :
    lt32 (sndState a p).una x.seg.header.ack = true ∧ le32 x.seg.header.ack (sndState a p).nxt = true := by
  have synced := synced_of_actionOk action (.inl now) (.inl process)
  unfold SyncedActionOk ChallengeOk ackAction at synced
  simp only [ackCheckUna_of_synReceived cfg a p now, now, process] at synced
  grind

theorem synchronized_of_ack {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) {x : Rx} (member : .received x ∈ p) (takes : TakesAck x) :
    phase a p = .synchronized := by
  obtain ⟨q, rest, rfl⟩ := List.append_of_mem member
  have before : ∀ pe ∈ withPrefix q, EventOk net cfg a pe := fun pe inside =>
    events pe (SendStream.withPrefix_append_mem inside)
  have action := (events _ (mem_withPrefix_split q _ rest)).recv_ok.action
  obtain ⟨process, ack⟩ := takes
  have done (acked : (sndState a (q ++ [.received x])).synAcked = true) :
      phase a (q ++ .received x :: rest) = .synchronized := by
    have acked := SendStream.sndState_synAcked_append a _ rest acked
    rw [List.append_assoc, List.singleton_append] at acked
    exact phase_synchronized_of_established
      (Bool.and_eq_true_iff.mpr ⟨SendStream.synAcked_peerSyn _ events acked, acked⟩)
  split at action
  · rw [process] at action; cases action
  cases now : phase a q with
  | start => simp [ActionOk, now, ack, process] at action; grind
  | synSent =>
    obtain ⟨iss, selected, una, some_, half⟩ := SendStream.synSentFlight_of_eventOk before now
    have past := past_syn some_ half (ack := x.seg.header.ack)
      (by simp [ActionOk, now, ack, process, selected] at action; grind)
      (by simp [ActionOk, now, ack, process, selected] at action; grind)
    refine done ?_
    rw [ZeroWindow.sndState_append]
    simp [sndStep, process, ack, selected, una, past]
  | synReceived =>
    have past := acks_syn action process now
    cases selected : (sndState a q).iss with
    | none =>
      -- Before our SYN no number is acknowledged.
      have unsent := ((SendStream.PrivateHelpers.sndOctetsInv_of_eventOk before).1 selected).2.2.2.2.1
      rw [TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil a q unsent] at past
      simp only [SndState.init, le32, SendStream.lt32_toNat, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq, UInt32.toNat_sub, ← UInt32.toNat_inj] at past
      have := x.seg.header.ack.toNat_lt
      simp at past
      omega
    | some iss =>
      refine done ?_
      by_cases acked : (sndState a q).synAcked = true
      · exact SendStream.sndState_synAcked_append a q _ acked
      · have una := SendStream.sndState_una_of_syn_unacked a q iss selected (Bool.eq_false_of_not_eq_true acked)
        rw [ZeroWindow.sndState_append]
        simp [sndStep, process, ack, selected, una ▸ past, una]
  | synchronized => exact synchronized_append now _

/-- A synchronized log is ESTABLISHED, or its user called CLOSE before that. -/
theorem established_or_closeCall {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handedOff cookie)
    (synced : phase a (proj tr) = .synchronized) :
    established a (proj tr) = true ∨ tr.any Entry.closeCall = true := by
  unfold phase at synced
  split at synced
  · next either =>
    exact (Bool.or_eq_true_iff.mp either).imp_right fun both =>
      TcpLayerTopCloseFin.closeCall_of_fin trace (Bool.and_eq_true_iff.mp both).2
  · repeat' split at synced
    all_goals cases synced

end TcpLayerHandshakeStays
