import RfcFormTcpHeldListen
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.HandshakeStays.Checked
import TcpProtoSpec.SendStream.Part5

/-! # Nothing is taken from the peer before our SYN is acknowledged

A CLOSE in SYN-RECEIVED sends the FIN before that (RFC 9293 3.10.4). The connection then goes on in FIN-WAIT-1, where an
ACK that does not cover our SYN is not acceptable (`boundAckByAcknowledged`), and a segment without an acceptable ACK is
dropped with its text and its FIN (3.10.7.4, fifth check).

A log whose SYN is not acknowledged has moved RCV.NXT over no octet (`no_octet_taken`) and no FIN (`no_fin_taken`). -/

open TcpProtoSpec TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerHandshakeStays

/-- What is not acknowledged at the end of a log is not before it. -/
private theorem young_before {a : Agreed} {q rest : List Event} (young : (sndState a (q ++ rest)).synAcked = false) :
    (sndState a q).synAcked = false := by
  by_contra acked
  exact Bool.false_ne_true
    (young.symm.trans (SendStream.sndState_synAcked_append a q rest (Bool.eq_true_of_not_eq_false acked)))

/-- Before the SYN is acknowledged no octet after it is. -/
private theorem acked_zero (a : Agreed) {p : List Event} (young : (sndState a p).synAcked = false) :
    ackedStreamOffset a p = 0 := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton q e ih =>
    have before := young_before young
    have same : ∀ iss, (sndState a q).iss = some iss → (sndStep a (sndState a q) (q, e)).una = iss := fun iss is => by
      rw [← ZeroWindow.sndState_append]
      exact SendStream.sndState_una_of_syn_unacked a _ iss (SendStream.iss_stays q e is) young
    unfold ackedStreamOffset at ih ⊢
    rw [Progress.withPrefix_append, List.foldl_append, ih before]
    cases is : (sndState a q).iss with
    | none => simp [is]
    | some iss =>
      simp [is, same iss is, SendStream.sndState_una_of_syn_unacked a q iss is before, lt32]

/-- An ACK from the number after the SYN on, in a flight of less than half the space, goes past the SYN. -/
private theorem past_syn {iss next ack : UInt32} (half : (next - iss).toNat < 2147483648) (low : le32 (iss + 1) ack = true)
    (high : le32 ack next = true) : lt32 iss ack = true := by
  have := iss.toNat_lt
  have := next.toNat_lt
  have := ack.toNat_lt
  simp only [le32, SendStream.lt32_toNat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one, ← UInt32.toNat_inj] at *
  omega

/-- What a connection processes after its FIN acknowledges its SYN. -/
private theorem acked_of_processed {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (bound : cfg.boundAckByAcknowledged = true) (check : cfg.rfc5961Ack = true)
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (action : ActionOk net cfg a p x)
    (process : x.d.action = .process) (peer : (peerSyn p).isSome = true) (fin : (ourFinSeq p).isSome = true) :
    (sndState a (p ++ [.received x])).synAcked = true := by
  have now : phase a p = .synchronized := by simp [phase, peer, fin]
  obtain ⟨f, fin⟩ := Option.isSome_iff_exists.mp fin
  have selected := ((SendStream.PrivateHelpers.sndOctetsInv_of_eventOk events).2.2.2.1 f fin).1
  obtain ⟨iss, is⟩ := Option.isSome_iff_exists.mp selected
  cases acked : (sndState a p).synAcked with
  | true => exact SendStream.sndState_synAcked_append a p _ acked
  | false =>
    have una := SendStream.sndState_una_of_syn_unacked a p iss is acked
    have half := SendStream.sndFlight_lt_half_of_eventOk events selected
    have synced := synced_of_actionOk action (.inr now) (.inl process)
    have reach : ackReach cfg a p = 0 := by simp [ackReach, bound, now, acked_zero a acked]
    have start : ackCheckUna cfg a p = iss + 1 := by simp [ackCheckUna, bound, now, acked, una]
    unfold SyncedActionOk ChallengeOk ackAction at synced
    simp only [reach, start, now, check, process] at synced
    have ack : x.seg.header.flags.ack = true := by grind
    have low : le32 (iss + 1) x.seg.header.ack = true := by grind
    have high : le32 x.seg.header.ack (sndState a p).nxt = true := by grind
    have past : lt32 iss x.seg.header.ack = true := past_syn (una ▸ half) low high
    rw [ZeroWindow.sndState_append]
    simp [sndStep, process, ack, is, una, past, high]

/-- A log whose SYN is not acknowledged at its end is not ready for text at any arrival it took. -/
private theorem not_ready {net : Network} {cfg : LocalConfig} {a : Agreed} {q rest : List Event} {x : Rx}
    (bound : cfg.boundAckByAcknowledged = true) (check : cfg.rfc5961Ack = true)
    (events : ∀ pe ∈ withPrefix (q ++ .received x :: rest), EventOk net cfg a pe) (taken : x.taken = true)
    (young : (sndState a (q ++ .received x :: rest)).synAcked = false) :
    (established a (q ++ [.received x]) || ((peerSyn q).isSome && (ourFinSeq q).isSome)) = false := by
  have here : (sndState a (q ++ [.received x])).synAcked = false :=
    young_before (rest := rest) (by rwa [List.append_assoc, List.singleton_append])
  have ok := (events _ (mem_withPrefix_split q _ rest)).recv_ok.action
  obtain ⟨-, process⟩ := Bool.and_eq_true_iff.mp taken
  have process : x.d.action = .process := by simpa using process
  by_contra ready
  rcases Bool.or_eq_true_iff.mp (Bool.eq_true_of_not_eq_false ready) with done | both
  · exact Bool.false_ne_true (here.symm.trans (Bool.and_eq_true_iff.mp done).2)
  · obtain ⟨peer, fin⟩ := Bool.and_eq_true_iff.mp both
    refine Bool.false_ne_true (here.symm.trans (acked_of_processed bound check
      (fun pe inside => events pe (SendStream.withPrefix_append_mem inside)) ?_ process peer fin))
    split at ok
    · rw [process] at ok; cases ok
    · exact ok

/-- **Before our SYN is acknowledged, RCV.NXT passes no octet of the peer.** -/
theorem no_octet_taken {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (bound : cfg.boundAckByAcknowledged = true) (check : cfg.rfc5961Ack = true)
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (young : (sndState a p).synAcked = false) :
    rcvdData a p = 0 := by
  refine List.sum_eq_zero fun n here => ?_
  obtain ⟨⟨q, e⟩, member, rfl⟩ := List.mem_map.mp here
  obtain ⟨rest, split⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split member
  obtain rfl : p = q ++ e :: rest := split
  cases e with
  | received x =>
    have ready := fun taken => Bool.or_eq_false_iff.mp (not_ready bound check events taken young)
    dsimp only
    rw [receiveState_snoc]
    cases state : receiveState a q with
    | none => cases taken : x.taken <;> simp [receiveStep, receiveArrival, taken, ready]
    | some old =>
      cases taken : x.taken <;> cases done : old.finDone <;>
        simp [receiveStep, receiveArrival, taken, done, ready]
  | _ => rfl

/-- **Before our SYN is acknowledged, RCV.NXT does not pass the peer's FIN.** -/
theorem no_fin_taken {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (bound : cfg.boundAckByAcknowledged = true) (check : cfg.rfc5961Ack = true)
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (young : (sndState a p).synAcked = false) :
    peerFinSeq a p = none := by
  suffices still : ∀ state, receiveState a p = some state → state.finDone = false by
    unfold peerFinSeq
    cases is : receiveState a p with
    | none => rfl
    | some state => simp [still state is]
  induction p using List.reverseRecOn with
  | nil => nofun
  | append_singleton q e ih =>
    have old := ih (fun pe inside => events pe (SendStream.withPrefix_append_mem inside)) (young_before young)
    intro state is
    rw [receiveState_snoc] at is
    cases e with
    | received x =>
      obtain ⟨arrived, was, rfl⟩ := Option.map_eq_some_iff.mp is
      cases taken : x.taken with
      | false => exact old arrived (by simpa [receiveArrival, taken] using was)
      | true =>
        exact TcpLayerTopCloseArriveTwSpec.receiveArrival_finDone_false (cfgOf := fun _ : Unit => cfg) (secret := ())
          (fun pe inside => events pe (SendStream.withPrefix_append_mem inside)) (events _ (mem_withPrefix_split q _ []))
          (not_ready bound check events taken young) old arrived was
    | sent =>
      obtain ⟨before, was, rfl⟩ := Option.map_eq_some_iff.mp is
      exact old before was
    | _ => exact old state is

end TcpLayerHandshakeStays
