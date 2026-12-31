import RfcFormTcpCalls.ArrivalEvents
import RfcFormTcpCalls.RefusalReadings
import TcpProtoSpec.Handshake.Part1

/-! # What TCP does with a segment PAWS refused

RFC 7323 5.3 R1: it sends an ACK and drops the segment. Two rules come before that: the pacing of ACKs
to invalid segments (RFC 5961 5) withholds the ACK, and a <SYN> in TIME-WAIT opens the connection
again or is dropped (RFC 6191 2). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.Lookup

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

theorem action_of_refused {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (recv : RecvOk net cfg a p x) (refused : x.d.verdict = .rejectSendAck)
    (heard : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false) :
    x.d.action = .replyAck ∨ x.d.action = .reopen ∨
      (x.d.action = .dropSilent ∧ ((((x.seg.header.flags.syn && phase a p == .synchronized && !timeWait a p) ||
            (x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin)) = true ∧
          invalidAckPaced cfg a p x.t = true) ∨
        (timeWait a p = true ∧ x.seg.isInitialSyn = true ∧
          rfc6191Honor x.d.timestampOffer a p x.seg = false))) := by
  obtain ⟨_, _, syn, _, _, _, rst, _⟩ := recv.refused_old_tsval refused
  have ok := recv.action
  rw [heard] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  unfold ActionOk at ok
  dsimp only at ok
  have later : phase a p = .synReceived ∨ phase a p = .synchronized := by
    unfold phase; rw [syn]; split
    · exact .inr rfl
    · exact .inl rfl
  have retry : passiveSynRetry a p x = false := by simp [passiveSynRetry, refused]
  rw [rst] at ok
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ok
  have replies : (if x.d.verdict = .rejectSendAck then x.d.action =
      (if (passiveSynRetry a p x && (ourSyns p).isEmpty) || ((passiveSynRetry a p x ||
        ((x.seg.header.flags.syn && phase a p == .synchronized && !timeWait a p) ||
          (x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin))) &&
            invalidAckPaced cfg a p x.t) then .dropSilent else .replyAck) else True) →
      x.d.action = .replyAck ∨ x.d.action = .reopen ∨
      (x.d.action = .dropSilent ∧ ((((x.seg.header.flags.syn && phase a p == .synchronized && !timeWait a p) ||
            (x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin)) = true ∧
          invalidAckPaced cfg a p x.t = true) ∨
        (timeWait a p = true ∧ x.seg.isInitialSyn = true ∧
          rfc6191Honor x.d.timestampOffer a p x.seg = false))) := by
    intro reply
    rw [ite_eq_left refused, retry] at reply
    simp only [Bool.false_and, Bool.false_or] at reply
    split at reply
    · rename_i paced
      exact .inr (.inr ⟨reply, .inl (Bool.and_eq_true _ _ |>.mp paced)⟩)
    · exact .inl reply
  rcases later with at_ | at_ <;> rw [at_] at ok replies ⊢ <;>
  · dsimp only at ok
    rcases ok with ⟨wait, initial, -, ⟨fresh, -⟩ | ⟨-, honor⟩⟩ | reply
    · exact absurd refused fresh
    · split at honor
      · exact .inr (.inl honor)
      · rename_i old
        exact .inr (.inr ⟨honor, .inr ⟨wait, initial, Bool.eq_false_iff.mpr old⟩⟩)
    · rw [ite_eq_left refused] at reply
      exact replies (by rw [ite_eq_left refused]; exact reply)

variable {Secret Message : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {log : List (HostEv Message)}
  {cs : Nat → List (Inc Message)}

/-- What TCP did with a segment PAWS refused, in any reading of a host's log. -/
theorem refused_action (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat}
    (named : nm ∈ names log) {c : Inc Message} (member : c ∈ cs nm) {i : Nat} {x : Rx}
    (found : c.proto[i]? = some (.received x)) (refused : x.d.verdict = .rejectSendAck) :
    x.d.action = .replyAck ∨ x.d.action = .reopen ∨
      (x.d.action = .dropSilent ∧ ((((x.seg.header.flags.syn && phase c.agreed (c.proto.take i) == .synchronized &&
              !timeWait c.agreed (c.proto.take i)) ||
            (x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin)) = true ∧
          invalidAckPaced ((cfgOf secret).of nm) c.agreed (c.proto.take i) x.t = true) ∨
        (timeWait c.agreed (c.proto.take i) = true ∧
          x.seg.isInitialSyn = true ∧
          rfc6191Honor x.d.timestampOffer c.agreed (c.proto.take i) x.seg = false))) := by
  have record := reads.1 nm named
  obtain ⟨net, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  have events := trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have recv := (events _ (mem_withPrefix_of_getElem? _ found)).2.2.2.2.2.2
  refine action_of_refused recv refused ?_
  -- TCP took this record's <SYN>, so its address is none that TCP hears no <SYN> on.
  have single : net.localGroup = false := by
    obtain ⟨_, _, seen, _⟩ := recv.refused_old_tsval refused
    obtain ⟨syn, first⟩ := Option.isSome_iff_exists.mp seen
    obtain ⟨inside, isSyn, processed⟩ := Handshake.peerSyn_mem first
    have before : Event.received syn ∈ c.proto := by
      obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp inside
      cases e <;> cases is
      exact List.mem_of_mem_take listed
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp before
    have earlier := (events _ (mem_withPrefix_of_getElem? _ at_)).2.2.2.2.2.2
    have action := earlier.action
    rw [isSyn, processed] at action
    cases group : net.localGroup with
    | false => rfl
    | true => simp [group] at action
  rw [single, Bool.and_false, Bool.or_false]
  obtain ⟨-, own⟩ := refused_is_own record member found refused
  have inOwn : Event.received x ∈ proj (entries c.own) := by
    rw [proto_eq_carried_append_pevs, List.getElem?_append_right own] at found
    exact List.mem_of_getElem? found
  obtain ⟨e, ofRecord, entry, shape, is⟩ := arrival_event inOwn
  have segment : ∃ m, entry = .received x m := by
    have whole : entry ∈ entries c.log := mem_entries shape (List.mem_append_right _ ofRecord)
    have allowed := trace.1 _ whole
    cases entry with
    | received _ m => cases is; exact ⟨m, rfl⟩
    | wire _ => cases is; exact allowed.elim
    | user _ call => cases call <;> cases is
    | _ => cases is
  obtain ⟨m, rfl⟩ := segment
  have listed : e ∈ (subLog nm log).map Tagged.ev := by
    rw [record.2.2.2.2.2.1]
    exact List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, member, rfl⟩, ofRecord⟩
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp listed
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (mem_of_mem_subLog inside)
  rcases shape with shape | shape
  · obtain ⟨j, place⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨d, -, tag⟩ := record.2.2.2.2.2.2.2.1 j y place
    have pair : y.pair = some d.pair := tag.2.1 (by rw [shape]; rfl)
    have rule := reads.2.1 k _ at_
    simp only [EvOk, shape, pair] at rule
    obtain ⟨went, dispatch, holds, -⟩ := rule
    have heard : discardsIngress x.arrival = false := by
      cases went with
      | ignored => exact holds.elim
      | tcb _ => exact dispatch.1
      | listen _ => exact dispatch.1
      | closed _ => exact holds.elim
    exact (Bool.or_eq_false_iff.mp heard).2
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, processed, _⟩ :=
      reads.2.cookieOpensOk.1 k nm y x m at_ shape
    have action := recv.action
    rw [processed] at action
    cases discards : discardsSyn x.arrival with
    | false => rfl
    | true => simp [discards] at action

end TcpProtoSpec.HostCalls
