import RfcFormTcpUniqAccepted
import TcpProtoSpec.SendStream.Part1
import TcpLayer.Lemmas.Arrive.AckCheckUna

/-! # The octets received are the same in two readings of one connection

`peerOctets` is the peer's data as far as RCV.NXT has advanced (RFC 9293 3.10.7.4). Two readings of one
connection (`ProtoRel`) may differ in what they keep of the text on the SYN that reopened it. Before our SYN is
sent no ACK is acceptable, so no segment is taken (`none_taken`); and the first event after the SYN that
settles what is kept drops that text in both. So the octets are the same (`peerOctets_protoRel`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerRowAsLog

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net net₁ net₂ : Network}
  {tolPpm : Nat} {a a₁ a₂ : Agreed} {p p₁ p₂ : List Event}

/-- With no segment sent, the send state is the one a connection starts with, but for its windows. -/
private theorem sndState_unsent (a : Agreed) (p : List Event) (unsent : txs p = []) :
    (sndState a p).una = 0 ∧ (sndState a p).nxt = 0 := by
  have general : ∀ (s : SndState) (before after : List Event),
      s.iss = none → s.synAcked = false → s.una = 0 → s.nxt = 0 → txs after = [] →
      ((withPrefixAux before after).foldl (sndStep a) s).una = 0 ∧
      ((withPrefixAux before after).foldl (sndStep a) s).nxt = 0 := by
    intro s before after
    induction after generalizing s before with
    | nil => intro _ _ una nxt _; exact ⟨una, nxt⟩
    | cons x rest ih =>
      intro iss acked una nxt none_
      cases x with
      | sent t => simp [txs, Event.tx?] at none_
      | received r =>
        simp only [withPrefixAux, List.foldl_cons, sndStep, iss, Option.isSome_none,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih s _ iss acked una nxt (by simpa [txs, Event.tx?] using none_)
      | _ =>
        simp only [withPrefixAux, List.foldl_cons, sndStep]
        exact ih s _ iss acked una nxt (by simpa [txs, Event.tx?] using none_)
  exact general SndState.init [] p rfl rfl rfl rfl unsent

/-- After the peer's SYN and before our own, no segment is taken: no ACK is acceptable (RFC 9293 3.10.7.4,
fifth check). -/
theorem none_taken {cfg : LocalConfig} {r : Rx} (rule : RecvOk net cfg a p r) (unsent : txs p = [])
    (syn : (peerSyn p).isSome = true) : r.taken = false := by
  have stage : phase a p = .synReceived := by
    unfold phase
    rw [established_false_of_txs_nil a p unsent, ourFinSeq_isSome_false_of_txs_nil p unsent, syn]
    rfl
  have waits : timeWait a p = false := by
    have none_ : ourFinSeq p = none := by
      have := ourFinSeq_isSome_false_of_txs_nil p unsent
      simpa using this
    unfold timeWait ourFinAcked
    rw [none_, Bool.and_false, Bool.false_and]
  obtain ⟨una, nxt⟩ := sndState_unsent a p unsent
  have synced : ∀ act, SyncedActionOk cfg a p r act → act ≠ .process := by
    intro act rule is
    subst is
    unfold SyncedActionOk ChallengeOk ackAction at rule
    dsimp only at rule
    rw [ackCheckUna_of_synReceived cfg a p stage, una, nxt, stage] at rule
    have never : ¬ (lt32 0 r.seg.header.ack = true ∧ le32 r.seg.header.ack 0 = true) := by
      rintro ⟨above, below⟩
      rw [TcpProtoSpec.SendStream.lt32_of_le32 below] at above
      cases above
    grind
  have action : r.d.action ≠ .process := by
    have action := rule.action
    split at action
    · rw [action]; exact nofun
    · unfold ActionOk at action
      dsimp only at action
      rw [stage, waits] at action
      unfold ChallengeOk at action
      grind
  unfold Rx.taken
  rw [beq_false_of_ne action, Bool.and_false]

/-- The receive state after an arrival that is not taken. -/
private theorem receiveStep_not_taken (a : Agreed) (st : Option ReceiveState) {r : Rx} (no : r.taken = false) :
    receiveStep a st (p, .received r) = st.map fun q =>
      { q with queued := r.d.queued, fin := q.fin.filter (fun f => q.finDone || r.d.queued.contains f) } := by
  unfold receiveStep receiveArrival
  dsimp only
  rw [no]
  rfl

/-- What two readings of one connection have of its received octets at one place: the same; or, before our
SYN, the same octets passed and a queue that the first has empty. -/
def SameOctets (a₁ a₂ : Agreed) (p₁ p₂ : List Event) : Prop :=
  (receiveState a₁ p₁ = receiveState a₂ p₂ ∧ recvOctets a₁ p₁ = recvOctets a₂ p₂) ∨
  (txs p₁ = [] ∧ (peerSyn p₁).isSome = true ∧ (recvOctets a₁ p₁).held = [] ∧
    (recvOctets a₁ p₁).stream = (recvOctets a₂ p₂).stream ∧
    ∃ q₁ q₂, receiveState a₁ p₁ = some q₁ ∧ receiveState a₂ p₂ = some q₂ ∧ q₁.next = q₂.next ∧
      q₁.queued = [] ∧ q₁.fin = none ∧ q₁.finDone = false ∧ q₂.fin = none ∧ q₂.finDone = false)

theorem recvOctets_snoc (a : Agreed) (p : List Event) (e : Event) :
    recvOctets a (p ++ [e]) = recvOctetStep a (recvOctets a p) (p, e) := by
  unfold recvOctets
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem sameOctets (valid₁ : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (valid₂ : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ p₂) (rel : ProtoRel p₁ p₂)
    (scales : SynsWsConsistent p₁) :
    ∀ k, k ≤ p₁.length → SameOctets a₁ a₂ (p₁.take k) (p₂.take k) := by
  have valid : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ []) := by simpa using valid₂
  intro k
  induction k with
  | zero => intro _; exact .inl ⟨rfl, rfl⟩
  | succ k ih =>
    intro inside
    have at₁ : p₁[k]? = some p₁[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨e₂, at₂⟩ : ∃ e, p₂[k]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by rw [← rel.length]; omega)⟩
    generalize is₁ : p₁[k] = e₁ at at₁
    clear is₁
    have before := ih (by omega)
    have acks := sentAcks_eq valid₁ valid rel scales k (by omega)
    rw [List.append_nil] at acks
    have syn := peerSyn_isSome_protoRel (rel.take k)
    have places (r : Rx) : receivePositions a₁ (p₁.take k) r = receivePositions a₂ (p₂.take k) r :=
      receivePositions_congr r syn (ourSyns_protoRel (rel.take k)) acks
    rw [withPrefix_take_snoc p₁ at₁, withPrefix_take_snoc p₂ at₂]
    by_cases first : e₁ = e₂
    · subst first
      rcases before with ⟨states, octets⟩ | ⟨unsent, taken, noHeld, stream, q₁, q₂, is₁, is₂, next, left, fin₁, done₁,
        fin₂, done₂⟩
      · have after : receiveState a₁ (p₁.take k ++ [e₁]) = receiveState a₂ (p₂.take k ++ [e₁]) := by
          rw [receiveState_snoc, receiveState_snoc, states]
          cases e₁ with
          | received r =>
            simp only [receiveStep, receiveArrival]
            rw [places, established_eq a₁ a₂ ((rel.take k).append [_]), syn, ourFinSeq_protoRel (rel.take k)]
          | _ => rfl
        refine .inl ⟨after, ?_⟩
        rw [recvOctets_snoc, recvOctets_snoc, octets]
        unfold recvOctetStep
        cases e₁ with
        | received r => dsimp only; rw [after, states, places r]
        | sent t => dsimp only; rw [after]
        | _ => rfl
      · have event := valid₁.event_ok (mem_withPrefix_of_getElem? p₁ at₁)
        cases e₁ with
        | sent t =>
          have kept (y : UInt32) : t.loc.held y = false := by
            by_contra held
            obtain ⟨q, is, member, -⟩ := event.sent_held_queued (Bool.not_eq_false _ ▸ held)
            rw [is₁] at is
            cases is
            rw [left] at member
            cases member
          have after₁ : receiveState a₁ (p₁.take k ++ [.sent t]) = some { q₁ with queued := [] } := by
            rw [receiveState_snoc, is₁]
            simp [receiveStep, left]
          have after₂ : receiveState a₂ (p₂.take k ++ [.sent t]) = some { q₂ with queued := [] } := by
            rw [receiveState_snoc, is₂]
            simp [receiveStep, kept, fin₂]
          refine .inl ⟨?_, ?_⟩
          · rw [after₁, after₂, next, fin₁, fin₂, done₁, done₂]
          · rw [recvOctets_snoc, recvOctets_snoc]
            unfold recvOctetStep
            dsimp only
            rw [after₁, after₂, stream]
            simp
        | received r =>
          have no := none_taken event.recv_ok unsent taken
          have rule : ReceiveQueueOk a₁ (p₁.take k) r := event.recv_ok.2.2.2.2.2.1
          have nothing : r.d.queued = [] := by
            unfold ReceiveQueueOk receiveArrival at rule
            rw [is₁, no] at rule
            change ∀ y ∈ r.d.queued, y ∈ q₁.queued at rule
            rw [left] at rule
            exact List.eq_nil_iff_forall_not_mem.mpr fun y member => List.not_mem_nil (rule y member)
          have after₁ : receiveState a₁ (p₁.take k ++ [.received r]) = some { q₁ with queued := [] } := by
            rw [receiveState_snoc, is₁, receiveStep_not_taken a₁ _ no, nothing]
            simp [fin₁]
          have after₂ : receiveState a₂ (p₂.take k ++ [.received r]) = some { q₂ with queued := [] } := by
            rw [receiveState_snoc, is₂, receiveStep_not_taken a₂ _ no, nothing]
            simp [fin₂]
          refine .inl ⟨?_, ?_⟩
          · rw [after₁, after₂, next, fin₁, fin₂, done₁, done₂]
          · rw [recvOctets_snoc, recvOctets_snoc]
            unfold recvOctetStep
            dsimp only
            rw [after₁, after₂, is₁, is₂, stream]
            simp
        | _ =>
          refine .inr ⟨by unfold txs at unsent ⊢; rw [List.filterMap_append, unsent]; rfl, ?_,
            by rw [recvOctets_snoc]; exact noHeld,
            by rw [recvOctets_snoc, recvOctets_snoc]; exact stream,
            q₁, q₂, ?_, ?_, next, left, fin₁, done₁, fin₂, done₂⟩
          · unfold peerSyn rxs at taken ⊢
            rw [List.filterMap_append]
            simpa [Event.rx?] using taken
          · rw [receiveState_snoc, is₁]; rfl
          · rw [receiveState_snoc, is₂]; rfl
    · have start : k = 0 := by
        by_contra later
        have same := rel.getElem?_pos (Nat.pos_of_ne_zero later)
        rw [at₁, at₂] at same
        exact first (Option.some.inj same)
      subst start
      have general := receiveState_rel valid₁ valid rel scales 1 inside
      rw [List.append_nil, withPrefix_take_snoc p₁ at₁, withPrefix_take_snoc p₂ at₂] at general
      rcases rel with equal | ⟨y₁, y₂, tail, rfl, rfl, -, -, arrival, act₁, act₂, none_, noFin, isSyn⟩
      · rw [equal, at₂] at at₁
        exact (first (Option.some.inj at₁).symm).elim
      cases at₁
      cases at₂
      have seg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [arrival]
      have place : receivePositions a₁ [] y₁ = receivePositions a₂ [] y₂ := by
        have start : (peerSyn []).isNone = true := rfl
        unfold receivePositions
        simp only [start, ite_true, seg]
      have take_ (a : Agreed) (r : Rx) : (receiveState a [.received r]).isSome = r.taken := by
        change (receiveStep a none ([], .received r)).isSome = _
        unfold receiveStep receiveArrival
        cases taken : r.taken <;> simp [taken]
      have before₁ : receiveState a₁ [] = none := rfl
      have before₂ : receiveState a₂ [] = none := rfl
      simp only [List.take_zero, List.nil_append] at general ⊢
      have taken : y₁.taken = y₂.taken := by
        rcases general with same | ⟨-, q₁, q₂, is₁, is₂, -⟩
        · exact (take_ a₁ y₁).symm.trans ((congrArg Option.isSome same).trans (take_ a₂ y₂))
        · rw [← take_ a₁ y₁, ← take_ a₂ y₂, is₁, is₂]; rfl
      have step (a : Agreed) (r : Rx) : recvOctets a [.received r] = recvOctetStep a ⟨[], []⟩ ([], .received r) := rfl
      rcases general with same | ⟨unsent, q₁, q₂, is₁, is₂, next, left, fin₁, done₁, fin₂, done₂⟩
      · refine .inl ⟨same, ?_⟩
        rw [step, step]
        unfold recvOctetStep
        dsimp only [List.nil_append]
        rw [same, before₁, before₂, seg, taken, place]
      · refine .inr ⟨unsent, ?_, ?_, ?_, q₁, q₂, is₁, is₂, next, left, fin₁, done₁, fin₂, done₂⟩
        · simp [peerSyn, rxs, Event.rx?, isSyn, act₁]
        · rw [step]
          unfold recvOctetStep
          dsimp only [List.nil_append]
          rw [is₁]
          simp [left]
        · rw [step, step]
          unfold recvOctetStep
          dsimp only [List.nil_append]
          rw [is₁, is₂, before₁, before₂, seg, taken, place]
          dsimp only
          rw [next, fin₁, fin₂]

/-- The octets RCV.NXT advanced over are the same in two readings of a connection. -/
theorem peerOctets_protoRel (valid₁ : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (valid₂ : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ p₂) (rel : ProtoRel p₁ p₂)
    (scales : SynsWsConsistent p₁) : peerOctets a₁ p₁ = peerOctets a₂ p₂ := by
  have all := sameOctets valid₁ valid₂ rel scales p₁.length (Nat.le_refl _)
  rw [List.take_length, rel.length, List.take_length] at all
  rcases all with ⟨-, same⟩ | ⟨-, -, -, same, -⟩
  · exact congrArg RecvOctets.stream same
  · exact same

end TcpLayerRowAsLog
