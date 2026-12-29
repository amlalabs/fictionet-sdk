import TcpTwoEnds.Receiver.Octets
import TcpTwoEnds.Receiver.Window

/-! # What holds of the receiver after every log of the rules

`walk` goes over the log, one event at a time. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds.Receiver

open TcpProtoSpec.SendStream TcpProtoSpec.Received

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {base : UInt32} {n : Nat} {r : Rx}

/-- What holds of the receiver after a log: nothing before the peer's SYN, and `At` from the octet after it. -/
def Walked (a : Agreed) (p : List Event) : Prop :=
  match peerSyn p with
  | none => receiveState a p = none ∧ recvOctets a p = ⟨[], []⟩ ∧ sentAcks a p = []
  | some s => ∃ q, receiveState a p = some q ∧ At a p (s.seg.header.seq + 1) q (recvOctets a p) ∧
      Announced a p (s.seg.header.seq + 1) ((peerOctets a p).length + q.finDone.toNat)

private theorem Walked.received (walked : Walked a p) (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (ok : RecvOk net cfg a p r) : Walked a (p ++ [.received r]) := by
  have queue := ok.2.2.2.2.2.1
  unfold Walked at walked ⊢
  rw [peerSyn_received]
  cases syn : peerSyn p with
  | none =>
    rw [syn] at walked
    obtain ⟨state, octets, acks⟩ := walked
    have acks : sentAcks a (p ++ [.received r]) = [] := by rw [sentAcks_snoc]; simp [syn, acks]
    have verdict : r.taken = (r.seg.isSyn && r.d.action == .process) := by
      rcases ok.2.2.2.1 with is | ⟨-, missing⟩
      · unfold Rx.taken
        rw [is]
        simp only [rxEffect, syn, Option.isNone_none, ite_true]
        cases r.seg.isSyn <;> cases r.d.action == .process <;> rfl
      · simp [missingTs, tsOkNow, handshakeSeen, syn] at missing
    dsimp only
    rw [← verdict]
    cases taken : r.taken with
    | false =>
      have state : receiveState a (p ++ [.received r]) = none := by
        rw [receiveState_snoc, state]; simp [receiveStep, receiveArrival, taken]
      exact ⟨state, by rw [recvOctets_snoc]; simp [recvOctetStep, state, octets], acks⟩
    | true =>
      have start : At a p (r.seg.header.seq + 1) (fresh r) (recvOctets a p) := by
        rw [octets]
        exact ⟨(UInt32.add_zero _).symm, nofun, nofun, nofun, nofun, nofun, nofun⟩
      have empty : (peerOctets a p).length = 0 := by unfold peerOctets; rw [octets]; rfl
      obtain ⟨c, d, now_, -, -, at_⟩ := start.busy (by rw [state]; rfl) queue taken rfl (empty ▸ positions_first syn ok)
        fun y there => octet_or_fin ok there fun _ => by
          have := (List.mem_filter.mp there).2
          simp only [syn, Option.isNone_none, ite_true, Bool.and_eq_true, bne_iff_ne] at this
          exact this.1
      exact ⟨c, now_, at_, by unfold Announced; rw [acks]; exact nofun⟩
  | some s =>
    rw [syn] at walked
    obtain ⟨q, state, at_, announced⟩ := walked
    have is_ : (peerSyn p).isSome = true := by rw [syn]; rfl
    obtain ⟨-, next, small, -⟩ := ok.2.2.2.2.2.2.2.2.2.2 (synced_of_syn is_)
    unfold RcvNxtOk at next
    rw [state] at next
    have next : r.d.rcvNxt = s.seg.header.seq + 1 + .ofNat ((peerOctets a p).length + q.finDone.toNat) := next.trans at_.next
    have left := announced.left
    rw [← next] at left
    have acks : sentAcks a (p ++ [.received r]) = (sentAcks a p).filterMap (remainingWindow r.d.rcvNxt) := by
      rw [sentAcks_snoc]; simp [is_]
    dsimp only
    have announced_ : ∀ {n' : Nat}, (peerOctets a p).length + q.finDone.toNat ≤ n' →
        n' ≤ (peerOctets a p).length + q.finDone.toNat + 2 ^ 30 →
        Announced a (p ++ [.received r]) (s.seg.header.seq + 1) n' := by
      intro n' from_ to_ w member
      rw [acks] at member
      exact ⟨(left w member).1, _, (left w member).2.trans next, from_, to_⟩
    by_cases none_ : r.taken = false ∨ q.finDone = true
    · obtain ⟨c, now_, done, same, at'⟩ := at_.quiet state queue none_
      exact ⟨c, now_, at', by rw [same, done]; exact announced_ (Nat.le_refl _) (Nat.le_add_right _ _)⟩
    · obtain ⟨taken, open_⟩ := not_or.mp none_
      rw [Bool.not_eq_false] at taken
      rw [Bool.not_eq_true] at open_
      have process : r.d.action = .process := by
        unfold Rx.taken at taken
        exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp taken).2
      have offered := announced.positions is_ next ((window_le events small).trans_lt (by decide))
      rw [open_] at offered announced_
      obtain ⟨c, d, now_, moved, short, at'⟩ := at_.busy (by rw [state]; rfl) queue taken open_
        (fun y there => (offered y there).1)
        fun y there => octet_or_fin ok there fun flag => (offered y there).2 (no_syn_inside ok is_ process flag)
      rw [Bool.toNat_false, Nat.add_zero] at announced_
      exact ⟨c, now_, at', moved ▸ announced_ (Nat.le_add_right _ _) (Nat.add_le_add_left short _)⟩

private theorem Walked.sent {t : Tx} (walked : Walked a p) (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (ok : SendRules net cfg a p t) : Walked a (p ++ [.sent t]) := by
  obtain ⟨-, -, -, -, -, synAck, plain, -, -, window, -⟩ := ok
  have acked : (t.seg.header.flags.ack && !t.seg.header.flags.rst) = true →
      (peerSyn p).isSome = true ∧ RcvNxtOk a p t.seg.header.ack := by
    intro is
    obtain ⟨ack, reset⟩ := (Bool.and_eq_true _ _).mp is
    cases syn : t.seg.header.flags.syn with
    | true => exact ⟨(synAck syn ack).1, (synAck syn ack).2.2⟩
    | false =>
      obtain ⟨sync, -, -, -, next⟩ := plain syn (Bool.not_eq_true' _ |>.mp reset)
      exact ⟨synced_peerSyn sync, next⟩
  unfold Walked at walked ⊢
  rw [peerSyn_notReceived _ _ rfl]
  cases syn : peerSyn p with
  | none =>
    rw [syn] at walked
    obtain ⟨state, octets, acks⟩ := walked
    have silent : (t.seg.header.flags.ack && !t.seg.header.flags.rst) = false :=
      Bool.eq_false_iff.mpr fun is => by simpa [syn] using (acked is).1
    have state' : receiveState a (p ++ [.sent t]) = none := by rw [receiveState_snoc, state]; rfl
    exact ⟨state', by rw [recvOctets_snoc]; simp only [recvOctetStep, state', octets],
      by rw [sentAcks_snoc]; simp [silent, acks]⟩
  | some s =>
    rw [syn] at walked
    obtain ⟨q, state, at_, announced⟩ := walked
    have now_ : receiveState a (p ++ [.sent t]) = some { q with
        queued := q.queued.filter fun y => t.loc.held y || q.fin == some y } := by
      rw [receiveState_snoc, state]; rfl
    have octets : recvOctets a (p ++ [.sent t]) = { recvOctets a p with
        held := (recvOctets a p).held.filter fun h =>
          (q.queued.filter fun y => t.loc.held y || q.fin == some y).contains h.1 } := by
      rw [recvOctets_snoc]; simp only [recvOctetStep, now_]
    have same : peerOctets a (p ++ [.sent t]) = peerOctets a p := by unfold peerOctets; rw [octets]
    refine ⟨_, now_, ?_, ?_⟩
    · rw [octets]
      refine at_.keep _ rfl rfl (fun y => List.mem_of_mem_filter) (fun f => id) at_.ended (fun x => List.mem_of_mem_filter)
        (fun y member => ?_) rfl
      exact (at_.full y (List.mem_of_mem_filter member)).imp_left fun ⟨v, there⟩ =>
        ⟨v, List.mem_filter.mpr ⟨there, List.contains_iff_mem.mpr member⟩⟩
    · rw [same]
      unfold Announced
      rw [sentAcks_snoc]
      dsimp only
      split
      · next acks =>
        have next := (acked acks).2
        unfold RcvNxtOk at next
        rw [state] at next
        have next := next.trans at_.next
        intro w member
        rcases List.mem_append.mp member with old | new_
        · rw [next] at old
          exact ⟨(announced.left w old).1, _, (announced.left w old).2, Nat.le_refl _, Nat.le_add_right _ _⟩
        · cases List.mem_singleton.mp new_
          refine ⟨?_, _, next, Nat.le_refl _, Nat.le_add_right _ _⟩
          have scaled := (window_le events (Nat.mul_le_mul_right (2 ^ rcvShiftNow a p)
            (Nat.le_of_lt_succ t.seg.header.window.toNat_lt))).trans_lt (by decide : flight < 2 ^ 30)
          have := t.seg.header.window.toNat_lt
          dsimp only
          split <;> omega
      · exact announced

private theorem Walked.other {e : Event} (walked : Walked a p) (notSent : ∀ t, e ≠ .sent t)
    (notReceived : ∀ r, e ≠ .received r) : Walked a (p ++ [e]) := by
  have state : receiveState a (p ++ [e]) = receiveState a p := by
    rw [receiveState_snoc]
    cases e <;> first | rfl | exact absurd rfl (notSent _) | exact absurd rfl (notReceived _)
  have octets : recvOctets a (p ++ [e]) = recvOctets a p := by
    rw [recvOctets_snoc]
    cases e <;> first | rfl | exact absurd rfl (notSent _) | exact absurd rfl (notReceived _)
  have acks : sentAcks a (p ++ [e]) = sentAcks a p := by
    rw [sentAcks_snoc]
    cases e <;> first | rfl | exact absurd rfl (notSent _) | exact absurd rfl (notReceived _)
  have syn : peerSyn (p ++ [e]) = peerSyn p :=
    peerSyn_notReceived _ _ (by cases e <;> first | rfl | exact absurd rfl (notReceived _))
  unfold Walked Announced peerOctets at *
  rw [state, octets, acks, syn]
  split at walked
  · exact walked
  · obtain ⟨q, state, at_, announced⟩ := walked
    exact ⟨q, state, at_.keep e rfl rfl (fun _ => id) (fun _ => id) at_.ended (fun _ => id) at_.full rfl, announced⟩

/-- What holds of the receiver after every log of the rules. -/
theorem walk (p : List Event) (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) : Walked a p := by
  revert events
  refine snoc_induct (P := fun p => (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → Walked a p) (fun _ => ?_)
    (fun p e ih events => ?_) p
  · exact (⟨rfl, rfl, rfl⟩ : receiveState a [] = none ∧ recvOctets a [] = ⟨[], []⟩ ∧ sentAcks a [] = [])
  · have ⟨before, now_⟩ := allOk_snoc events
    cases e with
    | sent t => exact (ih before).sent before now_.sent_rules
    | received r => exact (ih before).received before now_.recv_ok
    | _ => exact (ih before).other (fun _ is => by cases is) fun _ is => by cases is

end TcpProtoSpec.TwoEnds.Receiver
