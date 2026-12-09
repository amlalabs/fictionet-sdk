import TcpProtoSpec.SendStream
import TcpProtoSpec.ResetProgress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowSynUnacked

/-! # Two reads of a row whose SYN is not yet acknowledged

A CLOSE in SYN-RECEIVED sends our FIN and enters FIN-WAIT-1 (RFC 9293 section
3.10.4), and the peer's FIN at SEG.ACK = SND.UNA = ISS moves the row to
CLOSING (section 3.10.7.4, fifth and eighth checks). On that row SND.UNA = ISS,
and two facts its processed row needs are not in `RowMatchesInc`:

* `SynUnackedUnseen`: a row with SND.UNA = ISS has seen no zero-window probe.
  The native marks a probe seen only when it sends one with text
  (`sent_zwp`), and text goes only once our SYN is acknowledged; OPEN,
  `accept_syn` and the TIME-WAIT reopen clear the mark (`start_sending`,
  `Incarnation::EMPTY`), and SND.UNA only moves up.
* `SynAckHeadLog`: a <SYN,ACK> owed in the log means our FIN is not sent yet,
  and the owed <SYN,ACK> is the head of the owed list and the only one. The
  arrivals that demand a <SYN,ACK> (LISTEN's SYN, the reopen SYN, the
  crossing SYN) come before any FIN of ours with nothing owed before them,
  and the first segment sent after the demand answers it (RFC 9293 section
  3.10.7.2 and 3.10.7.3); once the peer's SYN is in the log no arrival
  demands one (`demanded_ne_synAck`).

Both were run on the clause checker against native runs of a passive row
closed in SYN-RECEIVED that takes the peer's FIN at SEG.ACK = ISS
(`layers/tcp/tests/suite/closing_syn_unacked.rs`). `TcpLayerTopRowReads.RowReads`
carries both (`syn_unseen`, `synack_head`); the producers below build each
from what a step changes. -/

/-- A row with SND.UNA = ISS has seen no zero-window probe. -/
def SynUnackedUnseen {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.send.una = row.send.iss → row.retrans.probe_seen = false

/-- The first SYN,ACK precedes our FIN and is the unique queue head. -/
def FirstSynAckHeadLog (a : Agreed) (p : List Event) : Prop :=
  Reply.synAck ∈ owedReplies a p →
    ourFinSeq p = none ∧ (owedReplies a p).head? = some Reply.synAck ∧
      Reply.synAck ∉ (owedReplies a p).tail

/-- The head and FIN constraints hold up to the first SYN,ACK on the wire. -/
def SynAckHeadLog (a : Agreed) (p : List Event) : Prop :=
  (ourSyns p).any (·.isSynAck) = false → FirstSynAckHeadLog a p

theorem noSynAck_before_append {p q : List Event}
    (after : (ourSyns (p ++ q)).any (·.isSynAck) = false) :
    (ourSyns p).any (·.isSynAck) = false := by
  have append : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
    simp [ourSyns, txs, List.filterMap_append]
  rw [append, List.any_append, Bool.or_eq_false_iff] at after
  exact after.1

/-- `SynAckHeadLog` of a record's last log. -/
def SynAckOwedHead (inc : Inc Msg) : Prop := SynAckHeadLog inc.agreed inc.proto

section Unseen

variable {Bf Rn : Type}

/-- A row with no probe seen: OPEN, `accept_syn` and the TIME-WAIT reopen
(`start_sending`, `Incarnation::EMPTY`). -/
theorem unseen_of_probe_false {row : conn.Conn Bf Rn} (h : row.retrans.probe_seen = false) :
    SynUnackedUnseen row := fun _ _ => h

/-- A row whose SYN is acknowledged: a probe sent with text, an ACK that
acknowledges our SYN, the TIME-WAIT restore. -/
theorem unseen_of_iss_lt_una {row : conn.Conn Bf Rn} (h : row.send.iss.val < row.send.una.val) :
    SynUnackedUnseen row := by
  intro _ hui
  rw [hui] at h
  exact absurd h (Nat.lt_irrefl _)

/-- A step that sets no probe mark and leaves SND.UNA = ISS only where it was:
the steps that keep the mark, SND.UNA and ISS, and every step that moves
SND.UNA only up past ISS. -/
theorem unseen_of_step {row row' : conn.Conn Bf Rn} (old : SynUnackedUnseen row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row'.send.iss → row.send.una = row.send.iss)
    (probe : row'.retrans.probe_seen = true → row.retrans.probe_seen = true) :
    SynUnackedUnseen row' := by
  intro h4 hui
  cases hp : row'.retrans.probe_seen with
  | false => rfl
  | true =>
    have h0 := old (four h4) (una hui)
    rw [probe hp] at h0
    cases h0

/-- A step that keeps the state, ISS, SND.UNA and the probe mark. -/
theorem unseen_of_same {row row' : conn.Conn Bf Rn} (old : SynUnackedUnseen row)
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una)
    (probe : row'.retrans.probe_seen = row.retrans.probe_seen) : SynUnackedUnseen row' :=
  unseen_of_step old (fun h => state ▸ h) (fun h => by rw [← una, ← iss]; exact h)
    (fun h => probe ▸ h)

end Unseen

section Head

/-- A log that owes no <SYN,ACK>. -/
theorem head_of_notMem {a : Agreed} {p : List Event}
    (h : Reply.synAck ∉ owedReplies a p) : SynAckHeadLog a p := fun _ hm => absurd hm h

/-- The empty log owes nothing. -/
theorem head_nil (a : Agreed) : SynAckHeadLog a [] := by
  intro _ hm
  have h0 : owedReplies a [] = [] := rfl
  rw [h0] at hm
  cases hm

/-- A record whose log and agreement are another's. -/
theorem owedHead_of_log {inc inc' : Inc Msg} (old : SynAckOwedHead inc)
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto) :
    SynAckOwedHead inc' := by
  unfold SynAckOwedHead
  rw [agreed, proto]
  exact old

/-- An event that is no segment and no close (`cwndReduced`, the path MTU
events, `closeRequested`) keeps the owed replies and our FIN. -/
theorem head_snoc_quiet {a : Agreed} {p : List Event} {e : Event}
    (he : e.tx? = none) (hr : e.rx? = none) (hc : ∀ t r, e ≠ .closed t r)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [e]) := by
  have howed : owedReplies a (p ++ [e]) = owedReplies a p := by
    rw [ResetProgress.owedReplies_append]
    cases e <;>
      first
        | rfl
        | exact absurd rfl (hc _ _)
        | (simp [Event.tx?, Event.rx?] at he hr)
  have hfin : ourFinSeq p = none → ourFinSeq (p ++ [e]) = none := by
    intro h
    rw [SendStream.ourFinSeq_append, h]
    cases e <;>
      first
        | rfl
        | (simp [Event.tx?] at he)
  intro first hm
  specialize old (noSynAck_before_append first)
  rw [howed] at hm ⊢
  exact ⟨hfin (old hm).1, (old hm).2⟩

/-- A close owes nothing after it. -/
theorem head_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (r : CloseCause) :
    SynAckHeadLog a (p ++ [.closed t r]) := by
  intro _ hm
  rw [ResetProgress.owedReplies_append] at hm
  simp [TcpProtoSpec.owedStep] at hm

/-- The pop of a sent segment that answers the head. -/
private theorem pop_no_synAck {o : List Reply} (hd : o.head? = some Reply.synAck)
    (htl : Reply.synAck ∉ o.tail) :
    Reply.synAck ∉ (match o with
      | [] => []
      | r :: rest => if r.isAck then rest.filter (fun (q : Reply) => !q.isAck) else rest) := by
  cases o with
  | nil => simp
  | cons r rest =>
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    simp only [List.tail_cons] at htl
    have hna : Reply.synAck.isAck = false := rfl
    simp only [hna, Bool.false_eq_true, ↓reduceIte]
    exact htl

/-- A non-reset send can leave a unique head SYN-ACK only by sending a queued
standalone ACK while the retransmission is blocked. -/
theorem retained_synAck_is_retry {a : Agreed} {p : List Event} {x : Tx}
    (noReset : x.seg.header.flags.rst = false) (old : FirstSynAckHeadLog a p)
    (after : Reply.synAck ∈ owedReplies a (p ++ [.sent x])) :
    retryAckForm a p x.seg (owedReplies a p) = true := by
  rw [ResetProgress.owedReplies_append] at after
  have before := (Replies.owedStep_sent_sublist _).subset after
  obtain ⟨_, _, unique⟩ := old before
  cases queue : owedReplies a p with
  | nil => rw [queue] at before; cases before
  | cons head rest =>
    rw [queue] at after unique
    cases form : retryAckForm a p x.seg (head :: rest) with
    | true => rfl
    | false =>
      simp only [TcpProtoSpec.owedStep, noReset, form, Bool.false_eq_true, ↓reduceIte] at after
      exact False.elim (unique (List.mem_filter.mp after).1)

/-- If the first SYN,ACK is the unique head, any handshake debt surviving
a non-reset send belongs to a SYN,ACK already recorded on the wire. -/
theorem retained_synAck_has_prior {a : Agreed} {p : List Event} {x : Tx}
    (noReset : x.seg.header.flags.rst = false)
    (first : SynAckHeadLog a p)
    (after : Reply.synAck ∈ owedReplies a (p ++ [.sent x])) :
    (ourSyns p).any (·.isSynAck) = true := by
  cases prior : (ourSyns p).any (·.isSynAck) with
  | true => rfl
  | false =>
    have form := retained_synAck_is_retry noReset (first prior) after
    cases queue : owedReplies a p with
    | nil => rw [queue] at form; cases form
    | cons head rest =>
      rw [queue] at form
      obtain ⟨_, _, sent, _⟩ := Replies.retryAckForm_cons.mp form
      exact Bool.noConfusion (prior.symm.trans sent)

/-- **A segment we send keeps the reads.** A <SYN,ACK> owed is the head and
the only one (`old`): a segment that answers the head pops it, so none is
owed after it; a reset that answers an owed reset behind it leaves the head
in place, and a reset carries no FIN. -/
theorem head_snoc_sent {a : Agreed} {p : List Event} {x : Tx}
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [.sent x]) := by
  intro first hm
  have unsent := noSynAck_before_append first
  cases hrst : x.seg.header.flags.rst with
  | false =>
    exact False.elim (Bool.noConfusion (unsent.symm.trans (retained_synAck_has_prior hrst old hm)))
  | true =>
    specialize old unsent
    rw [ResetProgress.owedReplies_append] at hm ⊢
    unfold TcpProtoSpec.owedStep at hm ⊢
    simp only [hrst, ↓reduceIte] at hm ⊢
    cases hrm : removeAnsweredRst x.seg (owedReplies a p) with
    | none =>
      rw [hrm] at hm
      simp only at hm
      have hin : Reply.synAck ∈ owedReplies a p := by
        revert hm
        cases owedReplies a p with
        | nil => intro h; cases h
        | cons r rest =>
          intro h
          simp only at h
          split at h
          · exact List.mem_cons_of_mem _ (List.mem_of_mem_filter h)
          · exact List.mem_cons_of_mem _ h
      obtain ⟨-, hd, htl⟩ := old hin
      exact absurd hm (pop_no_synAck hd htl)
    | some o' =>
      rw [hrm] at hm
      simp only at hm ⊢
      have hin : Reply.synAck ∈ owedReplies a p :=
        (Replies.removeAnsweredRst_sublist hrm).subset hm
      obtain ⟨hnone, hd, htl⟩ := old hin
      have hfin : ourFinSeq (p ++ [.sent x]) = none := by
        rw [SendStream.ourFinSeq_append, hnone]
        simp [hrst]
      refine ⟨hfin, ?_⟩
      revert hrm hd htl
      cases owedReplies a p with
      | nil => intro _ hd; cases hd
      | cons r rest =>
        intro hrm hd htl
        simp only [List.head?_cons, Option.some.injEq] at hd
        subst hd
        simp only [List.tail_cons] at htl
        have hcons : removeAnsweredRst x.seg (Reply.synAck :: rest) =
            (removeAnsweredRst x.seg rest).map (Reply.synAck :: ·) := rfl
        rw [hcons] at hrm
        obtain ⟨rest', hrest, rfl⟩ := Option.map_eq_some_iff.1 hrm
        refine ⟨rfl, ?_⟩
        simp only [List.tail_cons]
        exact fun h => htl ((Replies.removeAnsweredRst_sublist hrest).subset h)

/-- With a <SYN,ACK> owed in the settled list, settling kept the list: an
arrival that enters ESTABLISHED turns every owed <SYN,ACK> into an ACK. -/
private theorem settle_eq_of_mem {a : Agreed} {p : List Event} {x : Rx} {o : List Reply}
    (h : Reply.synAck ∈ settleOwed a p x o) : settleOwed a p x o = o := by
  cases enters : entersEstablished a p x with
  | false => exact settleOwed_of_not_enters o enters
  | true => exact False.elim (synAck_notMem_settleOwed_of_enters o enters h)

/-- **An arrival keeps the reads** when the <SYN,ACK> it may demand comes with
nothing owed before it and our FIN not sent (`hdem`): the arrivals of LISTEN
and SYN-SENT that demand it; every other arrival demands none
(`demanded_ne_synAck`). Settling an owed <SYN,ACK> into an ACK leaves none
owed; a demanded ACK or reset joins the list behind the head. -/
theorem head_snoc_received {a : Agreed} {p : List Event} {x : Rx}
    (hdem : demandedReply a p x = some Reply.synAck → x.d.action ≠ .rstClose →
      ourFinSeq p = none ∧ settleOwed a p x (owedReplies a p) = [])
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [.received x]) := by
  have hfin : ourFinSeq p = none → ourFinSeq (p ++ [.received x]) = none := by
    intro h
    rw [SendStream.ourFinSeq_append, h]
  intro first hm
  specialize old (noSynAck_before_append first)
  rw [ResetProgress.owedReplies_append] at hm ⊢
  unfold TcpProtoSpec.owedStep at hm ⊢
  simp only at hm ⊢
  by_cases hfl : (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen) = true
  · rw [ite_eq_left hfl] at hm
    cases hm
  · rw [ite_eq_right hfl] at hm ⊢
    cases hd : demandedReply a p x with
    | none =>
      rw [hd] at hm
      simp only at hm ⊢
      have hset := settle_eq_of_mem hm
      rw [hset] at hm ⊢
      exact ⟨hfin (old hm).1, (old hm).2⟩
    | some r =>
      rw [hd] at hm
      simp only at hm ⊢
      by_cases hrc : (x.d.action == .rstClose) = true
      · rw [ite_eq_left hrc] at hm
        have hrc' : x.d.action = .rstClose := by simpa using hrc
        have hr : r = Reply.synAck := (List.mem_singleton.1 hm).symm
        subst hr
        unfold demandedReply at hd
        rw [hrc'] at hd
        simp at hd
      · rw [ite_eq_right hrc] at hm ⊢
        have hrc' : x.d.action ≠ .rstClose := by simpa using hrc
        by_cases hr : r = Reply.synAck
        · subst hr
          obtain ⟨hnone, hnil⟩ := hdem hd hrc'
          rw [hnil]
          exact ⟨hfin hnone, by simp [queueDemand], by simp [queueDemand]⟩
        · have hm' : Reply.synAck ∈ settleOwed a p x (owedReplies a p) :=
            (mem_queueDemand.mp hm).resolve_right (fun e => hr e.symm)
          have append (o : List Reply) : queueDemand o r (x.d.action == .replyAck) = o ++ [r] := by
            simp [queueDemand, beq_false_of_ne hr]
          rw [append]
          have hset := settle_eq_of_mem hm'
          rw [hset] at hm' ⊢
          obtain ⟨hnone, hd0, htl⟩ := old hm'
          refine ⟨hfin hnone, ?_⟩
          revert hd0 htl
          cases owedReplies a p with
          | nil => intro hd0; cases hd0
          | cons q rest =>
            intro hd0 htl
            simp only [List.head?_cons, Option.some.injEq] at hd0
            subst hd0
            simp only [List.tail_cons] at htl
            refine ⟨rfl, ?_⟩
            simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton,
              not_or]
            exact ⟨htl, fun h => hr h.symm⟩

/-- No arrival demands a <SYN,ACK> once the peer's SYN is in the log
(SYN-RECEIVED and the synchronized states): there it owes an ACK, a reset
or nothing (`demandedReply`). -/
theorem demanded_ne_synAck {a : Agreed} {p : List Event} {x : Rx}
    (h : (peerSyn p).isSome = true) (ordinary : x.d.action = .replyAck → passiveSynRetry a p x = false) :
    demandedReply a p x ≠ some Reply.synAck := by
  have hph : phase a p = .synchronized ∨ phase a p = .synReceived := by
    unfold phase
    rw [h]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  intro hd
  unfold demandedReply at hd
  rcases hph with hph | hph <;> rw [hph] at hd <;> split at hd <;> simp_all

/-- An arrival after the peer's SYN keeps the reads. -/
theorem head_snoc_received_synced {a : Agreed} {p : List Event} {x : Rx}
    (h : (peerSyn p).isSome = true) (ordinary : x.d.action = .replyAck → passiveSynRetry a p x = false)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [.received x]) :=
  head_snoc_received (fun hd => absurd hd (demanded_ne_synAck h ordinary)) old

/-- A log of one arrival: the first SYN of a passive open or a reopen. -/
theorem head_single_received (a : Agreed) (x : Rx) : SynAckHeadLog a [.received x] := by
  have h := head_snoc_received (a := a) (p := []) (x := x)
    (fun _ _ => ⟨rfl, by rw [show owedReplies a [] = [] from rfl]; exact settleOwed_nil a [] x⟩)
    (head_nil a)
  rw [List.nil_append] at h
  exact h

/-- An event that is no arrival keeps the reads. -/
theorem head_snoc_noRx {a : Agreed} {p : List Event} {e : Event} (he : e.rx? = none)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [e]) := by
  cases e with
  | sent x => exact head_snoc_sent old
  | received x => simp [Event.rx?] at he
  | closed t r => exact head_snoc_closed a p t r
  | cwndReduced t => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | pathMtuReduced t n => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | pathMtuConfirmed t n => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | pathProbeRequested t n k => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | closeRequested t => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old

theorem owedReplies_cwnd (a : Agreed) (p ws : List Event) (hws : ∀ e ∈ ws, ∃ t, e = .cwndReduced t) :
    owedReplies a (p ++ ws) = owedReplies a p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : ∀ e ∈ w, ∃ t, e = .cwndReduced t := fun e' he' => hws e' (List.mem_append_left _ he')
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, ← ih hw]
    unfold owedReplies
    rw [TcpLayerTopInv.withPrefix_snoc_inv, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl

/-- A congestion-only suffix cannot change a pending handshake reply. -/
theorem head_append_cwnd {a : Agreed} {p es : List Event}
    (cwnd : ∀ ev ∈ es, ∃ t, ev = .cwndReduced t) (old : SynAckHeadLog a p) :
    SynAckHeadLog a (p ++ es) := by
  induction es generalizing p with
  | nil => rw [List.append_nil]; exact old
  | cons e es ih =>
    have h1 := head_snoc_noRx (h e List.mem_cons_self) old
    have h2 := ih (p ++ [e]) (fun e' he' => h e' (List.mem_cons_of_mem _ he')) h1
    rw [List.append_assoc, List.singleton_append] at h2
    exact h2

/-- After the peer SYN, an ordinary receive can only retain an existing SYN,ACK. -/
theorem mem_snoc_received_synced {a : Agreed} {p : List Event} {x : Rx}
    (peer : (peerSyn p).isSome = true) (ordinary : x.d.action = .replyAck → passiveSynRetry a p x = false)
    (member : Reply.synAck ∈ owedReplies a (p ++ [.received x])) : Reply.synAck ∈ owedReplies a p := by
  rw [ResetProgress.owedReplies_append] at member
  rcases Replies.owedStep_handshake_mem (Or.inl rfl) member with old | ⟨rx, same, demand⟩
  · exact old
  · obtain rfl := Event.received.inj same
    exact absurd demand (demanded_ne_synAck peer ordinary)

/-- An ordinary suffix after the peer SYN keeps the first-handshake reply at the head. -/
theorem head_append_synced {a : Agreed} (p es : List Event) (h : (peerSyn p).isSome = true)
    (old : SynAckHeadLog a p)
    (ordinary : ∀ pre rx, (pre, .received rx) ∈ withPrefixAux p es →
      rx.d.action = .replyAck → passiveSynRetry a pre rx = false) :
    SynAckHeadLog a (p ++ es) := by
  induction es generalizing p with
  | nil => simpa using old
  | cons e es ih =>
    have head : SynAckHeadLog a (p ++ [e]) := by
      cases e with
      | received rx => exact head_snoc_received_synced h (ordinary p rx List.mem_cons_self) old
      | _ => exact head_snoc_noRx rfl old
    have peer : (peerSyn (p ++ [e])).isSome = true := by
      obtain ⟨syn, same⟩ := Option.isSome_iff_exists.mp h
      rw [Handshake.peerSyn_append same]; rfl
    simpa only [List.append_assoc, List.singleton_append] using
      ih (p ++ [e]) peer head (fun pre rx mem => ordinary pre rx (List.mem_cons_of_mem _ mem))

/-! ### Which replies stay owed

A step owes a <SYN,ACK> after it only if it was owed before, unless an arrival
demands one; once the peer's SYN is in the log no arrival does
(`demanded_ne_synAck`). A segment we send that is no reset answers an owed
<SYN,ACK>, the head (`SynAckHeadLog`). -/

/-- A segment we send owes nothing that was not owed before it. -/
theorem mem_snoc_sent {a : Agreed} {p : List Event} {x : Tx} {q : Reply}
    (hm : q ∈ owedReplies a (p ++ [.sent x])) : q ∈ owedReplies a p := by
  rw [ResetProgress.owedReplies_append] at hm
  exact (Replies.owedStep_sent_sublist _).subset hm

/-- A send that answers the first handshake reply removes it. -/
theorem notMem_snoc_sent {a : Agreed} {p : List Event} {x : Tx}
    (hrst : x.seg.header.flags.rst = false) (old : FirstSynAckHeadLog a p)
    (ordinary : retryAckForm a p x.seg (owedReplies a p) = false) :
    Reply.synAck ∉ owedReplies a (p ++ [.sent x]) :=
  fun member => Bool.noConfusion (ordinary.symm.trans (retained_synAck_is_retry hrst old member))

/-- An event that is no segment and no close keeps the owed replies. -/
theorem owed_snoc_quiet {a : Agreed} {p : List Event} {e : Event}
    (he : e.tx? = none) (hr : e.rx? = none) (hc : ∀ t r, e ≠ .closed t r) :
    owedReplies a (p ++ [e]) = owedReplies a p := by
  rw [ResetProgress.owedReplies_append]
  cases e <;>
    first
      | rfl
      | exact absurd rfl (hc _ _)
      | (simp [Event.tx?, Event.rx?] at he hr)

/-- An event that is no arrival owes nothing that was not owed before it. -/
theorem mem_snoc_noRx {a : Agreed} {p : List Event} {e : Event} {q : Reply}
    (he : e.rx? = none) (hm : q ∈ owedReplies a (p ++ [e])) : q ∈ owedReplies a p := by
  cases e with
  | sent x => exact mem_snoc_sent hm
  | received x => simp [Event.rx?] at he
  | closed t r =>
    rw [ResetProgress.owedReplies_append] at hm
    simp [TcpProtoSpec.owedStep] at hm
  | cwndReduced t =>
    rwa [owed_snoc_quiet (e := Event.cwndReduced t) rfl rfl (fun _ _ => nofun)] at hm
  | pathMtuReduced t n =>
    rwa [owed_snoc_quiet (e := Event.pathMtuReduced t n) rfl rfl (fun _ _ => nofun)] at hm
  | pathMtuConfirmed t n =>
    rwa [owed_snoc_quiet (e := Event.pathMtuConfirmed t n) rfl rfl (fun _ _ => nofun)] at hm
  | pathProbeRequested t n k =>
    rwa [owed_snoc_quiet (e := Event.pathProbeRequested t n k) rfl rfl (fun _ _ => nofun)] at hm
  | closeRequested t =>
    rwa [owed_snoc_quiet (e := Event.closeRequested t) rfl rfl (fun _ _ => nofun)] at hm

/-- Events that are no arrivals owe nothing that was not owed before them. -/
theorem mem_append_noRx {a : Agreed} (p es : List Event) (h : ∀ e ∈ es, e.rx? = none)
    {q : Reply} (hm : q ∈ owedReplies a (p ++ es)) : q ∈ owedReplies a p := by
  induction es generalizing p with
  | nil => rw [List.append_nil] at hm; exact hm
  | cons e es ih =>
    rw [← List.singleton_append, ← List.append_assoc] at hm
    exact mem_snoc_noRx (h e List.mem_cons_self)
      (ih (p ++ [e]) (fun e' he' => h e' (List.mem_cons_of_mem _ he')) hm)

/-- An ordinary suffix after the peer SYN cannot create a new SYN,ACK obligation. -/
theorem mem_append_synced {a : Agreed} (p es : List Event) (h : (peerSyn p).isSome = true)
    (hm : Reply.synAck ∈ owedReplies a (p ++ es))
    (ordinary : ∀ pre rx, (pre, .received rx) ∈ withPrefixAux p es →
      rx.d.action = .replyAck → passiveSynRetry a pre rx = false) : Reply.synAck ∈ owedReplies a p := by
  induction es generalizing p with
  | nil => simpa using hm
  | cons e es ih =>
    have peer : (peerSyn (p ++ [e])).isSome = true := by
      obtain ⟨syn, same⟩ := Option.isSome_iff_exists.mp h
      rw [Handshake.peerSyn_append same]; rfl
    have head := ih (p ++ [e]) peer (by simpa only [List.append_assoc, List.singleton_append] using hm)
      (fun pre rx mem => ordinary pre rx (List.mem_cons_of_mem _ mem))
    cases e <;> first
      | exact mem_snoc_noRx rfl head
      | exact mem_snoc_received_synced h (ordinary _ _ List.mem_cons_self) head

end Head

end TcpLayerTopRowSynUnacked

#print axioms TcpLayerTopRowSynUnacked.unseen_of_probe_false
#print axioms TcpLayerTopRowSynUnacked.unseen_of_iss_lt_una
#print axioms TcpLayerTopRowSynUnacked.unseen_of_step
#print axioms TcpLayerTopRowSynUnacked.unseen_of_same
#print axioms TcpLayerTopRowSynUnacked.head_of_notMem
#print axioms TcpLayerTopRowSynUnacked.head_nil
#print axioms TcpLayerTopRowSynUnacked.owedHead_of_log
#print axioms TcpLayerTopRowSynUnacked.head_snoc_quiet
#print axioms TcpLayerTopRowSynUnacked.head_snoc_closed
#print axioms TcpLayerTopRowSynUnacked.head_snoc_sent
#print axioms TcpLayerTopRowSynUnacked.head_snoc_received
#print axioms TcpLayerTopRowSynUnacked.demanded_ne_synAck
#print axioms TcpLayerTopRowSynUnacked.head_snoc_received_synced
#print axioms TcpLayerTopRowSynUnacked.head_single_received
#print axioms TcpLayerTopRowSynUnacked.head_snoc_noRx
#print axioms TcpLayerTopRowSynUnacked.head_append_noRx
#print axioms TcpLayerTopRowSynUnacked.head_append_synced
#print axioms TcpLayerTopRowSynUnacked.mem_snoc_sent
#print axioms TcpLayerTopRowSynUnacked.notMem_snoc_sent
#print axioms TcpLayerTopRowSynUnacked.mem_append_noRx
#print axioms TcpLayerTopRowSynUnacked.mem_append_synced
