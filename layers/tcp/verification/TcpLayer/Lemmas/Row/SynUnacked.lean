import TcpLayer.Inv.TopInv
import TcpProtoSpec.SendStream
import TcpProtoSpec.ResetProgress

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
(`layers/tcp/tests/closing_syn_unacked.rs`). `TcpLayerTopRowReads.RowReads`
carries both (`syn_unseen`, `synack_head`); the producers below build each
from what a step changes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowSynUnacked

/-- A row with SND.UNA = ISS has seen no zero-window probe. -/
def SynUnackedUnseen {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.send.una = row.send.iss → row.retrans.probe_seen = false

/-- A <SYN,ACK> owed after the log `p` means our FIN is not sent, it is the
head of the owed list, and no other <SYN,ACK> is owed behind it. -/
def SynAckHeadLog (a : Agreed) (p : List Event) : Prop :=
  Reply.synAck ∈ owedReplies a p →
    ourFinSeq p = none ∧ (owedReplies a p).head? = some Reply.synAck ∧
      Reply.synAck ∉ (owedReplies a p).tail

/-- `SynAckHeadLog` of a record's last log. -/
def SynAckOwedHead (inc : Inc Msg) : Prop := SynAckHeadLog inc.agreed inc.proto

section Unseen

variable {Bf Rn : Type}

/-- A row without a four-tuple (CLOSED or LISTEN). -/
theorem unseen_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    SynUnackedUnseen row := fun four => absurd four h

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

/-- A step that sets the probe mark only on a row whose SYN is acknowledged
(the native `sent_zwp`: a probe with text). -/
theorem unseen_of_mark {row row' : conn.Conn Bf Rn} (old : SynUnackedUnseen row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row'.send.iss → row.send.una = row.send.iss)
    (probe : row'.retrans.probe_seen = true →
      row.retrans.probe_seen = true ∨ row'.send.iss.val < row'.send.una.val) :
    SynUnackedUnseen row' := by
  intro h4 hui
  cases hp : row'.retrans.probe_seen with
  | false => rfl
  | true =>
    rcases probe hp with h | h
    · have h0 := old (four h4) (una hui)
      rw [h] at h0
      cases h0
    · rw [hui] at h
      exact absurd h (Nat.lt_irrefl _)

end Unseen

section Head

/-- A log that owes no <SYN,ACK>. -/
theorem head_of_notMem {a : Agreed} {p : List Event}
    (h : Reply.synAck ∉ owedReplies a p) : SynAckHeadLog a p := fun hm => absurd hm h

/-- The empty log owes nothing. -/
theorem head_nil (a : Agreed) : SynAckHeadLog a [] := by
  intro hm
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
  intro hm
  rw [howed] at hm ⊢
  exact ⟨hfin (old hm).1, (old hm).2⟩

/-- A close owes nothing after it. -/
theorem head_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (r : CloseCause) :
    SynAckHeadLog a (p ++ [.closed t r]) := by
  intro hm
  rw [ResetProgress.owedReplies_append] at hm
  simp [TcpProtoSpec.owedStep] at hm

/-- An arrival that resets the connection, returns it to LISTEN or reopens it
owes nothing after it (`owedStep` flushes the list). -/
theorem head_snoc_received_flush (a : Agreed) (p : List Event) (x : Rx)
    (hx : x.d.action = .reset ∨ x.d.action = .toListen ∨ x.d.action = .reopen) :
    SynAckHeadLog a (p ++ [.received x]) := by
  intro hm
  rw [ResetProgress.owedReplies_append] at hm
  unfold TcpProtoSpec.owedStep at hm
  rcases hx with h | h | h <;> simp [h] at hm

/-- An event whose owed list is the old one and which sends no FIN keeps the
reads. -/
theorem head_snoc_of_owed {a : Agreed} {p : List Event} {e : Event}
    (howed : owedReplies a (p ++ [e]) = owedReplies a p)
    (hfin : ourFinSeq p = none → ourFinSeq (p ++ [e]) = none)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [e]) := by
  intro hm
  rw [howed] at hm ⊢
  exact ⟨hfin (old hm).1, (old hm).2⟩

/-- What `removeAnsweredRst` leaves was owed before. -/
private theorem mem_of_removeAnsweredRst (s : Segment) :
    ∀ (o o' : List Reply), removeAnsweredRst s o = some o' → ∀ q ∈ o', q ∈ o
  | [], o', h => by
    have h' : (none : Option (List Reply)) = some o' := h
    cases h'
  | r :: rest, o', h => by
    intro q hq
    have hcons : ∀ (r' : Reply), (removeAnsweredRst s rest).map (r' :: ·) = some o' →
        q ∈ r' :: rest := by
      intro r' hm
      obtain ⟨rest', hrest, rfl⟩ := Option.map_eq_some_iff.1 hm
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_removeAnsweredRst s rest rest' hrest q hq')
    cases r with
    | rst orig =>
      have h' : (if RstFormOk orig s then some rest
          else (removeAnsweredRst s rest).map (Reply.rst orig :: ·)) = some o' := h
      split at h'
      · obtain rfl := Option.some.inj h'
        exact List.mem_cons_of_mem _ hq
      · exact hcons _ h'
    | synAck => exact hcons Reply.synAck h
    | ack n => exact hcons (Reply.ack n) h
    | ackData => exact hcons Reply.ackData h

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

/-- **A segment we send keeps the reads.** A <SYN,ACK> owed is the head and
the only one (`old`): a segment that answers the head pops it, so none is
owed after it; a reset that answers an owed reset behind it leaves the head
in place, and a reset carries no FIN. -/
theorem head_snoc_sent {a : Agreed} {p : List Event} {x : Tx}
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [.sent x]) := by
  intro hm
  rw [ResetProgress.owedReplies_append] at hm ⊢
  unfold TcpProtoSpec.owedStep at hm ⊢
  simp only at hm ⊢
  cases hrst : x.seg.header.flags.rst with
  | false =>
    simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hm
    revert hm
    generalize hqueue : owedReplies a p = queue
    cases queue with
    | nil => intro empty; cases empty
    | cons r rest =>
      intro member
      have inTail := List.mem_of_mem_filter member
      have inQueue : Reply.synAck ∈ owedReplies a p := by
        rw [hqueue]
        exact List.mem_cons_of_mem _ inTail
      obtain ⟨_, _, noDuplicate⟩ := old inQueue
      rw [hqueue] at noDuplicate
      exact False.elim (noDuplicate inTail)
  | true =>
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
        mem_of_removeAnsweredRst x.seg _ o' hrm _ hm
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
        exact fun h => htl (mem_of_removeAnsweredRst x.seg rest rest' hrest _ h)

/-- With a <SYN,ACK> owed in the settled list, settling kept the list: an
arrival that enters ESTABLISHED turns every owed <SYN,ACK> into an ACK. -/
private theorem settle_eq_of_mem {a : Agreed} {p : List Event} {x : Rx} {o : List Reply}
    (h : Reply.synAck ∈ settleOwed a p x o) : settleOwed a p x o = o := by
  unfold settleOwed at h ⊢
  split
  · rename_i hent
    rw [ite_eq_left hent] at h
    obtain ⟨q, -, hq⟩ := List.mem_map.1 h
    cases q <;> simp [Reply.settled] at hq
  · rfl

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
  intro hm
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
          exact ⟨hfin hnone, rfl, by simp⟩
        · have hm' : Reply.synAck ∈ settleOwed a p x (owedReplies a p) := by
            rcases List.mem_append.1 hm with h | h
            · exact h
            · exact absurd (List.mem_singleton.1 h).symm hr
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
    (h : (peerSyn p).isSome = true) : demandedReply a p x ≠ some Reply.synAck := by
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
    (h : (peerSyn p).isSome = true) (old : SynAckHeadLog a p) :
    SynAckHeadLog a (p ++ [.received x]) :=
  head_snoc_received (fun hd => absurd hd (demanded_ne_synAck h)) old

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

/-- Events that are no arrivals keep the reads. -/
theorem head_append_noRx {a : Agreed} (p es : List Event) (h : ∀ e ∈ es, e.rx? = none)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ es) := by
  induction es generalizing p with
  | nil => rw [List.append_nil]; exact old
  | cons e es ih =>
    have h1 := head_snoc_noRx (h e List.mem_cons_self) old
    have h2 := ih (p ++ [e]) (fun e' he' => h e' (List.mem_cons_of_mem _ he')) h1
    rw [List.append_assoc, List.singleton_append] at h2
    exact h2

/-- One event after the peer's SYN keeps the reads. -/
theorem head_snoc_synced {a : Agreed} {p : List Event} {e : Event}
    (h : (peerSyn p).isSome = true) (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [e]) := by
  cases e with
  | received x => exact head_snoc_received_synced h old
  | sent x => exact head_snoc_sent old
  | closed t r => exact head_snoc_closed a p t r
  | cwndReduced t => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | pathMtuReduced t n => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | pathMtuConfirmed t n => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | pathProbeRequested t n k => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old
  | closeRequested t => exact head_snoc_quiet rfl rfl (fun _ _ => nofun) old

/-- Events after the peer's SYN keep the reads. -/
theorem head_append_synced {a : Agreed} (p es : List Event) (h : (peerSyn p).isSome = true)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ es) := by
  induction es generalizing p with
  | nil => rw [List.append_nil]; exact old
  | cons e es ih =>
    have h1 : SynAckHeadLog a (p ++ [e]) := head_snoc_synced h old
    have hps : (peerSyn (p ++ [e])).isSome = true := by
      cases hf : peerSyn p with
      | none => rw [hf] at h; cases h
      | some ps => rw [Handshake.peerSyn_append hf]; rfl
    have h2 := ih (p ++ [e]) hps h1
    rw [List.append_assoc, List.singleton_append] at h2
    exact h2

/-! ### Which replies stay owed

A step owes a <SYN,ACK> after it only if it was owed before, unless an arrival
demands one; once the peer's SYN is in the log no arrival does
(`demanded_ne_synAck`). A segment we send that is no reset answers an owed
<SYN,ACK>, the head (`SynAckHeadLog`). -/

/-- A segment we send owes nothing that was not owed before it. -/
theorem mem_snoc_sent {a : Agreed} {p : List Event} {x : Tx} {q : Reply}
    (hm : q ∈ owedReplies a (p ++ [.sent x])) : q ∈ owedReplies a p := by
  rw [ResetProgress.owedReplies_append] at hm
  unfold TcpProtoSpec.owedStep at hm
  simp only at hm
  cases hrst : x.seg.header.flags.rst with
  | false =>
    simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hm
    revert hm
    cases owedReplies a p with
    | nil => intro h; cases h
    | cons r rest => intro h; exact List.mem_cons_of_mem _ (List.mem_of_mem_filter h)
  | true =>
    simp only [hrst, ↓reduceIte] at hm
    cases hrm : removeAnsweredRst x.seg (owedReplies a p) with
    | none =>
      rw [hrm] at hm
      simp only at hm
      revert hm
      cases owedReplies a p with
      | nil => intro h; cases h
      | cons r rest =>
        intro h
        simp only at h
        split at h
        · exact List.mem_cons_of_mem _ (List.mem_of_mem_filter h)
        · exact List.mem_cons_of_mem _ h
    | some o' =>
      rw [hrm] at hm
      exact mem_of_removeAnsweredRst x.seg _ o' hrm _ hm

/-- A segment we send that is no reset leaves no <SYN,ACK> owed: an owed one is
the head and the only one, and the segment pops the head. -/
theorem notMem_snoc_sent {a : Agreed} {p : List Event} {x : Tx}
    (hrst : x.seg.header.flags.rst = false) (old : SynAckHeadLog a p) :
    Reply.synAck ∉ owedReplies a (p ++ [.sent x]) := by
  intro hm
  obtain ⟨-, hd, htl⟩ := old (mem_snoc_sent hm)
  rw [ResetProgress.owedReplies_append] at hm
  unfold TcpProtoSpec.owedStep at hm
  simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hm
  revert hm hd htl
  cases owedReplies a p with
  | nil => intro hd; cases hd
  | cons r rest =>
    intro _ htl hm
    exact htl (List.mem_of_mem_filter hm)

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

/-- An arrival after the peer's SYN owes no <SYN,ACK> that was not owed before it. -/
theorem mem_snoc_received_synced {a : Agreed} {p : List Event} {x : Rx}
    (h : (peerSyn p).isSome = true)
    (hm : Reply.synAck ∈ owedReplies a (p ++ [.received x])) :
    Reply.synAck ∈ owedReplies a p := by
  rw [ResetProgress.owedReplies_append] at hm
  unfold TcpProtoSpec.owedStep at hm
  simp only at hm
  by_cases hfl : (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen) = true
  · rw [ite_eq_left hfl] at hm
    cases hm
  · rw [ite_eq_right hfl] at hm
    cases hd : demandedReply a p x with
    | none =>
      rw [hd] at hm
      simp only at hm
      rw [settle_eq_of_mem hm] at hm
      exact hm
    | some r =>
      rw [hd] at hm
      simp only at hm
      have hr : r ≠ Reply.synAck := fun e => demanded_ne_synAck h (e ▸ hd)
      by_cases hrc : (x.d.action == .rstClose) = true
      · rw [ite_eq_left hrc] at hm
        exact absurd (List.mem_singleton.1 hm).symm hr
      · rw [ite_eq_right hrc] at hm
        rcases List.mem_append.1 hm with h' | h'
        · rw [settle_eq_of_mem h'] at h'
          exact h'
        · exact absurd (List.mem_singleton.1 h').symm hr

/-- One event after the peer's SYN owes no <SYN,ACK> that was not owed before it. -/
theorem mem_snoc_synced {a : Agreed} {p : List Event} {e : Event}
    (h : (peerSyn p).isSome = true) (hm : Reply.synAck ∈ owedReplies a (p ++ [e])) :
    Reply.synAck ∈ owedReplies a p := by
  cases e with
  | received x => exact mem_snoc_received_synced h hm
  | _ => exact mem_snoc_noRx rfl hm

/-- Events after the peer's SYN owe no <SYN,ACK> that was not owed before them. -/
theorem mem_append_synced {a : Agreed} (p es : List Event) (h : (peerSyn p).isSome = true)
    (hm : Reply.synAck ∈ owedReplies a (p ++ es)) : Reply.synAck ∈ owedReplies a p := by
  induction es generalizing p with
  | nil => rw [List.append_nil] at hm; exact hm
  | cons e es ih =>
    have hps : (peerSyn (p ++ [e])).isSome = true := by
      cases hf : peerSyn p with
      | none => rw [hf] at h; cases h
      | some ps => rw [Handshake.peerSyn_append hf]; rfl
    rw [← List.singleton_append, ← List.append_assoc] at hm
    exact mem_snoc_synced h (ih (p ++ [e]) hps hm)

end Head

end TcpLayerTopRowSynUnacked

#print axioms TcpLayerTopRowSynUnacked.unseen_of_not_four
#print axioms TcpLayerTopRowSynUnacked.unseen_of_probe_false
#print axioms TcpLayerTopRowSynUnacked.unseen_of_iss_lt_una
#print axioms TcpLayerTopRowSynUnacked.unseen_of_step
#print axioms TcpLayerTopRowSynUnacked.unseen_of_same
#print axioms TcpLayerTopRowSynUnacked.unseen_of_mark
#print axioms TcpLayerTopRowSynUnacked.head_of_notMem
#print axioms TcpLayerTopRowSynUnacked.head_nil
#print axioms TcpLayerTopRowSynUnacked.owedHead_of_log
#print axioms TcpLayerTopRowSynUnacked.head_snoc_quiet
#print axioms TcpLayerTopRowSynUnacked.head_snoc_closed
#print axioms TcpLayerTopRowSynUnacked.head_snoc_received_flush
#print axioms TcpLayerTopRowSynUnacked.head_snoc_of_owed
#print axioms TcpLayerTopRowSynUnacked.head_snoc_sent
#print axioms TcpLayerTopRowSynUnacked.head_snoc_received
#print axioms TcpLayerTopRowSynUnacked.demanded_ne_synAck
#print axioms TcpLayerTopRowSynUnacked.head_snoc_received_synced
#print axioms TcpLayerTopRowSynUnacked.head_single_received
#print axioms TcpLayerTopRowSynUnacked.head_snoc_noRx
#print axioms TcpLayerTopRowSynUnacked.head_append_noRx
#print axioms TcpLayerTopRowSynUnacked.head_append_synced
#print axioms TcpLayerTopRowSynUnacked.head_snoc_synced
#print axioms TcpLayerTopRowSynUnacked.mem_snoc_sent
#print axioms TcpLayerTopRowSynUnacked.notMem_snoc_sent
#print axioms TcpLayerTopRowSynUnacked.mem_append_noRx
#print axioms TcpLayerTopRowSynUnacked.mem_append_synced
