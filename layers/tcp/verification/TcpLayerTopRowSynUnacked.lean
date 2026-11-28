import TcpLayerTopInv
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
  and the owed <SYN,ACK> is the head of the owed list. The arrivals that
  demand a <SYN,ACK> (LISTEN's SYN, the reopen SYN, the crossing SYN) come
  before any FIN of ours, and the first segment that answers it is the
  <SYN,ACK> itself (RFC 9293 section 3.10.7.2 and 3.10.7.3).

Both were run on the clause checker against native runs of a passive row
closed in SYN-RECEIVED that takes the peer's FIN at SEG.ACK = ISS
(`layers/tcp/tests/closing_syn_unacked.rs`). The producers below build each
from what a step changes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowSynUnacked

/-- A row with SND.UNA = ISS has seen no zero-window probe. -/
def SynUnackedUnseen {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.send.una = row.send.iss → row.retrans.probe_seen = false

/-- A <SYN,ACK> owed after the log `p` means our FIN is not sent, and it is the
head of the owed list. -/
def SynAckHeadLog (a : Agreed) (p : List Event) : Prop :=
  Reply.synAck ∈ owedReplies a p →
    ourFinSeq p = none ∧ (owedReplies a p).head? = some Reply.synAck

/-- `SynAckHeadLog` of a record's last log. -/
def SynAckOwedHead (inc : Inc Msg) : Prop := SynAckHeadLog inc.agreed inc.proto

/-- The two reads, for the row `row` against its last log `inc`. -/
structure SynUnackedReads {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  unseen : SynUnackedUnseen row
  synack_head : SynAckOwedHead inc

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
        | exact absurd he (by simp [Event.tx?])
        | exact absurd hr (by simp [Event.rx?])
        | exact absurd rfl (hc _ _)
  have hfin : ourFinSeq p = none → ourFinSeq (p ++ [e]) = none := by
    intro h
    rw [SendStream.ourFinSeq_append, h]
    cases e <;>
      first
        | rfl
        | exact absurd he (by simp [Event.tx?])
  intro hm
  rw [howed] at hm ⊢
  exact ⟨hfin (old hm).1, (old hm).2⟩

/-- A close owes nothing after it. -/
theorem head_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (r : CloseCause) :
    SynAckHeadLog a (p ++ [.closed t r]) := by
  intro hm
  rw [ResetProgress.owedReplies_append] at hm
  simp [owedStep] at hm

/-- An arrival that resets the connection, returns it to LISTEN or reopens it
owes nothing after it (`owedStep` flushes the list). -/
theorem head_snoc_received_flush (a : Agreed) (p : List Event) (x : Rx)
    (hx : x.d.action = .reset ∨ x.d.action = .toListen ∨ x.d.action = .reopen) :
    SynAckHeadLog a (p ++ [.received x]) := by
  intro hm
  rw [ResetProgress.owedReplies_append] at hm
  unfold owedStep at hm
  rcases hx with h | h | h <;> simp [h] at hm

/-- An arrival that owes no <SYN,ACK> and owes nothing new keeps the owed list
when its settlement keeps it. -/
theorem head_snoc_of_owed {a : Agreed} {p : List Event} {e : Event}
    (howed : owedReplies a (p ++ [e]) = owedReplies a p)
    (hfin : ourFinSeq p = none → ourFinSeq (p ++ [e]) = none)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [e]) := by
  intro hm
  rw [howed] at hm ⊢
  exact ⟨hfin (old hm).1, (old hm).2⟩

/-- A segment we send that is no reset pops the head of the owed list: when a
<SYN,ACK> is owed, it is the head (`old`), the segment answering it carries no
FIN (`hfin`: the first segment after the demand is the <SYN,ACK> itself, RFC
9293 section 3.10.7.2 and `ReplyOk .synAck`), and a second owed <SYN,ACK>
behind it is the new head (`hrest`). -/
theorem head_snoc_sent {a : Agreed} {p : List Event} {x : Tx}
    (hrst : x.seg.header.flags.rst = false)
    (hfin : Reply.synAck ∈ owedReplies a p → x.seg.header.flags.fin = false)
    (hrest : Reply.synAck ∈ (owedReplies a p).tail →
      (owedReplies a p).tail.head? = some Reply.synAck)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [.sent x]) := by
  have hstep : owedReplies a (p ++ [.sent x]) =
      (match owedReplies a p with
        | [] => []
        | r :: rest => if r.isAck then rest.filter (fun q => !q.isAck) else rest) := by
    rw [ResetProgress.owedReplies_append]
    unfold owedStep
    simp only [hrst, Bool.false_eq_true, ↓reduceIte]
    try rfl
  intro hm
  rw [hstep] at hm ⊢
  cases ho : owedReplies a p with
  | nil => rw [ho] at hm; cases hm
  | cons r rest =>
    rw [ho] at hm hfin hrest
    have hin : Reply.synAck ∈ rest := by
      simp only at hm
      split at hm
      · exact List.mem_of_mem_filter hm
      · exact hm
    obtain ⟨hnone, hhd⟩ := old (by rw [ho]; exact List.mem_cons_of_mem _ hin)
    rw [ho] at hhd
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hna : Reply.synAck.isAck = false := rfl
    simp only [hna, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hrest (by simpa using hin)⟩
    rw [SendStream.ourFinSeq_append, hnone]
    simp [hfin (List.mem_cons_self), hrst]

/-- A step whose new owed list owes no <SYN,ACK>: every segment we send that is
no <SYN,ACK> while none is owed, and every arrival whose settlement and
demand hold none. -/
theorem head_of_notMem_snoc {a : Agreed} {p : List Event} {e : Event}
    (h : Reply.synAck ∉ owedReplies a (p ++ [e])) : SynAckHeadLog a (p ++ [e]) :=
  head_of_notMem h

end Head

end TcpLayerTopRowSynUnacked

#print axioms TcpLayerTopRowSynUnacked.unseen_of_not_four
#print axioms TcpLayerTopRowSynUnacked.unseen_of_probe_false
#print axioms TcpLayerTopRowSynUnacked.unseen_of_iss_lt_una
#print axioms TcpLayerTopRowSynUnacked.unseen_of_step
#print axioms TcpLayerTopRowSynUnacked.unseen_of_same
#print axioms TcpLayerTopRowSynUnacked.unseen_of_mark
#print axioms TcpLayerTopRowSynUnacked.head_of_notMem
#print axioms TcpLayerTopRowSynUnacked.owedHead_of_log
#print axioms TcpLayerTopRowSynUnacked.head_snoc_quiet
#print axioms TcpLayerTopRowSynUnacked.head_snoc_closed
#print axioms TcpLayerTopRowSynUnacked.head_snoc_received_flush
#print axioms TcpLayerTopRowSynUnacked.head_snoc_of_owed
#print axioms TcpLayerTopRowSynUnacked.head_snoc_sent
#print axioms TcpLayerTopRowSynUnacked.head_of_notMem_snoc
