import FictionetLayerTcp.Groups.conn_R1_RETRANSMISSIONS
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Lemmas.Row.StateRead

/-! The passive duplicate SYN read and its effect on the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The passive retry's guards and the row left by the shared pacing step. -/
private theorem retry_passive_syn_eq (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      (if paws = false ∧ seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ∧
          lifted = row.incarnation.recv.irs ∧
          TcpLayerStateRead.synReceived row.incarnation.state = true then do
        let passive ← arrive.Conn.returns_to_listen iR iM eR eM row
        if passive then
          if unsent then ok (some arrive.Reply.None, row)
          else
            let (paced, checked) ← conn.Conn.invalid_ack_paced iR iM eR eM row 0#u64
            if paced then ok (some arrive.Reply.None, checked) else
              if checked.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS then
                ok (some arrive.Reply.Advise, { checked with
                    owes := true
                    incarnation.send.next := checked.incarnation.send.iss
                    incarnation.retrans.negative_advice_owed := true })
              else ok (some arrive.Reply.None,
                { checked with owes := true, incarnation.send.next := checked.incarnation.send.iss })
        else ok ((none : Option arrive.Reply), row)
      else ok ((none : Option arrive.Reply), row)) := by
  unfold arrive.Conn.retry_passive_syn
  cases paws with
  | true => simp
  | false =>
    by_cases flags : seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN
    · by_cases atIrs : lifted = row.incarnation.recv.irs
      · cases state : row.incarnation.state <;>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, flags, atIrs,
            TcpLayerStateRead.synReceived, uncurry_apply_pair, true_and] <;> rw [TcpLayerStateRead.with_state state]
      · simp [lift, flags, atIrs]
    · simp [lift, flags]

/-- The native row committed by an unpaced duplicate SYN after the first SYN,ACK. Past R1 the
SYN,ACK it sends again owes negative advice, as a retransmission timeout does (RFC 9293
section 3.8.3 (b)). -/
def passiveSynRetryRow (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    owes := true
    incarnation.recv_cold.invalid_ack_at := row.now
    incarnation.send.next := row.incarnation.send.iss
    incarnation.retrans.negative_advice_owed :=
      if row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS then true
      else row.incarnation.retrans.negative_advice_owed }

/-- The reply of an unpaced duplicate SYN after the first SYN,ACK: past R1 the SYN,ACK it sends
again owes negative advice, which the arrival hands to the host (`Advise`). -/
def passiveSynRetryReply (row : conn.Conn B E) : arrive.Reply :=
  if row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS then .Advise else .None

/-- The packet and native listener checks that accept a passive retransmission. -/
structure PassiveSynRetryGuard (row : conn.Conn B E) (seg : arrive.Seg) (lifted : U64) (paws : Bool) : Prop where
  clear : paws = false
  flags : seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN
  atIrs : lifted = row.incarnation.recv.irs
  state : row.incarnation.state = .SynReceived
  listener : arrive.Conn.returns_to_listen iR iM eR eM row = ok true

/-- The native retry declines the packet (no reply), retains its row, or rewinds its send
cursor; a taken retry answers with the arrival's reply. -/
inductive RetryPassiveSynRun (row : conn.Conn B E) (seg : arrive.Seg) (lifted : U64) (paws : Bool) :
    Bool → Option arrive.Reply × conn.Conn B E → Prop
  | declined {unsent} (miss : ¬ PassiveSynRetryGuard iR iM eR eM row seg lifted paws) :
      RetryPassiveSynRun row seg lifted paws unsent (none, row)
  | unsent (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws) :
      RetryPassiveSynRun row seg lifted paws true (some .None, row)
  | paced (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws)
      (interval : invalidAckWithinPace row = true) :
      RetryPassiveSynRun row seg lifted paws false (some .None, row)
  | rewound (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws)
      (interval : invalidAckWithinPace row = false) :
      RetryPassiveSynRun row seg lifted paws false
        (some (passiveSynRetryReply row), passiveSynRetryRow row)

private theorem RetryPassiveSynRun.det {row : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws unsent : Bool} {left right : Option arrive.Reply × conn.Conn B E}
    (first : RetryPassiveSynRun iR iM eR eM row seg lifted paws unsent left)
    (second : RetryPassiveSynRun iR iM eR eM row seg lifted paws unsent right) : left = right := by
  cases first <;> cases second <;> first | rfl | contradiction | simp_all

private theorem retry_passive_syn_run (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) :
    ∃ out, arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok out ∧
      RetryPassiveSynRun iR iM eR eM row seg lifted paws unsent out := by
  rw [retry_passive_syn_eq]
  split
  · rename_i guards
    obtain ⟨clear, flags, atIrs, state⟩ := guards
    rw [TcpLayerReturnsToListen.returns_to_listen_eq, bind_ok]
    cases listener : TcpLayerReturnsToListen.returnsToListen row with
    | false =>
      refine ⟨(none, row), rfl, .declined fun matched => ?_⟩
      have called := matched.listener
      simp [TcpLayerReturnsToListen.returns_to_listen_eq, listener] at called
    | true =>
      have matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws :=
        ⟨clear, flags, atIrs, TcpLayerStateRead.synReceived_of state,
          by rw [TcpLayerReturnsToListen.returns_to_listen_eq, listener]⟩
      cases unsent with
      | true => exact ⟨(some .None, row), rfl, .unsent matched⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, invalid_ack_paced_eq, bind_ok]
        cases interval : invalidAckWithinPace row with
        | true =>
          rw [invalidAckPacedRow_zero_paced row interval]
          exact ⟨(some .None, row), rfl, .paced matched interval⟩
        | false =>
          rw [invalidAckPacedRow_zero_unpaced row interval]
          refine ⟨(some (passiveSynRetryReply row), passiveSynRetryRow row), ?_,
            .rewound matched interval⟩
          let X : conn.Conn B E := { row with incarnation.recv_cold.invalid_ack_at := row.now }
          refine Eq.trans (b := (if X.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS then
                  ok (some arrive.Reply.Advise, { X with
                    owes := true
                    incarnation.send.next := X.incarnation.send.iss
                    incarnation.retrans.negative_advice_owed := true })
                else ok (some arrive.Reply.None, { X with
                    owes := true
                    incarnation.send.next := X.incarnation.send.iss }))) rfl ?_
          by_cases h : row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS
          · have h' : X.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS := h
            rw [ite_eq_left_of_eq_true _ _ (eq_true h')]
            unfold passiveSynRetryRow passiveSynRetryReply
            rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
          · have h' : ¬ X.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS := h
            rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
            unfold passiveSynRetryRow passiveSynRetryReply
            rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
  · rename_i miss
    refine ⟨(none, row), rfl, .declined fun matched => ?_⟩
    exact miss ⟨matched.clear, matched.flags, matched.atIrs, by rw [matched.state]; rfl⟩

theorem retry_passive_syn_effect (row : conn.Conn B E) (seg : arrive.Seg) (lifted : U64)
    (paws unsent : Bool) (result : Option arrive.Reply × conn.Conn B E) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok result ↔
      RetryPassiveSynRun iR iM eR eM row seg lifted paws unsent result := by
  obtain ⟨out, call, observed⟩ := retry_passive_syn_run iR iM eR eM row seg lifted paws unsent
  rw [call, Result.ok.injEq]
  constructor
  · rintro rfl; exact observed
  · exact observed.det iR iM eR eM

theorem retry_passive_syn_total (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) :
    ∃ handled out, arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (handled, out) := by
  obtain ⟨⟨handled, out⟩, call, _⟩ := retry_passive_syn_run iR iM eR eM row seg lifted paws unsent
  exact ⟨handled, out, call⟩

theorem retry_passive_syn_of_other_state (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) (different : row.incarnation.state ≠ .SynReceived) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (none, row) :=
  (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mpr (.declined fun matched => different matched.state)

theorem retry_passive_syn_guard {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws unsent : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (some reply, out)) :
    PassiveSynRetryGuard iR iM eR eM row seg lifted paws := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run with
  | unsent matched | paced matched _ | rewound matched _ => exact matched

/-- A retried segment has SYN set. -/
theorem PassiveSynRetryGuard.readSyn {row : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws : Bool} (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws) :
    arrive.has seg.flags arrive.SYN = ok true := by
  have syn : seg.flags &&& arrive.SYN = arrive.SYN := by
    have both := congrArg (fun f => f &&& arrive.SYN) matched.flags
    apply UScalar.eq_of_val_eq
    have bits := congrArg UScalar.val both
    simpa only [UScalar.val_and, UScalar.val_or, Nat.land_assoc, arrive.SYN_eq, arrive.ACK_eq,
      show ((2#u8).val ||| (16#u8).val) &&& (2#u8).val = (2#u8).val from rfl,
      show (2#u8).val &&& (2#u8).val = (2#u8).val from rfl] using bits
  rw [TcpLayerHas.has_eq, syn, arrive.SYN_eq]
  rfl

/-- A retried segment has no ACK. -/
theorem PassiveSynRetryGuard.readNoAck {row : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws : Bool} (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws) :
    arrive.has seg.flags arrive.ACK = ok false := by
  have ack : seg.flags &&& arrive.ACK = 0#u8 := by
    have both := congrArg (fun f => f &&& arrive.ACK) matched.flags
    apply UScalar.eq_of_val_eq
    have bits := congrArg UScalar.val both
    simpa only [UScalar.val_and, UScalar.val_or, Nat.land_assoc, arrive.SYN_eq, arrive.ACK_eq,
      show ((2#u8).val ||| (16#u8).val) &&& (16#u8).val = (16#u8).val from rfl,
      show (2#u8).val &&& (16#u8).val = (0#u8).val from rfl] using bits
  rw [TcpLayerHas.has_eq, ack]
  rfl

/-- With ACK the retry declines the segment. -/
theorem retry_passive_syn_of_ack (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) (ack : arrive.has seg.flags arrive.ACK = ok true) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (none, row) :=
  (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mpr (.declined fun matched => by
    cases Result.ok_injective (ack.symm.trans matched.readNoAck))

/-- Without SYN the retry declines the segment. -/
theorem retry_passive_syn_of_no_syn (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) (noSyn : arrive.has seg.flags arrive.SYN = ok false) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (none, row) :=
  (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mpr (.declined fun matched => by
    cases Result.ok_injective (noSyn.symm.trans matched.readSyn))

theorem retry_passive_syn_unsent {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64} {paws : Bool}
    {reply : arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws true = ok (some reply, out)) :
    out = row := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run
  rfl

/-- Before the first SYN,ACK the retry answers with no reply. -/
theorem retry_passive_syn_unsent_reply {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws true = ok (some reply, out)) :
    reply = .None := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run
  rfl

theorem retry_passive_syn_sent {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64} {paws : Bool}
    {reply : arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws false = ok (some reply, out)) :
    out = if invalidAckWithinPace row then row else passiveSynRetryRow row := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run with
  | paced _ interval | rewound _ interval => simp [interval]

/-- After the first SYN,ACK the retry's reply: none when paced, else `passiveSynRetryReply`. -/
theorem retry_passive_syn_sent_reply {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws false = ok (some reply, out)) :
    reply = if invalidAckWithinPace row then .None else passiveSynRetryReply row := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run with
  | paced _ interval | rewound _ interval => simp [interval]

theorem retry_passive_syn_declined {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws unsent : Bool}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (none, out)) : out = row := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run
  rfl

end TcpEffect
