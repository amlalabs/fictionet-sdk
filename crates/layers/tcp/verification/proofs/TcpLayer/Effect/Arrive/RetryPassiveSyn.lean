import FictionetLayerTcp.Groups.arrive_Conn_retry_passive_syn
import FictionetLayerTcp.Groups.conn_R1_RETRANSMISSIONS
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.EcnOff
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Alive.Rearmed
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Lemmas.Row.StateRead

/-! The passive duplicate SYN read and its effect on the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the segment has both flags of an ECN-setup SYN (RFC 3168 section 6.1.1). -/
def ecnSetupPair (seg : arrive.Seg) : Bool :=
  ((seg.flags &&& arrive.ECE) != 0#u8) && ((seg.flags &&& arrive.CWR) != 0#u8)

/-- The two flags as bits of the flags octet. -/
theorem ecnSetupPair_bits (seg : arrive.Seg) :
    ecnSetupPair seg = (seg.flags.val.testBit 6 && seg.flags.val.testBit 7) := by
  unfold ecnSetupPair
  rw [TcpLayerHas.and_bit_ne_zero _ _ 6 (by simp [arrive.ECE_eq]),
    TcpLayerHas.and_bit_ne_zero _ _ 7 (by simp [arrive.CWR_eq])]

/-- What the peer's repeated SYN says about ECN: with both flags the row stays, without them ECN
goes off and the cold mask is computed again (RFC 3168 section 6.1.1.1). -/
def repeatedSynEcn (row : conn.Conn B E) (seg : arrive.Seg) : Result (conn.Conn B E) :=
  if ecnSetupPair seg then ok row else conn.Conn.refresh_cold_mask iR iM eR eM (ecnOffIf true row)

/-- The repeated SYN changes the ECN fields and the cold mask, no other. -/
theorem repeatedSynEcn_eq (row : conn.Conn B E) (seg : arrive.Seg) :
    ∃ mask, repeatedSynEcn iR iM eR eM row seg =
      ok { ecnOffIf (!ecnSetupPair seg) row with incarnation.cold_mask := mask } := by
  unfold repeatedSynEcn
  cases ecnSetupPair seg with
  | true => exact ⟨row.incarnation.cold_mask, rfl⟩
  | false => exact TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (ecnOffIf true row)

/-- The row a repeated SYN leaves. -/
theorem repeatedSynEcn_row {row heard : conn.Conn B E} {seg : arrive.Seg}
    (ecn : repeatedSynEcn iR iM eR eM row seg = ok heard) :
    ∃ mask, heard = { ecnOffIf (!ecnSetupPair seg) row with incarnation.cold_mask := mask } := by
  obtain ⟨mask, left⟩ := repeatedSynEcn_eq iR iM eR eM row seg
  exact ⟨mask, Result.ok_injective (ecn.symm.trans left)⟩

/-- The passive retry's guards and the row left by the shared pacing step. -/
private theorem retry_passive_syn_eq (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      (if paws = false ∧ seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ∧
          lifted = row.incarnation.recv.irs ∧
          TcpLayerStateRead.synReceived row.incarnation.state = true then do
        let passive ← arrive.Conn.returns_to_listen iR iM eR eM row
        if passive then do
          let heard ← repeatedSynEcn iR iM eR eM row seg
          if unsent then ok (some arrive.Reply.None, heard)
          else
            let (paced, checked) ← conn.Conn.invalid_ack_paced iR iM eR eM heard 0#u64
            if paced then ok (some arrive.Reply.None, checked) else
              let next := rearmed { checked with
                owes := true, incarnation.send.next := checked.incarnation.send.iss }
              if next.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS then
                ok (some arrive.Reply.Advise, { next with incarnation.retrans.negative_advice_owed := true })
              else ok (some arrive.Reply.None, next)
        else ok ((none : Option arrive.Reply), row)
      else ok ((none : Option arrive.Reply), row)) := by
  unfold arrive.Conn.retry_passive_syn repeatedSynEcn ecnSetupPair
  cases paws with
  | true => simp
  | false =>
    by_cases flags : seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN
    · by_cases atIrs : lifted = row.incarnation.recv.irs
      · cases state : row.incarnation.state <;>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, flags, atIrs,
            TcpLayerStateRead.synReceived, uncurry_apply_pair, true_and, TcpLayerIdleOn.idle_on_eq,
            rearm_eq, TcpLayerHas.has_eq, ecn_off_eq] <;> rw [TcpLayerStateRead.with_state state]
      · simp [lift, flags, atIrs]
    · simp [lift, flags]

/-- The native row committed by an unpaced duplicate SYN after the first SYN,ACK, its idle
timer armed again: the user timeout reads whether the resend is left. Past R1 the
SYN,ACK it sends again owes negative advice, as a retransmission timeout does (RFC 9293
section 3.8.3 (b)). -/
def passiveSynRetryRow (row : conn.Conn B E) : conn.Conn B E :=
  { rearmed { row with
      owes := true
      incarnation.recv_cold.invalid_ack_at := row.now
      incarnation.send.next := row.incarnation.send.iss } with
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

/-- The native retry declines the packet (no reply), or takes what it says about ECN
(`heard`) and then keeps that row or rewinds its send cursor; a taken retry answers with the
arrival's reply. -/
inductive RetryPassiveSynRun (row : conn.Conn B E) (seg : arrive.Seg) (lifted : U64) (paws : Bool) :
    Bool → Option arrive.Reply × conn.Conn B E → Prop
  | declined {unsent} (miss : ¬ PassiveSynRetryGuard iR iM eR eM row seg lifted paws) :
      RetryPassiveSynRun row seg lifted paws unsent (none, row)
  | unsent {heard} (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws)
      (ecn : repeatedSynEcn iR iM eR eM row seg = ok heard) :
      RetryPassiveSynRun row seg lifted paws true (some .None, heard)
  | paced {heard} (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws)
      (ecn : repeatedSynEcn iR iM eR eM row seg = ok heard)
      (interval : invalidAckWithinPace row = true) :
      RetryPassiveSynRun row seg lifted paws false (some .None, heard)
  | rewound {heard} (matched : PassiveSynRetryGuard iR iM eR eM row seg lifted paws)
      (ecn : repeatedSynEcn iR iM eR eM row seg = ok heard)
      (interval : invalidAckWithinPace row = false) :
      RetryPassiveSynRun row seg lifted paws false
        (some (passiveSynRetryReply row), passiveSynRetryRow heard)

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
      obtain ⟨heard, ecn, pace, resent⟩ : ∃ heard, repeatedSynEcn iR iM eR eM row seg = ok heard ∧
          invalidAckWithinPace heard = invalidAckWithinPace row ∧
          heard.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions := by
        obtain ⟨mask, ecn⟩ := repeatedSynEcn_eq iR iM eR eM row seg
        exact ⟨_, ecn, rfl, rfl⟩
      simp only [↓reduceIte, ecn, bind_ok]
      cases unsent with
      | true => exact ⟨_, rfl, .unsent matched ecn⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, invalid_ack_paced_eq, bind_ok]
        cases interval : invalidAckWithinPace row with
        | true =>
          rw [invalidAckPacedRow_zero_paced _ (pace.trans interval)]
          exact ⟨_, rfl, .paced matched ecn interval⟩
        | false =>
          rw [invalidAckPacedRow_zero_unpaced _ (pace.trans interval)]
          refine ⟨_, ?_, .rewound matched ecn interval⟩
          unfold passiveSynRetryRow passiveSynRetryReply
          rw [← resent]
          by_cases h : heard.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS
          · rw [ite_eq_left h, ite_eq_left h]
            exact ite_eq_left h
          · rw [ite_eq_right h, ite_eq_right h]
            exact ite_eq_right h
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
  | unsent matched _ | paced matched _ _ | rewound matched _ _ => exact matched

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
    repeatedSynEcn iR iM eR eM row seg = ok out := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run with
  | unsent _ ecn => exact ecn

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
    ∃ heard, repeatedSynEcn iR iM eR eM row seg = ok heard ∧
      out = if invalidAckWithinPace row then heard else passiveSynRetryRow heard := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run with
  | paced _ ecn interval | rewound _ ecn interval => exact ⟨_, ecn, by simp [interval]⟩

/-- After the first SYN,ACK the retry's reply: none when paced, else `passiveSynRetryReply`. -/
theorem retry_passive_syn_sent_reply {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws false = ok (some reply, out)) :
    reply = if invalidAckWithinPace row then .None else passiveSynRetryReply row := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run with
  | paced _ _ interval | rewound _ _ interval => simp [interval]

theorem retry_passive_syn_declined {row out : conn.Conn B E} {seg : arrive.Seg} {lifted : U64}
    {paws unsent : Bool}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (none, out)) : out = row := by
  cases (retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp run
  rfl

end TcpEffect
