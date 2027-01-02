import TcpLayer.Lemmas.Late.Answered
import TcpLayer.Lemmas.Stream.R1.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Count
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Sack.FirstAtUna
import TcpLayer.Inv.TopInv.ResendKept
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.Plan.FirstAgain
import TcpLayer.Lemmas.Timers.SentEmpty
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.TsSynAckPrefix

/-! # A segment sent answers the expiry that waits, or leaves SND.NXT at SND.UNA

After an expiry SND.NXT is back at SND.UNA (`Rewound`). The next segment that takes sequence space starts there, so it is
"the segment at the front of the retransmission queue" (RFC 9293 3.10.8). An acknowledgment alone leaves
the row gone back (`rewound_of_ack`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRowRecoveryKarnOnce (new_outstanding peerFree)
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (SentCorePreserved)
open TcpLayerTopTimersRowEmitResidual (TsSent)

set_option autoImplicit false

namespace TcpLayerLetGo

variable {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {built : output.Built} {len : Usize} {end1 : U64}

/-- With SND.NXT back at SND.UNA, a segment that takes sequence space starts at SND.UNA. -/
theorem starts_at_una (ready : PreparedRowReady bR bM eR eM row built len) (recovery : RowRecovery row inc)
    {lw : PoolProofs.Lawful eR eM} (board : TcpLayerSackInv.SackBoardInv lw row) (back : Rewound row)
    (takes : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    built.plan.seq = row.send.una := by
  obtain ⟨source, same, -, plan⟩ := ready.plan_source takes
  have send : source.incarnation.send = row.incarnation.send := by rw [← same]
  have resend : source.incarnation.resend = row.incarnation.resend := by rw [← same]
  rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ source built.plan
      (fun _ => by rw [send]; exact ready.iss_una) (fun _ => by rw [send]; exact ready.iss_next)
      (fun _ _ => by rw [send]; exact (congrArg UScalar.val back.next).ge) (fun _ => by rw [send]; exact ready.next_max)
      (fun _ => by rw [send]; exact ready.una_max) plan takes with
    next | ⟨-, planned⟩ | ⟨lost, -⟩ | ⟨-, running, retry⟩
  · rw [next, send]; exact back.next
  · have rxt := back.rxt
    rw [← same] at board rxt
    exact (TcpLayerSackRecovery.plan_first_at_una (row := source) planned board (by rw [send]; exact ready.una_max)
      rxt).trans (congrArg (·.una) send)
  · exact absurd ((recovery.fast_gate ready.live).2.2.2
      (recovery.lost_owed ready.live back.out (resend.symm.trans lost))).1 fun same =>
        back.out.ne (congrArg UScalar.val (back.next.symm.trans same))
  · obtain ⟨from_, below, _⟩ := (⟨congrArg (·.flight) same, send, congrArg (·.incarnation.agreed) same,
      congrArg (·.incarnation.congestion.recover) same, running, retry⟩ :
        TcpLayerPathRetry.PlanSource bR bM eR eM row source built.plan).span
    rw [back.next] at below
    omega

/-- An acknowledgment alone leaves the row gone back: SND.NXT and SND.MAX stay, no octet counts for Timestamps, and the
octet owed into a closed window is still owed. -/
theorem rewound_of_ack {lwE : PoolProofs.Lawful eR eM} {now : U64} (back : Rewound row)
    (ready : PreparedRowReady bR bM eR eM row built len) (recovery : RowRecovery row inc)
    (board : TcpLayerSackInv.SackBoardInv lwE row)
    (syn : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (waiting : row.state = .TimeWait → row.send.una = row.send.max) (mss : 0 < row.agreed.send_mss.val)
    (run : output.Conn.sent bR bM eR eM row built now = ok row') (core : SentCorePreserved row row')
    (stamps : TsSent built.plan now row row') (cursor : SentCursor row built.plan row' end1)
    (empty : end1 = built.plan.seq) : Rewound row' := by
  have none_ := not_or.mp fun takes => cursor.end_ne.mpr takes empty
  have text : built.plan.text = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos none_.1)
  have unmoved : row'.incarnation.send.next.val = row.incarnation.send.next.val :=
    congrArg UScalar.val (cursor.next_sent.stays empty)
  have rxt : row'.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt :=
    ((TcpLayerTopTimersBurstSent.sent_rxt_frame bR bM eR eM now row row' built run).resolve_right
      fun resent => resent.2.2.1 text).1
  refine ⟨UScalar.eq_of_val_eq ?_, ?_, ?_, ?_, fun acked closed => ?_⟩
  · change row'.incarnation.send.next.val = row'.incarnation.send.una.val
    rw [unmoved, cursor.una]
    exact congrArg UScalar.val back.next
  · change row'.incarnation.send.una.val < row'.incarnation.send.max.val
    rw [cursor.una, cursor.max_val]
    exact back.out.trans_le (Nat.le_max_right _ _)
  · change row'.incarnation.send_cold.rxt.val ≤ row'.incarnation.send.una.val
    rw [rxt, cursor.una]
    exact back.rxt
  · change row'.incarnation.send_cold.ts_bytes_at.val < _
    rw [(stamps.2 (.inr text)).2, core.now_eq]
    exact back.stamps
  · replace acked : row.send.una ≠ row.send.iss := fun same =>
      acked (cursor.una.trans (same.trans core.send_iss_eq.symm))
    have kept : row'.retrans.retransmissions = row.retrans.retransmissions := by
      cases (TcpLayerTopTimersWaits.sent_empty run text (not_not.mp none_.2) ready.plan_facts.seq_le_max).1 with
      | probe waits => exact absurd (congrArg UScalar.val waits.2).symm back.out.ne
      | kept _ _ retrans => exact (congrArg conn.RetransLimits.retransmissions retrans).trans rfl
      | over _ _ retrans => exact (congrArg conn.RetransLimits.retransmissions retrans).trans rfl
    replace closed : row.send.window = 0#u64 ∨ row.retrans.retransmissions = 0#u8 :=
      closed.imp cursor.window.symm.trans kept.symm.trans
    rw [core.send_buffer_eq]
    refine or_iff_not_imp_right.mpr fun some_ => ?_
    have slow : row.incarnation.congestion.recovery ≠ .Fast := fun fast => by
      have := congrArg UScalar.val (((recovery.fast_gate ready.live).2.2.2 fast).1.symm.trans back.next)
      exact absurd back.out (by omega)
    have state : TcpEffect.resendWaitsState row.incarnation.state = true := by
      have live := ready.live
      have out := back.out
      cases state : row.incarnation.state <;> simp_all [TcpEffect.resendWaitsState, HasFourTuple]
    obtain ⟨flags, sequence, owed⟩ := TcpLayerTopTimersOfferRow.prepared_owed_ack_of_empty_with_flight bR bM eR eM lwE
      ready (congrArg UScalar.val back.next).ge back.out text (not_not.mp none_.2)
    have first := (back.probe acked closed).resolve_right some_
    exact TcpLayerTopTimersPlan.sent_ack_keeps_first bR bM eR eM ⟨back.next, back.out, slow, some_, mss, back.rxt⟩ board
      ready.max_lt run state first text flags sequence owed

/-- The millisecond counted for Timestamps is that of the send or the one counted before, and the retransmission timer
runs out after both. -/
theorem stampsBehind_of_sent {now : U64} (behind : StampsBehind row) (four : HasFourTuple row.state) (at_ : row.now = now)
    (core : SentCorePreserved row row') (stamps : TsSent built.plan now row row') (past : TimersPast now row') :
    StampsBehind row' := by
  have come : row'.send_cold.ts_bytes_at.val ≤ now.val := by
    have before := at_ ▸ behind.come four
    rcases stamps.at_ with same | same <;> rw [show row'.send_cold.ts_bytes_at = _ from same]
    exact before
  exact ⟨fun _ => by rw [core.now_eq, at_]; exact come, fun flight _ => come.trans_lt (past.retransmit (.inl flight))⟩

/-- A segment sent answers the expiry that waits, or was an acknowledgment and leaves the row gone back. -/
theorem answered_or_back_of_sent {net : Network} {cfg : LocalConfig} {x : Tx} {m : SendMore}
    (ready : PreparedRowReady bR bM eR eM row built len) (recovery : RowRecovery row inc)
    {lw : PoolProofs.Lawful eR eM} (board : TcpLayerSackInv.SackBoardInv lw row)
    (cursor : SentCursor row built.plan row' end1)
    (shape : ShapeOk (entries inc.log ++ [.sent x m]))
    (events : ∀ pe ∈ withPrefix (proj (entries inc.log ++ [.sent x m])), EventOk net cfg inc.agreed pe)
    (sync : row.send.iss.val < row.send.max.val → (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val ∧
      (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (sync' : row'.send.iss.val < row'.send.max.val →
      (sndState inc.agreed (proj (entries inc.log ++ [.sent x m]))).una = UInt32.ofNat row'.send.una.val)
    (iss : row'.send.iss = row.send.iss)
    (wireSeq : x.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (wireLen : x.seg.segLen + built.plan.seq.val = end1.val)
    (noReset : x.seg.header.flags.rst = false)
    (span : row.send.max.val - row.send.una.val < 4294967296)
    (before : RetransmittedOnExpiry inc.agreed (entries inc.log) ∨ Rewound row)
    (ack : Rewound row → end1 = built.plan.seq → Rewound row') :
    let after := Inc.appendOwn inc [.entry (.sent x m)]
    RetransmittedOnExpiry after.agreed (entries after.log) ∨ Rewound row' := by
  intro after
  have log : entries (Inc.appendOwn inc [.entry (.sent x m)]).log = entries inc.log ++ [.sent x m] :=
    appendOwn_entries _ _
  rw [log, show after.agreed = inc.agreed from TcpLayerTopFrame.appendOwn_agreed _ _]
  rcases before with answered | rewound
  · refine .inl (answered_append answered (by simp) fun y out => ?_)
    cases old : outstanding (sndState inc.agreed (proj (entries inc.log))) y with
    | true => exact .inl rfl
    | false =>
      rw [SendStream.proj_append] at out events
      have events' : ∀ pe ∈ withPrefix (proj (entries inc.log)), EventOk net cfg inc.agreed pe := fun pe member =>
        events pe (SendStream.withPrefix_append_mem member)
      obtain ⟨_, same, stream, again⟩ := new_outstanding inc.agreed net cfg _ (.sent x) y
        (events _ (TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid _ _ _)) (peerFree inc.agreed net cfg _ events') old out
      cases same
      exact .inr ⟨_, x, m, le_rfl, List.getElem?_concat_length, by rwa [List.take_left], again⟩
  have flight := rewound.out
  have sent : row.send.iss.val < row.send.max.val := ready.iss_una.trans_lt flight
  by_cases empty : end1 = built.plan.seq
  · exact .inr (ack rewound empty)
  have front := starts_at_una ready recovery board rewound (cursor.end_ne.mp empty)
  have long : 0 < x.seg.segLen := by
    have : end1.val ≠ built.plan.seq.val := fun same => empty (UScalar.eq_of_val_eq same)
    have := cursor.end_val
    omega
  refine .inl (answered_of_resend shape events (k := (entries inc.log).length) List.getElem?_concat_length ?_ ?_ ?_)
  · rw [List.take_left]
    exact TcpLayerTopTimersRowEmitResidual.streamSend_of_span (sync sent).1 (sync sent).2 flight.le span noReset wireSeq
      (front ▸ flight.le) (fun _ => front ▸ le_rfl) long
  · rw [sync' (by rw [iss]; exact sent.trans_le (by
      change _ ≤ row'.incarnation.send.max.val; rw [cursor.max_val]; exact Nat.le_max_right _ _))]
    unfold occupies
    rw [wireSeq, front, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq]
    rw [show row'.send.una = row.send.una from cursor.una]
    simpa using long
  · intro i t expired
    have inside := (List.getElem?_eq_some_iff.mp expired).1
    rw [List.length_append, List.length_singleton] at inside
    refine lt_of_le_of_ne (by omega) fun last => ?_
    rw [last, List.getElem?_concat_length] at expired
    cases expired

end TcpLayerLetGo
