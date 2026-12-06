import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.FastGate
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopRowRecovery (RowRecovery)
set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-! # TcpLayerTopRowEmitRecordsRecovery: `RowRecovery` of the changed row across a row emit

Every clause of `RowRecovery` after `Layer.emit`, from the old row's clauses and the facts of the
emit (`EmitRecCtx`): the `emit_*` theorems of `RecoveryA`, `RecoveryB`, `RecoveryB2`,
`RecoveryC` and `RecoveryOrigin`. -/

/-- The flight after the emit is within the window bound (the changed row's slot invariant). -/
theorem emit_flight_after (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hf' : HasFourTuple row'.state) :
    row'.incarnation.send.max.val - row'.incarnation.send.una.val ≤ 1073741826 := by
  have hrm' := C.hrm'
  have hb := C.hbase
  have htx := C.htx
  have hmore := C.hmore
  subst htx hmore
  have cr := (hb.post_slot hrm').1
  have w_ft := cr.slot_wf.connected
  exact (span_of_room (w_ft hf').send_room)

/-- `plan_lost` answers a segment with text (`output.rs`: with no octet to send it answers
none). -/
theorem plan_lost_text_pos {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : 0 < pl.text.val := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨edge, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨⟨hs, he⟩, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases TcpLayerScoreboard.ok_inj h
  · obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨text, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    split at h
    · cases TcpLayerScoreboard.ok_inj h
    · rename_i cond
      obtain ⟨p, hp, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain rfl : p = pl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
      obtain ⟨-, htxt⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text p hp
      rw [htxt]
      by_contra zero
      apply cond
      have t0 : text = 0#u64 := UScalar.eq_of_val_eq (by
        have : (0#u64).val = 0 := rfl
        omega)
      simp [t0]

/-- `RowRecovery.lost_owed` across the emit. -/
theorem emit_lost_owed (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) : TcpLayerTopRowRecovery.LostFast row' := by
  intro _ lt l
  change row'.incarnation.resend = .Lost at l
  have hcur := C.hcur
  obtain ⟨hres, hcase⟩ := hcur.resend_kept (by rw [l]; intro c; cases c)
  change row'.incarnation.congestion.recovery = .Fast
  rw [hcur.recovery]
  have l0 : row.incarnation.resend = .Lost := by rw [← hres, l]
  refine h.lost_owed C.hfour ?_ l0
  have una := congrArg UScalar.val hcur.una
  have mx := hcur.max_val
  have ev := hcur.end_val
  have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := C.ready.plan_facts.seq_le_max
  change row'.incarnation.send.una.val < row'.incarnation.send.max.val at lt
  change row.incarnation.send.una.val < row.incarnation.send.max.val
  rcases hcase with ⟨hfl, ht⟩ | ⟨-, -, hlt, ht⟩
  · -- an empty ACK occupies nothing: SND.MAX kept
    rw [hfl, ht] at ev
    have z : end1.val = s'.built.plan.seq.val := by
      rw [ev]; rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; simp
    omega
  · -- a lost segment resent: from at or past SND.UNA, below SND.MAX
    have tpos : 0 < s'.built.plan.text.val := by
      rcases Nat.eq_zero_or_pos s'.built.plan.text.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by rw [z]; rfl)) ht
      · exact p
    have := (C.hspan tpos).1
    omega

section IwNative

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix_karn
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `Conn::sent` and the `COLD_IW` bit

As `sent_limBit` (`TcpLayerTopRowEmitRecordsFastGate`), for the initial window's bit: `sent_cold`
only counts under it, and `refresh_cold_mask` keeps it. -/

/-- The `COLD_IW` bit of a row's cold mask. -/
abbrev iwBit {B E : Type} (x : conn.Conn B E) : Nat := x.cold_mask.val &&& conn.COLD_IW.val

/-- `refresh_cold_mask` keeps the `COLD_IW` bit and every other field. -/
theorem refresh_iw (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ∃ m : U8, d = { x with incarnation.cold_mask := m } ∧ iwBit d = iwBit x := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x m h
  refine ⟨m, rfl, ?_⟩
  have kv := congrArg UScalar.val kept
  rw [UScalar.val_and, UScalar.val_and] at kv
  have eight : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_IW.val = conn.COLD_IW.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
  change m.val &&& conn.COLD_IW.val = x.incarnation.cold_mask.val &&& conn.COLD_IW.val
  rw [← eight, ← Nat.and_assoc, ← Nat.and_assoc, kv]
/-- The cold tail of `Conn::sent_cold` keeps the `COLD_IW` bit (`refresh_cold_mask` keeps
it). -/
private theorem coldTail_iw (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    iwBit row' = iwBit row := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have k1 : iwBit self1 = iwBit row := by
    split at h1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at h1
      obtain rfl := ok_inj h1
      split
      · rfl
      · dsimp only
        split <;> rfl
    · obtain rfl := ok_inj h1; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : iwBit self2 = iwBit self1 := by
    split at h2
    · obtain ⟨_, _, hb⟩ := refresh_iw iR iM eR eM _ _ h2
      exact hb
    · obtain rfl := ok_inj h2; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have k5 : iwBit row' = iwBit self2 := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  rw [k5, k2, k1]

/-- `Conn::sent_cold` keeps the `COLD_IW` bit. -/
private theorem sentCold_iw (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    iwBit row' = iwBit row := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · have k := coldTail_iw iR iM eR eM _ _ _ _ _ _ h
      exact k
  · have k := coldTail_iw iR iM eR eM _ _ _ _ _ _ h
    exact k

/-- The retry block of `Conn::sent` keeps the `COLD_IW` bit. -/
private theorem tup_iw (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    iwBit (tupToConn tup) = iwBit self5 := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have htup2_c : iwBit (tupToConn tup2) = iwBit self5 := by as_aux_lemma =>
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        split at hs6_t
        · have k := sentCold_iw iR iM eR eM _ _ _ _ _ _ hs6_t
          exact k
        · obtain rfl := ok_inj hs6_t; rfl
      · obtain rfl := ok_inj htup2; rfl
    have hcold : (tupToConn tup).incarnation.cold_mask =
        (tupToConn tup2).incarnation.cold_mask := by as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
    exact (congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) hcold).trans htup2_c
  · obtain rfl := ok_inj run
    rfl

/-- The steps of `Conn::sent` after the retry block keep the `COLD_IW` bit. -/
private theorem after_tuple_iw (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    iwBit sent = iwBit before := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : iwBit coldRow = iwBit before := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact sentCold_iw iR iM eR eM _ _ _ _ _ _ coldRun
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.cold_mask = coldRow.incarnation.cold_mask := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentMask : sent.incarnation.cold_mask = coldRow.incarnation.cold_mask := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  exact (congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) sentMask).trans coldKept

/-- **`Conn::sent` keeps the `COLD_IW` bit.** -/
theorem sent_iwBit (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    iwBit sent = iwBit old := by
  apply sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder _cold1 _karn _keep
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have T := tup_iw iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple
    tupleRun
  have A := after_tuple_iw iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  exact A.trans (T.trans (congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) mask5))

end IwNative

/-! ## The Limited Transmit credit across the emit (`LtCredit`) -/

/-- A send without SYN keeps the log's Limited Transmit verdict: no arrival, no timeout, and our
SYNs kept. -/
theorem limitedTransmitAllowed_snoc_sent {a : Agreed} {tr : List (Entry Msg)} {x : Tx}
    {m : SendMore} (hs : x.seg.isSyn = false) (h : limitedTransmitAllowed a tr = true) :
    limitedTransmitAllowed a (tr ++ [.sent x m]) = true := by
  have hr : inRecovery a (tr ++ [.sent x m]) = inRecovery a tr := by
    unfold inRecovery
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  have hd : dupAcks a (tr ++ [.sent x m]) = dupAcks a tr :=
    TcpLayerTopRowRecovery.dupAcks_snoc_nonrx a tr _ (fun _ _ e => by cases e) (fun _ e => by cases e)
  have hsa : sackAgreed (proj (tr ++ [.sent x m])) = sackAgreed (proj tr) := by
    rw [TcpLayerTopRowRecovery.proj_snoc_sent]
    unfold sackAgreed
    rw [TcpLayerTopInv.ourSyns_snoc_sent_keep _ _ hs, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
  have hn := TcpLayerTopRowRecovery.newSackInfo_snoc_not_received a tr (.sent x m)
    (fun _ _ e => by cases e)
  unfold limitedTransmitAllowed at h ⊢
  simp only at h ⊢
  rw [hr, hd, hsa, hn]; exact h

/-- Established after the emit: our SYN is acknowledged on the row (`snd_sync`). -/
theorem emit_iss_lt_una (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hest : established inc.agreed inc.proto = true) :
    row.send.iss.val < row.send.una.val := by
  have four := C.hfour
  have hrm := C.hrm0
  have issNext : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
  have nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := C.ready.next_max
  have hissMax : row.send.iss.val < row.send.max.val := by
    by_contra hle
    have hmi : row.send.max.val = row.send.iss.val := by
      change row.incarnation.send.max.val = row.incarnation.send.iss.val
      change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hle
      omega
    have hnil := (hrm.unsent_syn_no_syns four hmi).1
    have hf := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto hnil
    unfold established at hest
    rw [hf] at hest
    simp at hest
  obtain ⟨_, _, _, hsynAcked, _⟩ := hrm.snd_sync four hissMax
  unfold established at hest
  rw [hsynAcked] at hest
  exact (by simpa using hest : _ ∧ _).2

/-- Established before the emit: the segment is no SYN (a SYN goes only at SND.NXT = ISS). -/
theorem emit_not_syn (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hest : established inc.agreed inc.proto = true) : tx.seg.isSyn = false := by
  have hiu := emit_iss_lt_una C hest
  have hflags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s'.built.plan := C.hplan.1
  have unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := by
    have h := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
    exact h
  have htx := C.htx
  subst htx
  show seg.header.flags.syn = false
  rw [C.hsyn]
  cases hb : s'.built.plan.flags.val.testBit 1 with
  | false => rfl
  | true =>
    exfalso
    have hn : row.incarnation.send.next = row.incarnation.send.iss := by
      rcases hflags.syn_only_at_unacked hb with e | e
      · exact hflags.synSent_next_iss e
      · exact e
    have hv := congrArg UScalar.val hn
    change row.incarnation.send.iss.val < row.incarnation.send.una.val at hiu
    omega

/-- **`RowRecovery.lt_credit` across the emit**: the credit never rises (`sent_credit`), and the
log's verdict is kept by a send without SYN. -/
theorem emit_lt_credit (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TcpLayerTopRowIwCount.LtCredit row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ t e c
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  change established inc.agreed (proj (entries (Inc.appendOwn inc
    [.entry (.sent tx more)]).log)) = true at e
  rw [hent, TcpLayerTopRowRecovery.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.established_snoc_sent] at e
  have hcred := sent_credit _ _ _ _ s'.clock row row' s'.built C.hsent
  have c0 : row.send_cold.limited_credit ≠ 0#u8 := by
    intro z
    apply c
    apply UScalar.eq_of_val_eq
    have h1 : row'.incarnation.send_cold.limited_credit.val ≤
        row.incarnation.send_cold.limited_credit.val := hcred.1
    have h2 : row.incarnation.send_cold.limited_credit.val = 0 := by
      change row.send_cold.limited_credit.val = 0; rw [z]; rfl
    change row'.incarnation.send_cold.limited_credit.val = (0#u8 : U8).val
    have : (0#u8 : U8).val = 0 := rfl
    omega
  have ntw0 : row.state ≠ .TimeWait := fun htw0 => t (by
    change row'.incarnation.state = .TimeWait
    rcases C.hcore.state_step with e1 | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e1.trans htw0
    all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1))
  have old := h.lt_credit C.hfour ntw0 e c0
  rw [hag, hent]
  exact limitedTransmitAllowed_snoc_sent (emit_not_syn C e) old

/-! ## The initial window's count across the emit (`IwCount`) -/

private theorem u64_max_val_iw : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

theorem sat_add_one_val_iw (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min 18446744073709551615 (a.val + 1) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val_iw]
  rfl

/-- Count fresh stream octets from the part of the plan past SND.MAX. -/
theorem emit_new_octets_of_established
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (live : HasFourTuple row'.state) (est : established inc.agreed inc.proto = true) :
    newOctets inc.agreed inc.proto tx.seg =
      s'.built.plan.seq.val + s'.built.plan.text.val -
        max row.incarnation.send.max.val s'.built.plan.seq.val := by
  have acked := emit_iss_lt_una C est
  have start : textStart row = row.incarnation.send.una.val := by
    unfold textStart conn.Conn.send at *
    omega
  have flight := (emit_send_wf C).2.2.2.2
  have after := emit_flight_after C live
  rw [C.hcur.max_val] at after
  have una : row'.incarnation.send.una = row.incarnation.send.una := C.hcore.send_una_eq
  rw [una] at after
  have extent : s'.built.plan.seq.val + s'.built.plan.text.val ≤ end1.val := by
    rw [C.hcur.end_val]; split <;> split <;> omega
  obtain ⟨_, _, rstBit, _⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq C.hfour) C.hwr C.hencs
  have txSeg : tx.seg = seg := congrArg Tx.seg C.htx
  have noRst : tx.seg.header.flags.rst = false := by
    rw [txSeg, rstBit]
    exact C.hplan.1.no_rst
  apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore C.hfour C.hrm0 noRst
    (by rw [txSeg]; exact C.hseq) (by rw [txSeg]; exact C.hdlen)
  · intro syn
    rw [txSeg] at syn
    exact (C.hplan.1.syn_at_iss (C.hsyn.symm.trans syn)).2.1
  · intro positive
    rw [start]
    exact (C.hspan positive).1
  · intro _
    exact C.ready.plan_facts.seq_le_max
  · intro positive
    rw [start]
    exact (C.hspan positive).2.1
  · intro _
    change s'.built.plan.seq.val + s'.built.plan.text.val ≤
      row.incarnation.send.una.val + 2147483648
    omega
  · change row.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648
    change row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 at flight
    omega

end TcpLayerTopRowEmitRecords
