import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.NotSentOnceOfOutstanding
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants

/-! # TcpLayerTopTimersRowEmitResidual: `karn_sync` across a row emit

The native Karn marker across `Conn::sent` (`sent_karn`, `output.rs`; moved here from
`TcpLayerTopRowEmitRecordsRecoveryC`) and `RowMatchesInc.karn_sync` of the changed row
(RFC 6298 section 3). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Fld Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-! ## Native: the Karn marker across `Conn::sent` -/

section NativeK

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The retry-timer block of `sent` keeps the Karn marker. -/
private theorem tup_karn (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : TcpLayerTopTimersBurstSent.sentTupStep iR iM eR eM self5 plan end1 prev_max now tc =
      ok tup) :
    (TcpLayerTopTimersBurstSent.tupToConn tup).incarnation.karn = self5.incarnation.karn := by
  unfold TcpLayerTopTimersBurstSent.sentTupStep at run
  split at run
  · obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (TcpLayerTopTimersBurstSent.tupToConn t1).incarnation.karn =
        self5.incarnation.karn := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : self6.incarnation.karn = self5.incarnation.karn := by
          split at hs6
          · have F := TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            rw [F.1]
          · obtain rfl := ok_inj hs6; rfl
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        rfl
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x18, x19, x20, x21, x22, x23, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35,
      x36, x37, x37b, kr1, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53,
      x54, x55, x56, x57, x58, x59⟩
    change kr1 = self5.incarnation.karn at marker
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    change kr1 = self5.incarnation.karn
    exact marker
  · obtain rfl := ok_inj run
    rfl

/-- The tail of `sent` after the retry-timer block keeps the Karn marker. -/
private theorem after_tuple_karn (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : TcpLayerTopTimersBurstSent.sentAfterTuple iR iM eR eM before plan synFin prevMax
      endSeq now idle timerChanged = ok sent) :
    sent.incarnation.karn = before.incarnation.karn := by
  unfold TcpLayerTopTimersBurstSent.sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.karn = before.incarnation.karn := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · have F := TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM before coldRow plan
            prevMax endSeq now coldRun
          rw [F.1]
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
  have tailShape := TcpLayerTopTimersBurstSent.sent_tail_shape self6 self7 self8 sent tc2 more
    unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.karn = coldRow.incarnation.karn := by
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
  have sentK : sent.incarnation.karn = coldRow.incarnation.karn := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentK]
  exact coldKept

open Classical in
/-- **`Conn::sent` on the Karn marker** (`sent_karn`, `output.rs`): a send that occupies
sequence space with Timestamps off clears the marker below SND.MAX, starts it at the
segment's end from an idle marker, and otherwise keeps it. -/
theorem sent_karn_result (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    ∃ e1 : U64, e1.val = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1
          else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1
          else 0) ∧
      sent.incarnation.karn =
        if e1 ≠ built.plan.seq ∧ old.incarnation.agreed.stamps = .Off then
          if built.plan.seq.val < old.incarnation.send.max.val then
            { old.incarnation.karn with active := false }
          else if old.incarnation.karn.active = false then
            { seq := e1, sent_at := now, active := true }
          else old.incarnation.karn
        else old.incarnation.karn := by
  apply TcpLayerTopTimersBurstSent.sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState hend _endNe _next _max _acked _unacked tupleRun
    remainder _hs1cold hkarn _hs1cong
  refine ⟨end1, hend, ?_⟩
  rw [after_tuple_karn iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder,
    tup_karn iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple tupleRun,
    ← hkarn, shape5]

end NativeK

theorem finMask_testBit' (f : U8) :
    (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = f.val.testBit 0 := by
  have h1 : ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN).val =
      if f.val.testBit 0 then 1 else 0 := by
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
    have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
    have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
    rw [hs, hf]
    have : f.val &&& 3 &&& 1 = f.val &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      have h1b : (1 : Nat).testBit k = decide (k = 0) := by
        cases k with
        | zero => rfl
        | succ k =>
          have hlt : 1 < 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
            omega
          rw [Nat.testBit_lt_two_pow hlt]; simp
      have h30 : (3 : Nat).testBit 0 = true := rfl
      rw [h1b]; cases h : decide (k = 0) with
      | false => simp [h]
      | true => have hk : k = 0 := of_decide_eq_true h; subst hk; simp [h30]
    rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
    have h1p : (1 : Nat) = 2 ^ 0 := rfl
    rw [h1p, Nat.and_two_pow]; cases f.val.testBit 0 <;> simp
  cases hb : f.val.testBit 0 with
  | true =>
    rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1
    cases h1
  | false =>
    rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1

theorem u32_ofNat_mod (n : Nat) : (UInt32.ofNat n).toNat = n % 4294967296 := by
  simp [UInt32.toNat_ofNat']

theorem ofNat_sub_val (a b : Nat) (hab : b ≤ a) (h : a - b < 4294967296) :
    (UInt32.ofNat a - UInt32.ofNat b).toNat = a - b := by
  rw [TcpLayerTopRowRecoveryKarnOnce.u32_sub_val, u32_ofNat_mod, u32_ofNat_mod]
  omega

theorem ofNat_sub_far (a b : Nat) (hab : b < a) (h : a - b ≤ 1073741826) :
    4294967296 - 1073741826 ≤ (UInt32.ofNat b - UInt32.ofNat a).toNat := by
  rw [TcpLayerTopRowRecoveryKarnOnce.u32_sub_val, u32_ofNat_mod, u32_ofNat_mod]
  omega

theorem ofNat_ne_of_lt (a b : Nat) (h : a < b) (h2 : b - a < 4294967296) :
    UInt32.ofNat a ≠ UInt32.ofNat b := by
  intro e
  have := congrArg UInt32.toNat e
  rw [u32_ofNat_mod, u32_ofNat_mod] at this
  omega


end TcpLayerTopRowEmitRecords

namespace TcpLayerTopTimersRowEmitResidual

open TcpLayerTopRowEmitRecords (sent_karn_result finMask_testBit' ofNat_sub_val ofNat_ne_of_lt)
open TcpLayerTopTimersRowEmit (SentCorePreserved)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)

/-- An old send stays sent once across a send that occupies none of its positions still
outstanding at the old log's end. -/
theorem sentOnce_snoc_sent {a : Agreed} {tr : List (Entry Msg)} {i : Nat} {s x : Tx}
    {m : SendMore} (hi : i < tr.length) (h : sentOnce a tr i s)
    (hnew : ∀ y, occupies s.seg y = true → outstanding (sndState a (proj tr)) y = true →
      occupies x.seg y = false) :
    sentOnce a (tr ++ [.sent x m]) i s := by
  intro j hj hji z n hz hss y hocc hout
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j tr.length with hjl | hjg
  · rw [List.getElem?_append_left hjl] at hz
    rw [List.take_append_of_le_length (Nat.le_of_lt hjl)] at hss
    apply h j hjl hji z n hz hss y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    have := hout l hl1 (by omega)
    rwa [List.take_append_of_le_length hle] at this
  · have hjeq : j = tr.length := by omega
    subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hz
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hz
    obtain ⟨rfl, -⟩ := hz
    have ho := hout tr.length (by omega) (by omega)
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at ho
    exact hnew y hocc ho

theorem u32_ne_sub_one (x : UInt32) : (x == x - 1) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [TcpLayerTopRowRecoveryKarnOnce.u32_sub_val] at h2
  have := x.toNat_lt
  simp at h2
  omega

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`RowMatchesInc.karn_sync` across a row emit** (RFC 6298 section 3, `output.rs`
`sent_karn`). A send that occupies sequence space with Timestamps off clears the marker
below SND.MAX (then the send retransmits SND.UNA's flight, an event after every earlier send,
and is itself no once-sent sample), starts it on the send at SND.MAX from an idle marker
(the send occupies only positions not outstanding before it, so it is sent once), or keeps
it (the timed send stays sent once: the new send occupies nothing outstanding before it).
Any other send keeps the marker: with Timestamps on the marker is idle. -/
theorem emit_karn_sync {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64} {net : Network} {bs : Bytes}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hencs : Encodes net tx.seg bs) :
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)])
      .karn_sync := by
  have four : HasFourTuple row.state := ready.live
  obtain ⟨K1, K2, K3⟩ := hrm0.karn_sync four
  obtain ⟨e1, he1, hk⟩ := sent_karn_result _ _ _ _ s'.clock row row' s'.built hsent
  have hev := hcur.end_val
  have he : e1 = end1 := UScalar.eq_of_val_eq (by rw [he1, hev])
  subst he
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit' s'.built.plan.flags
  rw [hsyn_b, hfin_b] at hev
  have hseglen : tx.seg.segLen = e1.val - s'.built.plan.seq.val := by
    unfold Segment.segLen
    rw [hdlen, hsyn_bit, hfin_bit, hev]
    split_ifs <;> omega
  have hLe : tx.seg.segLen ≤ 65537 := TcpLayerTopRowRecoveryKarnOnce.segLen_le_of_encodes hencs
  have hwf := (hRows.slot_wf at_ row hslot).connected four
  have hflight : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
    (span_of_room hwf.send_room)
  have hunaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
  have hunaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hwf.una_le_next
  have hseqMax : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    ready.plan_facts.seq_le_max
  have hstampsEq : row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps := by
    rw [hcore.agreed_eq]
  have hmax' := hcur.max_val
  have huna' := hcur.una
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htk : (entries inc.log ++ [Entry.sent tx more]).take (entries inc.log).length =
      entries inc.log := by simp
  have hlast : (entries inc.log ++ [Entry.sent tx more])[(entries inc.log).length]? =
      some (.sent tx more) := by simp
  -- the positions of a send at SND.MAX were not outstanding before it
  have fresh : s'.built.plan.seq.val = row.incarnation.send.max.val → ∀ y,
      occupies tx.seg y = true →
      outstanding (sndState inc.agreed (proj (entries inc.log))) y = false := by
    intro hsm y hy
    change outstanding (sndState inc.agreed inc.proto) y = false
    by_cases hiss : row.send.iss.val < row.send.max.val
    · obtain ⟨hsi, hsu, hsn, -⟩ := hrm0.snd_sync four hiss
      cases hout : outstanding (sndState inc.agreed inc.proto) y
      · rfl
      · exfalso
        rw [TcpLayerTopRowRecoveryKarnOnce.outstanding_iff, hsu, hsn] at hout
        rw [TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseq, hsm] at hy
        have hlt := hout.2
        rw [TcpLayerTopRowRecoveryKarnOnce.u32_sub_val, TcpLayerTopRowRecoveryKarnOnce.u32_sub_val]
          at hlt
        rw [TcpLayerTopRowRecoveryKarnOnce.u32_sub_val] at hy
        have hy32 := y.toNat_lt
        simp only [UInt32.toNat_ofNat'] at hlt hy
        have l1 : row.send.una.val = row.incarnation.send.una.val := rfl
        have l2 : row.send.max.val = row.incarnation.send.max.val := rfl
        omega
    · have hmi : row.send.max.val = row.send.iss.val := by
        have := hwf.iss_le_una
        change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at this
        change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hiss
        change row.incarnation.send.max.val = row.incarnation.send.iss.val
        omega
      have hnil := (hrm0.unsent_syn_no_syns four hmi).1
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      simp [outstanding, hnone]
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  intro _
  rw [hent]
  by_cases hY : e1 ≠ s'.built.plan.seq ∧ row.incarnation.agreed.stamps = .Off
  · rw [ite_eq_left hY] at hk
    have hgt : s'.built.plan.seq.val < e1.val := by
      have hne : e1.val ≠ s'.built.plan.seq.val := fun e => hY.1 (UScalar.eq_of_val_eq e)
      omega
    have hpos : 0 < tx.seg.segLen := by omega
    by_cases hlt : s'.built.plan.seq.val < row.incarnation.send.max.val
    · -- below SND.MAX: the marker clears; the send retransmits
      rw [ite_eq_left hlt] at hk
      have hunaSeq : row.incarnation.send.una.val ≤ s'.built.plan.seq.val := by
        by_cases ht : 0 < s'.built.plan.text.val
        · exact (hspan ht).1
        · cases hb0 : s'.built.plan.flags.val.testBit 0
          · cases hb1 : s'.built.plan.flags.val.testBit 1
            · exfalso
              rw [hb0, hb1] at hev
              simp only [Bool.false_eq_true, ↓reduceIte] at hev
              omega
            · obtain ⟨hsi, -, -⟩ := hff.syn_at_iss hb1
              have hsv : s'.built.plan.seq.val = row.incarnation.send.iss.val := by rw [hsi]
              rcases hff.syn_only_at_unacked hb1 with hss | hni
              · have := (hRows.syn_una_iss_sync at_ row hslot four).1 (Or.inl hss)
                have hv : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
                  congrArg UScalar.val this
                omega
              · have hv := congrArg UScalar.val hni
                omega
          · exact (hfinOk hb0).2.2.1
      have hissMax : row.send.iss.val < row.send.max.val := by
        change row.incarnation.send.iss.val < row.incarnation.send.max.val
        have := hwf.iss_le_una
        change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at this
        omega
      obtain ⟨hsi, hsu, hsn, -⟩ := hrm0.snd_sync four hissMax
      have hout : outstanding (sndState inc.agreed (proj (entries inc.log)))
          (UInt32.ofNat s'.built.plan.seq.val) = true := by
        change outstanding (sndState inc.agreed inc.proto) _ = true
        rw [TcpLayerTopRowRecoveryKarnOnce.outstanding_iff, hsi, hsu, hsn]
        refine ⟨rfl, ?_⟩
        rw [ofNat_sub_val _ _ hunaSeq (by omega), ofNat_sub_val _ _ hunaMax (by omega)]
        omega
      have hocc' : occupies tx.seg (UInt32.ofNat s'.built.plan.seq.val) = true := by
        rw [TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseq]
        simp only [UInt32.sub_self, UInt32.toNat_zero]
        exact hpos
      have hka : keepAliveForm (sndState inc.agreed (proj (entries inc.log))) tx.seg = false := by
        change keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false
        have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
          rw [hsu, hsn]
          exact ofNat_ne_of_lt _ _
            (by change row.incarnation.send.una.val < row.incarnation.send.max.val; omega)
            (by change row.incarnation.send.max.val - row.incarnation.send.una.val < 4294967296
                omega)
        simp [keepAliveForm, hne]
      have hstream : streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := by
        unfold streamSend
        rw [hno_rst, hka]
        rfl
      obtain ⟨net0, -, -, het0⟩ :=
        (hR.1 (slotRecordId at_ row) hrm0.in_names).2.2.2.2.2.2.2.2 inc
          (by rw [hcs_nm]; simp)
      have hshape : ShapeOk (entries inc.log) := het0.1
      have hvalid := het0.2.2.2.2.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := hvalid
      refine ⟨fun act => ?_, fun _ _ i s n hi his hss hso y _ _ hyocc => ?_, fun act => ?_⟩
      · change row'.incarnation.karn.active = true at act
        rw [hk] at act; cases act
      · simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_ge i (entries inc.log).length with hil | hig
        · right
          have hret : retransmits inc.agreed
              (proj ((entries inc.log ++ [Entry.sent tx more]).take (entries inc.log).length))
              tx.seg (UInt32.ofNat s'.built.plan.seq.val) = true := by
            rw [htk]
            unfold retransmits
            rw [hstream, hocc', hout]
            rfl
          exact ⟨(entries inc.log).length, .sent tx more, hil, by simp, hlast, _, hret⟩
        · exfalso
          have hieq : i = (entries inc.log).length := by omega
          subst hieq
          rw [hlast] at his
          simp only [Option.some.injEq, Entry.sent.injEq] at his
          obtain ⟨rfl, rfl⟩ := his
          exact TcpLayerTopRowRecoveryKarnOnce.not_sentOnce_of_outstanding inc.agreed _ _
            (entries inc.log) tx more _ hshape hevok hout hocc' hso
      · change row'.incarnation.karn.active = true at act
        rw [hk] at act; cases act
    · rw [ite_eq_right hlt] at hk
      have hsm : s'.built.plan.seq.val = row.incarnation.send.max.val := by omega
      by_cases ha : row.incarnation.karn.active = false
      · -- an idle marker starts on this send
        rw [ite_eq_left ha] at hk
        have hstream : streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := by
          unfold streamSend
          rw [hno_rst]
          change (!false && !keepAliveForm (sndState inc.agreed inc.proto) tx.seg) = true
          by_cases hiss : row.send.iss.val < row.send.max.val
          · obtain ⟨_, _, hsn, -⟩ := hrm0.snd_sync four hiss
            have hq : (tx.seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1) = false := by
              rw [hsn, hseq, hsm]; exact u32_ne_sub_one _
            simp [keepAliveForm, hq]
          · have hmi : row.send.max.val = row.send.iss.val := by
              have := hwf.iss_le_una
              change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at this
              change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hiss
              change row.incarnation.send.max.val = row.incarnation.send.iss.val
              omega
            have hnil := (hrm0.unsent_syn_no_syns four hmi).1
            have hsa := TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto hnil
            simp [keepAliveForm, hsa]
        refine ⟨fun _ => ?_, fun _ ina => ?_, fun _ => ?_⟩
        · change row'.incarnation.send.una.val < row'.incarnation.karn.seq.val ∧
            row'.incarnation.karn.seq.val ≤ row'.incarnation.send.max.val ∧ _
          rw [hk, huna']
          refine ⟨by show row.incarnation.send.una.val < e1.val; omega,
            by rw [hmax']; exact le_max_left _ _, (entries inc.log).length, tx, more,
            by simp, hlast, by rw [hxt]; show s'.clock.val = row'.incarnation.karn.sent_at.val; rw [hk], by rw [htk]; exact hstream, ?_, ?_⟩
          · intro j hj hji z n hz hss y hocc hout
            have hjl : j < (entries inc.log).length := by
              simp only [List.length_append, List.length_singleton] at hj
              omega
            have ho := hout (entries inc.log).length (by omega) (by omega)
            rw [htk] at ho
            rw [fresh hsm y hocc] at ho
            cases ho
          · change occupies tx.seg (UInt32.ofNat (row'.incarnation.karn.seq.val - 1)) = true
            rw [hk, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseq]
            dsimp only
            rw [ofNat_sub_val _ _ (by omega) (by omega)]
            omega
        · change row'.incarnation.karn.active = false at ina
          rw [hk] at ina; cases ina
        · change row'.incarnation.agreed.stamps = .Off
          rw [hstampsEq]; exact hY.2
      · -- an active marker is kept
        rw [ite_eq_right ha] at hk
        have act0 : row.incarnation.karn.active = true := by
          cases h : row.incarnation.karn.active
          · exact absurd h ha
          · rfl
        refine ⟨fun _ => ?_, fun _ ina => ?_, fun _ => ?_⟩
        · obtain ⟨h1, h2, i, s, n, hi, his, hst, hss, hso, hocc⟩ := K1 act0
          have hkk : row'.karn = row.karn := hk
          change row'.incarnation.send.una.val < row'.karn.seq.val ∧
            row'.karn.seq.val ≤ row'.incarnation.send.max.val ∧ _
          rw [hkk, huna']
          refine ⟨h1, by rw [hmax']; exact le_trans h2 (le_max_right _ _), i, s, n,
            by simp only [List.length_append, List.length_singleton]; omega,
            by rw [List.getElem?_append_left hi]; exact his, hst,
            by rw [List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hss,
            sentOnce_snoc_sent hi hso (fun y _ ho => ?_), hocc⟩
          cases hy : occupies tx.seg y
          · rfl
          · rw [fresh hsm y hy] at ho; cases ho
        · change row'.incarnation.karn.active = false at ina
          rw [hk] at ina; exact absurd ina ha
        · change row'.incarnation.agreed.stamps = .Off
          rw [hstampsEq]; exact hY.2
  · rw [ite_eq_right hY] at hk
    by_cases hoff : row.incarnation.agreed.stamps = .Off
    · -- the send occupies no sequence space: the marker and SND.MAX are kept
      have heq : e1 = s'.built.plan.seq := by
        by_contra hne; exact hY ⟨hne, hoff⟩
      have hz : tx.seg.segLen = 0 := by rw [hseglen, heq]; simp
      have hnone : ∀ y, occupies tx.seg y = false := by
        intro y
        cases hy : occupies tx.seg y
        · rfl
        · rw [TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hz] at hy; omega
      have hmaxEq : row'.incarnation.send.max.val = row.incarnation.send.max.val := by
        rw [hmax', heq]; omega
      refine ⟨fun act => ?_, fun _ ina i s n hi his hss hso y hy1 hy2 hyocc => ?_, fun act => ?_⟩
      · change row'.incarnation.karn.active = true at act
        rw [hk] at act
        obtain ⟨h1, h2, i, s, n, hi, his, hst, hss, hso, hocc⟩ := K1 act
        have hkk : row'.karn = row.karn := hk
        change row'.incarnation.send.una.val < row'.karn.seq.val ∧
          row'.karn.seq.val ≤ row'.incarnation.send.max.val ∧ _
        rw [hkk, huna', hmaxEq]
        exact ⟨h1, h2, i, s, n,
          by simp only [List.length_append, List.length_singleton]; omega,
          by rw [List.getElem?_append_left hi]; exact his, hst,
          by rw [List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hss,
          sentOnce_snoc_sent hi hso (fun y _ _ => hnone y), hocc⟩
      · change row'.incarnation.karn.active = false at ina
        rw [hk] at ina
        change row'.incarnation.send.una.val ≤ y at hy1
        change y < row'.incarnation.send.max.val at hy2
        rw [huna'] at hy1
        rw [hmaxEq] at hy2
        simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_ge i (entries inc.log).length with hil | hig
        · rw [List.getElem?_append_left hil] at his
          rw [List.take_append_of_le_length (Nat.le_of_lt hil)] at hss
          have hso' := TcpLayerTopRowRecovery.sentOnce_of_snoc hil hso
          rcases K2 hoff ina i s n hil his hss hso' y hy1 hy2 hyocc with
            ⟨k, t, r, hik, hk1, hkr⟩ | ⟨k, e, hik, hk1, hke, hm⟩
          · left
            exact ⟨k, t, r, hik, by simp only [List.length_append, List.length_singleton]; omega,
              by rw [List.getElem?_append_left hk1]; exact hkr⟩
          · right
            refine ⟨k, e, hik, by simp only [List.length_append, List.length_singleton]; omega,
              by rw [List.getElem?_append_left hk1]; exact hke, ?_⟩
            rw [List.take_append_of_le_length (Nat.le_of_lt hk1)]
            exact hm
        · exfalso
          have hieq : i = (entries inc.log).length := by omega
          subst hieq
          rw [hlast] at his
          simp only [Option.some.injEq, Entry.sent.injEq] at his
          obtain ⟨rfl, rfl⟩ := his
          rw [hnone (UInt32.ofNat y)] at hyocc; cases hyocc
      · change row'.incarnation.karn.active = true at act
        change row'.incarnation.agreed.stamps = .Off
        rw [hk] at act; rw [hstampsEq]; exact K3 act
    · -- Timestamps on: the marker is idle and kept
      have hina : row.incarnation.karn.active = false := by
        cases h : row.incarnation.karn.active
        · rfl
        · exact absurd (K3 h) hoff
      refine ⟨fun act => ?_, fun off => ?_, fun act => ?_⟩
      · change row'.incarnation.karn.active = true at act
        rw [hk, hina] at act; cases act
      · change row'.incarnation.agreed.stamps = .Off at off
        rw [hstampsEq] at off; exact absurd off hoff
      · change row'.incarnation.karn.active = true at act
        rw [hk, hina] at act; cases act

#print axioms emit_karn_sync

end TcpLayerTopTimersRowEmitResidual
