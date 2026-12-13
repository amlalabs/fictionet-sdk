import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Icmp.LimitSegmentFrame
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.RefusedPreparedRow
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareMixedQuietResetRows
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}


variable {M Bf Rn Rw Ow : Type}

theorem prepare_emit_retransmit_armed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {i : Usize}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row i)
    (len : out.length = hd.len.val)
    (occupied : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (emit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out')) :
    ∃ old row endSeq, SlotSome mem s' i old ∧ SlotSome mem s'' i row ∧
      SentCursor old s'.built.plan row endSeq ∧ row.rtt = old.rtt ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s''.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨_, hp | ⟨j, old, hp, present, ready⟩⟩ := prepare_some_spec now hd rel prep
  · rw [selected] at hp
    contradiction
  · obtain rfl := Prepared.Row.inj (hp.symm.trans selected)
    obtain ⟨row, endSeq, present', cursor, rtt, timer⟩ :=
      write_chosen_row_retransmit_armed mem laws.rows present hp ready.rto_ge
        occupied
        (fun bw result write => write_ok_of_built _ _ _ _ old s'.built.plan s'.built out result bw
          ready.cold_tx_sound ready.tx_ok ready.built_ok (by rw [len, ready.len_eq]) write)
        emit
    exact ⟨old, row, endSeq, present, present', cursor, rtt, timer⟩

theorem prepare_unsent_retransmit_armed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {i : Usize} {why : fictionet_interface_datagrams.SendRefusal}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row i)
    (occupied : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (unsent : (tcpTakes mem).LayerInst.unsent s' now why = ok s'') :
    ∃ old, SlotSome mem s' i old ∧
      ((∃ row, SlotSome mem s'' i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
        row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
        row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ s''.prepared = .Nothing) ∨
       (∃ row, SlotSome mem s'' i row ∧ row.rtt = old.rtt ∧
        old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
        (row.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ s''.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)))) := by
  obtain ⟨_, reset | ⟨j, old, hp, present, ready⟩⟩ := prepare_some_spec now hd rel prep
  · cases reset.symm.trans selected
  · obtain rfl := Prepared.Row.inj (hp.symm.trans selected)
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s' now why =
      ok s'' at unsent
    rw [TcpEffect.Tcp.layer_unsent_eq] at unsent
    cases why with
    | Arguments | NoRoute | LocalNetwork =>
      exact ⟨old, present, Or.inr (TcpLayerTopTimersBurstSent.unsent_chosen_row_retransmit_armed mem laws.rows (s := s')
        (old := old) present hp ready.rto_ge occupied unsent)⟩
    | TooLarge limit =>
      -- `too_large_chosen` (lib.rs): the carrier's segment budget runs `limit_segment` on the
      -- chosen row, which writes only `owes`, the send MSS, the path MSS and the congestion state.
      have refused : Tcp.too_large_chosen mem s' now (.Segment limit) = ok s'' := unsent
      have keepSlot := present
      obtain ⟨n, counted, index, entry⟩ := present
      obtain ⟨found, back, rowRead, mutRead⟩ := laws.rows.1 s'.rows j
      obtain rfl : found = some old := ok_inj (rowRead.symm.trans entry)
      obtain ⟨checked, limited, _, taken⟩ := too_large_chosen_row_readback hp mutRead refused
      obtain ⟨_, _, _, _, frame⟩ := TcpEffect.limit_segment_frame limited
      obtain ⟨newCount, newRead⟩ := laws.rows.2.1 s'.rows j old back mutRead checked
      have slot : ∀ t : Tcp M Bf Rn Rw Ow, t.rows = back (some checked) → SlotSome mem t j checked :=
        fun t rows => ⟨n, by rw [rows]; exact newCount.trans counted, index,
          by rw [rows, newRead j]; simp⟩
      refine ⟨old, keepSlot, ?_⟩
      by_cases lower : checked.incarnation.agreed.send_mss < old.incarnation.agreed.send_mss
      · -- The send MSS falls: the prepared segment is dropped and the clock stepped.
        simp only [lower, ↓reduceIte] at taken
        have run : stepped { s' with rows := back (some checked), prepared := .Nothing } now = s'' :=
          ok_inj (by simpa only [TcpLayerStepClock.step_clock_eq, bind_ok,
            Aeneas.Std.uncurry_apply_pair] using taken)
        subst run
        refine Or.inl ⟨checked, slot _ (by rw [stepped_eq]), lower, ?_, ?_, ?_, ?_, by rw [stepped_eq]⟩ <;>
          rw [frame]
      · -- The send MSS is kept: the refusal is `unsent_chosen` on the checked row.
        simp only [lower, ↓reduceIte] at taken
        obtain ⟨row, present', rtt, frontier, timer⟩ :=
          TcpLayerTopTimersBurstSent.unsent_chosen_row_retransmit_armed mem laws.rows
            (s := { s' with rows := back (some checked) }) (old := checked) (slot _ rfl) hp
            (by rw [frame]; exact ready.rto_ge) occupied taken
        subst frame
        exact Or.inr ⟨row, present', rtt, frontier, timer⟩

#print axioms prepare_emit_retransmit_armed
#print axioms prepare_unsent_retransmit_armed
/-- Lift the actual planner's UNA-based payload span to the existing live
buffer reading, without a new sender/history assumption. -/
theorem established_plan_live_span
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (live : established inc.agreed inc.proto = true)
    (iss_una : row.send.iss.val ≤ row.send.una.val)
    (una_max : row.send.una.val ≤ row.send.max.val)
    (plan : output.Plan) (start : row.send.una.val ≤ plan.seq.val)
    (finish : plan.seq.val + plan.text.val ≤ row.send.una.val + row.send_buffer.len.val) :
    textStart row = row.send.una.val ∧ row.send.iss.val + 1 ≤ plan.seq.val ∧
      textStart row ≤ plan.seq.val ∧
      plan.seq.val + plan.text.val ≤ textStart row + row.send_buffer.len.val := by
  have acknowledged := established_row_una_gt_iss matching four live iss_una una_max
  have base : textStart row = row.send.una.val := by
    unfold textStart
    exact Nat.max_eq_left (by omega)
  exact ⟨base, by omega, by rwa [base], by rwa [base]⟩

#print axioms established_plan_live_span

/-- Actual built and written payload that the canonical history counts as
new extends the native send maximum and takes the counter's exact source arm.
The live-buffer span comes from the planner. -/
theorem written_new_octets_initial_count
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (old row : conn.Conn Bf Rn) (built : output.Built) (out out' : Slice U8)
    (now : U64) (x : Tx) (more : SendMore)
    (matching : RowMatchesInc deviceMtu lwB lwE l nm old inc) (four : HasFourTuple old.state)
    (live : established inc.agreed inc.proto = true)
    (iss_una : old.send.iss.val ≤ old.send.una.val)
    (next_order : old.send.una.val ≤ old.send.next.val)
    (next_max : old.send.next.val ≤ old.send.max.val)
    (sender_span : old.send.max.val - old.send.una.val ≤ 1073741826)
    (window_bound : old.send.window.val ≤ 1073741824)
    (span : 0 < built.plan.text.val → old.send.una.val ≤ built.plan.seq.val ∧
      built.plan.seq.val + built.plan.text.val ≤ old.send.una.val + old.send_buffer.len.val ∧
      built.plan.flags.val.testBit 1 = false)
    (sack : TcpLayerSackInv.SackBoardInv lwE old)
    (plan : output.Conn.plan bR bM eR eM old = ok (.Segment built.plan))
    (pseudo : ∃ pc, fictionet_proto_tcp.segment.pseudo_const old.ends.network = ok pc ∧
      old.tx_base_sum.val = pc.val + old.ends.local_port.val + old.ends.remote_port.val)
    (maximum : fictionet_proto_tcp.segment.max_segment_len old.ends.network = ok old.tx_max_len)
    (buffer : ∃ st, bR.as_ref old.send_buffer.storage = ok st)
    (build : output.Conn.build bR bM eR eM old built.plan = ok (some built))
    (write : output.Conn.write bR bM eR eM old built out = ok (true, out'))
    (decoded : decode (TcpSegmentRfc.netOf old.ends.network) (tcpOcts out'.val) = .ok x.seg)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (sent : output.Conn.sent bR bM eR eM old built now = ok row)
    (fresh : 0 < newOctets inc.agreed inc.proto x.seg) :
    ∃ endSeq, SentCursor old built.plan row endSeq ∧
      0 < built.plan.text.val ∧ old.send.max.val < endSeq.val ∧
      (let count := fun p : List Event =>
        ((withPrefix p).filter fun q => match q.2 with
          | .sent t => established inc.agreed q.1 && streamSend inc.agreed q.1 t.seg &&
            0 < newOctets inc.agreed q.1 t.seg
          | _ => false).length
       count (proj (entries inc.log ++ [Entry.sent x more])) = count inc.proto + 1) ∧
      row.send_cold.iw_sent =
        if (old.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
          if (old.cold_mask &&& conn.COLD_IW) != 0#u8
          then core.num.U64.saturating_add old.send_cold.iw_sent 1#u64
          else old.send_cold.iw_sent
        else old.send_cold.iw_sent := by
  have planned := TcpLayerSegmentOut.plan_ok bR bM eR eM old built.plan plan
    (TcpLayerSackInv.hlost_of_sack_inv lwE sack)
  obtain ⟨start_max, text_bound, endpoint⟩ := TcpLayerSegmentOut.PlanOk.native_bounds old built.plan
    planned next_order next_max sender_span window_bound
  have una_max : old.send.una.val ≤ old.send.max.val := le_trans next_order next_max
  have end_half : built.plan.seq.val + built.plan.text.val ≤ old.send.una.val + 2147483648 :=
    endpoint.trans (Nat.add_le_add_left (by decide : 1073741827 ≤ 2147483648) _)
  obtain ⟨packet, read, seq, _, _, length, syn, _⟩ :=
    TcpLayerSegmentOut.segment_written_rfc_with_flags bR bM eR eM old built.plan built out out'
      start_max text_bound sender_span pseudo maximum buffer build write
  have same : packet = x.seg := by
    have equality := read.symm.trans decoded
    exact Except.ok.inj equality
  subst packet
  have stream : streamSend inc.agreed inc.proto x.seg = true := by
    cases h : streamSend inc.agreed inc.proto x.seg
    · simp only [newOctets, h, Bool.false_eq_true, ↓reduceIte] at fresh
      omega
    · rfl
  have positive : 0 < built.plan.text.val := by
    by_contra absent
    have empty : built.plan.text.val = 0 := by omega
    simp only [newOctets, stream, ↓reduceIte, length, empty, List.range_zero,
      List.filter_nil, List.length_nil] at fresh
    omega
  obtain ⟨start_una, end_una, no_syn⟩ := span positive
  have first : x.seg.firstDataSeq = UInt32.ofNat built.plan.seq.val := by
    unfold Segment.firstDataSeq
    rw [syn, no_syn]
    exact seq
  obtain ⟨base, _, start_live, end_live_buffer⟩ := established_plan_live_span matching four live
    iss_una una_max built.plan start_una end_una
  have end_live : built.plan.seq.val + built.plan.text.val ≤
      min (textStart old + old.send_buffer.len.val) (old.send.una.val + 2147483648) := by
    omega
  have newCount := TcpLayerSegmentFin.new_octets_from_span inc.agreed inc.proto x.seg
    built.plan.seq.val old.send.max.val (textStart old)
    (min (textStart old + old.send_buffer.len.val) (old.send.una.val + 2147483648))
    built.plan.text.val stream first length start_max start_live end_live (matching.sent_before four)
  have extended : old.send.max.val < built.plan.seq.val + built.plan.text.val := by omega
  obtain ⟨endSeq, cursor, count⟩ := sent_initial_count bR bM eR eM now old row built rto_lower sent
  have grows : old.send.max.val < endSeq.val := by
    have endPosition := cursor.end_val
    omega
  have textPositive : built.plan.text > 0#u64 := positive
  have endGreater : endSeq > old.send.max := grows
  have counted : (TcpLayerTopTimersEmitSent.scIW old built.plan old.send.max endSeq).iw_sent =
      core.num.U64.saturating_add old.send_cold.iw_sent 1#u64 := by
    simp [TcpLayerTopTimersEmitSent.scIW, textPositive, endGreater]
  have appended := TcpLayerTopTimersSendEndpoint.initial_count_snoc_new_text inc.agreed
    (entries inc.log) x more live stream fresh
  exact ⟨endSeq, cursor, positive, grows, appended,
    by simpa only [ite_eq_left textPositive, counted] using count⟩

#print axioms written_new_octets_initial_count

/-- Actual Fast recovery is backed by the existing causal loss episode;
its initial-count exemption survives every later history suffix. -/
theorem fast_recovery_initial_count_ended
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state)
    (live : established inc.agreed inc.proto = true)
    (native : row.congestion.recovery = .Fast)
    (tail : List (Entry Msg)) :
    recoveryEntered inc.agreed (entries inc.log ++ tail) = true := by
  obtain ⟨_, _, _, _, _, fast, causal, _⟩ := matching.cong_sync four live
  have episode : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fast.mp native with active | detected
    · exact causal active
    · exact detected
  exact recoveryEntered_append _ _ tail
    (recoveryEntered_of_lossEpisode _ _ live episode)

#print axioms fast_recovery_initial_count_ended

end TcpLayerTopTimersBurstHost

namespace TcpLayerTopTimersProgressWrap

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersPlan (planOf_total)
open TcpLayerTopTimersQuiet (progress_clause4_quiet)
open TcpLayerTopTimersBurstHost

section ProgressStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)

abbrev TimerProgress (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
    ∃ (rk bs : Tcp M Bf Rn Rw Ow → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rk s' < rk s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rk s' ≤ rk s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rk s' ≤ rk s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rk s3 < rk s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        bs s'' < bs s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        bs s'' < bs s)

/-- Assemble timer progress using preservation of the host relation across preparation. -/
theorem progress_step_of_prepare_step
    (hprep_rel : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      ∃ o s' es, (tcpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
        TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h) :
    TimerProgress mem laws config key cookieKey deviceMtu := by
  refine ⟨rank, retryBurst mem,
    fun now _ hRel hpull => progress_clause1 now hRel hpull,
    fun now _ hRel hpull => progress_clause2 now hRel hpull,
    fun now _ hRel hprep => progress_clause3 now hRel hprep,
    ?_,
    fun now hd _ out _ out' hRel hprep hlen hemit => by
      obtain ⟨_, _, _, hprep0, hRel0⟩ := hprep_rel now hRel
      rw [hprep] at hprep0
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
      exact prepare_emit_burst_lt now hd out out' hRel hprep hRel0 hlen hemit,
    fun now hd _ f _ hRel hprep hunsent => by
      obtain ⟨_, _, _, hprep0, hRel0⟩ := hprep_rel now hRel
      rw [hprep] at hprep0
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
      exact prepare_unsent_burst_lt now hd f hRel hprep hRel0 hunsent⟩
  intro s l h now s' _ w hRel hprep _ hwake hw_ne hclk_lt
  obtain ⟨o0, s0, es0, hprep0, hRel0⟩ := hprep_rel now hRel
  rw [hprep] at hprep0
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
  obtain ⟨_, _, hRows', _, _⟩ := hRel0.witness
  have hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, TcpLayerTopTimersWake.planOf mem row = ok p :=
    fun _ _ hslot => planOf_total mem laws config key hRows' hslot
  obtain ⟨hlt_w, hadv⟩ := progress_clause4_quiet now w hRel hprep hwake hw_ne hclk_lt hplan_s'
  obtain ⟨o'', s3, _, hprep3, _⟩ := hprep_rel w hRel0
  refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
  rcases hadv o'' s3 hprep3 with hsome | hrk
  · exact Or.inl hsome
  · exact Or.inr (Or.inr (Or.inr hrk))

#print axioms progress_step_of_prepare_step

/-- Slot-level preservation supplies both preparations needed by the
progress proof, including the preparation scheduled at the next wake. -/
theorem progress_step_of_offers
    (offer : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      ∀ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopRel mem laws config key cookieKey deviceMtu current (l ++ prior) h → i < count →
      ∃ length after events, Tcp.offer mem current i asked = ok (length, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prior) ++ events) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ prior) events
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    TimerProgress mem laws config key cookieKey deviceMtu :=
  progress_step_of_prepare_step mem laws config key (by
    intro s l h now rel
    obtain ⟨_, _, rows, _, _⟩ := rel.witness
    obtain ⟨count, counted, _⟩ := rows.count_ok
    obtain ⟨header, after, events, run, kept, _, _⟩ :=
      prepare_records_of_offers mem now rel count counted (offer now rel count counted)
    exact ⟨header, after, events, run, kept⟩)

#print axioms progress_step_of_offers

end ProgressStep
end TcpLayerTopTimersProgressWrap
