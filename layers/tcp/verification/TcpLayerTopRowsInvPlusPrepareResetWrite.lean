import TcpLayerTopRowsInvPlus
import TcpLayerStepClock
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusReturns
import TcpLayerTopRowsInvPlusSynEmit
import TcpLayerTopRowsInvPlusSynRto
import TcpLayerTopRowPathNative
import TcpLayerTopTimersDeferred
import TcpLayerTopTimersChosen
import TcpLayerTopTimersReset
import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersColdReset
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersOfferRow
import TcpLayerTopTimersOfferRowInputs
import TcpLayerTopTimersIdleRestart
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopTimersRowEmit
import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersPrepareCompose
import TcpLayerTopTimersFinished
import TcpLayerTopPhases
import TcpLayerTopTimersRowEmitResidualMinimalDefs

/-! # TcpLayerTopRowsInvPlusPrepare: taking, writing, encoding and popping an owed reset -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

/-! ## Section 2: Queued & Pending `.Reset` Lifecycle (`offer_reset`, `prepare`, `emit`, `unsent`, `deferred`) -/

section ResetLifecycle

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem take_owed_rows_and_ro (s : Tcp M Bf Rn Rw Ow Ls) {o : Owed} {s2 : Tcp M Bf Rn Rw Ow Ls}
    (ht : Tcp.take_owed mem s = ok (o, s2)) :
    s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.reports_owed = s.reports_owed := by
  unfold Tcp.take_owed at ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  simp only [lift, bind_ok] at ht
  split at ht <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht); exact ⟨rfl, rfl, rfl⟩)

private theorem write_reset_rows_and_ro (s : Tcp M Bf Rn Rw Ow Ls) (out : Slice U8)
    {s2 : Tcp M Bf Rn Rw Ow Ls} {out' : Slice U8}
    (hw : Tcp.write_reset mem s out = ok (s2, out')) :
    s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.reports_owed = s.reports_owed := by
  unfold Tcp.write_reset at hw
  obtain ⟨⟨_, s_tk⟩, htk, hw⟩ := bind_ok_inv hw
  simp only [uncurry_apply_pair] at hw
  obtain ⟨hr, hc, hro⟩ := take_owed_rows_and_ro s htk
  obtain ⟨_, _, hw⟩ := bind_ok_inv hw
  split at hw
  · obtain ⟨_, _, hw⟩ := bind_ok_inv hw
    simp only [lift, bind_ok] at hw
    obtain ⟨_, _, hw⟩ := bind_ok_inv hw
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hw)
    exact ⟨hr, hc, hro⟩
  · simp only [lift, bind_ok] at hw
    obtain ⟨_, _, hw⟩ := bind_ok_inv hw
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hw)
    exact ⟨hr, hc, hro⟩

theorem encode_eq_of_fields_local (net : TcpProtoSpec.Network)
    (r seg : TcpProtoSpec.Segment)
    (hsp : r.header.srcPort = seg.header.srcPort)
    (hdp : r.header.dstPort = seg.header.dstPort)
    (hsq : r.header.seq = seg.header.seq)
    (hak : r.header.ack = seg.header.ack)
    (hfl : r.header.flags = seg.header.flags)
    (hwn : r.header.window = seg.header.window)
    (hur : r.header.urgent = seg.header.urgent)
    (hop : r.options = seg.options)
    (hdt : r.data = seg.data) :
    TcpProtoSpec.WireRoundTrip.encode net r = TcpProtoSpec.WireRoundTrip.encode net seg := by
  have hfr : ∀ c, TcpProtoSpec.WireRoundTrip.frame r c = TcpProtoSpec.WireRoundTrip.frame seg c := by
    intro c
    cases hr : r.header; cases hs : seg.header
    simp only [hr, hs] at hsp hdp hsq hak hfl hwn hur
    subst hsp hdp hsq hak hfl hwn hur
    simp only [TcpProtoSpec.WireRoundTrip.frame, hr, hs, hop]
  unfold TcpProtoSpec.WireRoundTrip.encode TcpProtoSpec.WireRoundTrip.checksumOf
    TcpProtoSpec.WireRoundTrip.raw
  rw [hfr 0, hop, hdt, hfr]

theorem write_reset_encodes_owed (s : Tcp M Bf Rn Rw Ow Ls) (out : Slice U8)
    {s2 : Tcp M Bf Rn Rw Ow Ls} {out' : Slice U8}
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hout : out.length =
      if (((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart).ts_present then 32 else 20)
    (hw : Tcp.write_reset mem s out = ok (s2, out')) :
    let o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart
    let net := match o.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    ∃ r : TcpProtoSpec.Segment,
      tcpOcts out'.val = TcpProtoSpec.WireRoundTrip.encode net r ∧
      r.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      r.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      r.header.seq = UInt32.ofNat o.seq.val ∧
      r.header.ack = UInt32.ofNat o.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      r.header.window = 0 ∧
      r.header.urgent = 0 ∧
      r.options = (if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []) ∧
      r.data = [] := by
  dsimp only
  have htk_ex : ∃ o s_tk, Tcp.take_owed mem s = ok (o, s_tk) := by
    unfold Tcp.write_reset at hw
    obtain ⟨⟨o, s_tk⟩, htk, _⟩ := bind_ok_inv hw
    exact ⟨o, s_tk, htk⟩
  obtain ⟨o, s_tk, htk⟩ := htk_ex
  have ho_eq : o = ((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart := by
    have htk' := htk
    unfold Tcp.take_owed at htk'
    rw [(owedLaw laws).as_ref, bind_ok] at htk'
    obtain ⟨o_idx, hidx, htk'⟩ := bind_ok_inv htk'
    obtain ⟨o_sp, hsp, hidx_v⟩ := ok_of_spec
      (Slice.index_usize_spec ((owedLaw laws).view s.owed) s.owed_start hstart)
    rw [hsp] at hidx; obtain rfl := ok_inj hidx
    obtain ⟨_, _, htk'⟩ := bind_ok_inv htk'
    obtain ⟨_, _, htk'⟩ := bind_ok_inv htk'
    simp only [lift, bind_ok] at htk'
    split at htk' <;> (obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj htk'); exact hidx_v)
  rw [← ho_eq] at hout ⊢
  obtain ⟨ab, hab, hab_fields⟩ : ∃ ab, fictionet_proto_tcp.segment.Summary.absent = ok ab ∧
      ab.mss = none ∧ ab.window_scale = none ∧ ab.timestamps = none ∧
      ab.sack_permitted = .No ∧ ab.sack_len.val = 0 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hemp : List.map (fun b : U8 => UInt8.ofNat b.val) ((Std.Array.empty U8).to_slice).val =
      TcpProtoSpec.WireRoundTrip.optionBytes [] := by
    simp [Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]
  have hfix : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val = 20 := by
    simp [fictionet_proto_tcp.segment.FIXED_LEN]
  cases hts : o.ts_present with
  | false =>
    simp only [hts, Bool.false_eq_true, ↓reduceIte] at hout ⊢
    let outgoing : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := o.ends.local_port, destination_port := o.ends.remote_port,
        sequence := o.seq, acknowledgment := o.ack, flags := o.flags,
        window := 0#u16, urgent := 0#u16, options := ab }
    obtain ⟨⟨b', out''⟩, hw_rfc, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
      (Std.Array.empty U8).to_slice fictionet_proto_tcp.segment.FIXED_LEN out [] hemp
      (fun _ hx => by simp at hx)
    have hdrop : out.val.drop 20 = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_eq hout)
    cases b' with
    | false =>
      exfalso
      simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, List.length_nil,
        Nat.lt_irrefl, ↓reduceIte] at hm
      apply hm.2
      refine ⟨by omega, by omega, ⟨fun _ hx => by simp at hx, by decide⟩, by decide, ?_⟩
      cases o.ends.network <;>
        simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.maxSegmentLen]
    | true =>
      simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, Nat.lt_irrefl,
        ↓reduceIte] at hm
      have hwr_calc : Tcp.write_reset mem s out = ok (s_tk, out'') := by
        unfold Tcp.write_reset
        simp [htk, hab, hts, lift, hw_rfc, outgoing]
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hwr_calc.symm.trans hw))
      exact ⟨_, hm.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [hts, ↓reduceIte] at hout ⊢
    let ab_ts : fictionet_proto_tcp.segment.Summary :=
      { ab with timestamps := some { value := o.ts_val, echo := o.ts_ecr } }
    let outgoing : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := o.ends.local_port, destination_port := o.ends.remote_port,
        sequence := o.seq, acknowledgment := o.ack, flags := o.flags,
        window := 0#u16, urgent := 0#u16, options := ab_ts }
    have hadd32 : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN)
        (y := 12#usize) (by rw [hfix]; scalar_tac))
      rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
      have h12 : (12#usize).val = 12 := rfl
      have h32 : (32#usize).val = 32 := rfl
      omega
    obtain ⟨⟨b', out''⟩, hw_rfc, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
      (Std.Array.empty U8).to_slice 32#usize out [] hemp
      (fun _ hx => by simp at hx)
    have hdrop : out.val.drop 32 = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_eq hout)
    have h32v : (32#usize).val = 32 := rfl
    have hts_opt_len : (TcpProtoSpec.WireRoundTrip.optionAreaOf
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]).length = 12 := by
      simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
        TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]
    cases b' with
    | false =>
      exfalso
      simp only [outgoing, ab_ts, hab_fields.1, hab_fields.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, h32v, hdrop, List.nil_append, List.append_nil, List.map_nil,
        List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hm
      apply hm.2
      refine ⟨by omega, by omega, ⟨fun x hx => by simp at hx; subst hx; trivial, ?_⟩, ?_, ?_⟩
      · rw [hts_opt_len]; decide
      · simp [TcpProtoSpec.fixedHeaderLen, hts_opt_len]
      · cases o.ends.network <;>
          simp [TcpProtoSpec.fixedHeaderLen, hts_opt_len, TcpProtoSpec.maxSegmentLen]
    | true =>
      simp only [outgoing, ab_ts, hab_fields.1, hab_fields.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, h32v, hdrop, List.nil_append, List.append_nil, List.map_nil,
        Nat.lt_irrefl, ↓reduceIte] at hm
      have hwr_calc : Tcp.write_reset mem s out = ok (s_tk, out'') := by
        unfold Tcp.write_reset
        simp [htk, hab, hts, hadd32, lift, hw_rfc, outgoing, ab_ts]
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hwr_calc.symm.trans hw))
      exact ⟨_, hm.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pop_owed_host_queue_and_clock
    {s s'' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (ev : CallsEv Msg) (ost : OwedState) (entry : QueuedReply) (rest : List QueuedReply)
    (hRel : TcpTopRel mem laws config key s l h)
    (hs''_rows : s''.rows = s.rows)
    (hs''_clk : s''.clock = effNow s now)
    (hs''_key : s''.key = s.key)
    (hs''_ow : s''.owed = s.owed)
    (hs''_ro : s''.reports_owed = s.reports_owed)
    (hs''_ao : s''.advice_owed = s.advice_owed)
    (hs''_turn : s''.turn = s.turn)
    (hs''_dm : s''.deferred_mask = s.deferred_mask &&& ~~~DEFERRED_OWED)
    (hs''_da : s''.deferred_at = if (s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8
      then s.deferred_at else seq.FAR)
    (hav : s''.owed_start.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length)
    (hdv : s''.owed_len.val = s.owed_len.val - 1)
    (halt : s''.owed_start.val < ((owedLaw laws).view s.owed).length)
    (host_eq : owedState l = some ost)
    (hrep_eq : ost.replies = entry :: rest)
    (host_step : owedStep ost ev = some { ost with replies := rest })
    (hev_time : ev.time = some (effNow s now).val)
    (hev_host : toHostLog [ev] = [])
    (hev_rep : ∀ prs, reportsStep prs ev = some prs) :
    ClockInv mem laws config.receive_bytes key s'' (l ++ [ev]) ∧
    HostQueueInv mem laws s'' (l ++ [ev]) := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hclk_le : s.clock.val ≤ (effNow s now).val := by
    rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append, hev_host, List.append_nil]
  have hnd : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta =>
        le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le)
      hev_time
  obtain ⟨ost0, host0, host_len, host_rep, host_nd, host_ab1, host_ab2⟩ := hq.owed_match
  rw [host_eq] at host0; obtain rfl := Option.some.inj host0
  have host' : owedState (l ++ [ev]) = some { ost with replies := rest } := by
    unfold owedState at host_eq ⊢
    rw [owedFrom_append, host_eq]
    simp only [Option.bind_some, owedFrom, host_step]
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp only [Option.bind_some, pendingReportsFrom, hev_rep prs]
  have hclr_bits : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have hm : (s.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      rw [hq.deferred_mask_bits]; rfl
    have hbv : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
      simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
        BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
      cases hm1 : s.deferred_mask.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
        cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
    exact congrArg BitVec.toNat hbv
  have hclr_owed : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have hbv : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED).bv = 0#8 := by
      rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, BitVec.not_and_self]
      simp
    exact congrArg BitVec.toNat hbv
  have hclr_rows : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) =
      (s.deferred_mask &&& DEFERRED_ROWS) := by
    apply UScalar.eq_of_val_eq
    have h1 : (~~~DEFERRED_OWED.bv) &&& DEFERRED_ROWS.bv = DEFERRED_ROWS.bv := by
      unfold DEFERRED_OWED DEFERRED_ROWS; decide
    have hbv : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS).bv =
        (s.deferred_mask &&& DEFERRED_ROWS).bv := by
      rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, h1]
    exact congrArg BitVec.toNat hbv
  have hmod_shift : ∀ (start k cap : Nat),
      ((start + 1) % cap + k) % cap = (start + (k + 1)) % cap := fun start k cap => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  refine ⟨?_, ?_⟩
  · exact
      { key_eq := by rw [hs''_key]; exact hci.key_eq
        non_decreasing := hnd
        clock_eq := by
          rw [hs''_clk, TcpLayerTopTimersReset.latest_append,
            TcpLayerTopTimersReset.latest_singleton _ _ (effNow s now).val hev_time, ← hci.clock_eq]
          omega
        host_time_le := fun e he ta hta => by
          rw [hsame] at he; rw [hs''_clk]
          exact le_trans (hci.host_time_le e he ta hta) hclk_le
        owed_cap_pos := by rw [hs''_ow]; exact hci.owed_cap_pos
        owed_cap_ok := by rw [hs''_ow]; exact hci.owed_cap_ok
        owed_len_le := by rw [hs''_ow, hdv]; have := hci.owed_len_le; omega
        owed_start_lt := by rw [hs''_ow]; exact halt
        turn_bound := fun n hn hpos' => by
          rw [hs''_rows] at hn; rw [hs''_turn]; exact hci.turn_bound n hn hpos'
        deferred_clock := fun hne => by
          rw [hs''_dm] at hne
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply hne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          rw [hs''_da, hs''_clk]
          have hne_b : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = true := bne_iff_ne.mpr hne
          simp only [hne_b, ↓reduceIte]
          exact le_trans (hci.deferred_clock hdm_ne) hclk_le
        row_now_le := fun j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_clk]
          exact le_trans (hci.row_now_le j r' hs0) hclk_le
        row_ecn_hold_clock := fun j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_clk]
          exact (hci.row_ecn_hold_clock j r' hs0).clock_mono hclk_le
        row_fresh_isn := fun j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_clk]
          exact (hci.row_fresh_isn j r' hs0).clock_mono hclk_le }
  · exact
      { owed_match := by
          refine ⟨{ ost with replies := rest }, host', ?_, ?_, host_nd, ?_, ?_⟩
          · dsimp only
            rw [hdv]; rw [hrep_eq, List.length_cons] at host_len; omega
          · intro k hk
            dsimp only at hk ⊢
            rw [hdv] at hk
            rw [hs''_ow, hav, hmod_shift]
            obtain ⟨item, ent, hitem, hent, hm⟩ := host_rep (k + 1) (by omega)
            rw [hrep_eq] at hent
            exact ⟨item, ent, hitem, hent, hm⟩
          · intro nm' ent hmem
            obtain ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', hs0, hid, hrs0, hm⟩ :=
              host_ab1 nm' ent hmem
            exact ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e',
              by unfold SlotSome at hs0 ⊢; rwa [hs''_rows], hid, hrs0, hm⟩
          · intro j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs' hrs'
            have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
            exact host_ab2 j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs0 hrs'
        deferred_rows_sync := fun ⟨j, r', hs', hst, hbit⟩ => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_dm, hclr_rows]
          exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
        deferred_row_logged := fun j r' hs' hst hbit => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          have hrows_ne : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
            rw [hclr_rows]; exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 := fun h0 => by
            apply hrows_ne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hdm_b : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = true := bne_iff_ne.mpr hdm_ne
          rw [hs''_da]; simp only [hdm_b, ↓reduceIte]
          exact List.mem_append_left _ (hq.deferred_row_logged j r' hs0 hst hbit)
        deferred_tw_live := fun j r' hs' hst hbit => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          have hrows_ne : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
            rw [hclr_rows]; exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 := fun h0 => by
            apply hrows_ne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hdm_b : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = true := bne_iff_ne.mpr hdm_ne
          rw [hs''_da]; simp only [hdm_b, ↓reduceIte]
          deferred_tw (hq.deferred_tw_live j r' hs0 hst hbit)
        deferred_owed_imp := fun hne => by rw [hs''_dm] at hne; exact absurd hclr_owed hne
        deferred_mask_bits := by rw [hs''_dm]; exact hclr_bits
        deferred_at_far := fun h0 => by
          rw [hs''_dm] at h0; rw [hs''_da, h0]; simp
        reports_owed_sound := fun hr j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_ro] at hr; exact hq.reports_owed_sound hr j r' hs0
        advice_owed_sound := fun ha j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_ao] at ha; exact hq.advice_owed_sound ha j r' hs0
        pending_reports_match := by
          obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
          refine ⟨prs, hprs', hndp, fun j r' hs' => ?_, fun nm' r => ?_⟩
          · have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
            exact hp2 j r' hs0
          · rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              exact ⟨j, r0, by unfold SlotSome at hs0 ⊢; rwa [hs''_rows], hid, hr⟩
            · rintro ⟨j, r', hs', hid, hr⟩
              have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
              exact ⟨j, r', hs0, hid, hr⟩ }

theorem take_owed_fields_readback (s : Tcp M Bf Rn Rw Ow Ls) {o : Owed} {s2 : Tcp M Bf Rn Rw Ow Ls}
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (_hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hpos : 0 < s.owed_len.val)
    (ht : Tcp.take_owed mem s = ok (o, s2)) :
    s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.key = s.key ∧ s2.owed = s.owed ∧
    s2.reports_owed = s.reports_owed ∧ s2.advice_owed = s.advice_owed ∧ s2.turn = s.turn ∧
    s2.deferred_mask = s.deferred_mask &&& ~~~DEFERRED_OWED ∧
    s2.deferred_at = (if (s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8 then s.deferred_at else seq.FAR) ∧
    s2.owed_start.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length ∧
    s2.owed_len.val = s.owed_len.val - 1 ∧
    s2.owed_start.val < ((owedLaw laws).view s.owed).length := by
  set cap := ((owedLaw laws).view s.owed).length
  have hcap_pos : 0 < cap := by omega
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  have h1 : s.owed_start.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := (Slice.len ((owedLaw laws).view s.owed)).hBounds
    have h1v : (1#usize : Usize).val = 1 := rfl
    simp only [UScalar.max]; omega
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := 1#usize) h1)
  have hiv' : i.val = s.owed_start.val + 1 := by simpa using hiv
  obtain ⟨d0, hd0, hdv⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by simp; omega))
  have hdv' : d0.val = s.owed_len.val - 1 := by simpa using hdv.1
  have ha_ex : ∃ a : Usize,
      after s.owed_start (Slice.len ((owedLaw laws).view s.owed)) = ok a ∧
      a.val = (s.owed_start.val + 1) % cap ∧ a.val < cap := by
    unfold after
    rw [hi, bind_ok]
    by_cases hlt : i < Slice.len ((owedLaw laws).view s.owed)
    · have hltv : i.val < cap := by rw [← hlen_places]; exact hlt
      refine ⟨i, by simp only [hlt, ↓reduceIte], ?_, hltv⟩
      rw [hiv', Nat.mod_eq_of_lt (by omega)]
    · have hgev : cap ≤ i.val := by
        have : ¬ i.val < (Slice.len ((owedLaw laws).view s.owed)).val := hlt; omega
      have heq : s.owed_start.val + 1 = cap := by omega
      exact ⟨0#usize, by simp only [hlt, Bool.false_eq_true, ↓reduceIte],
        by rw [heq, Nat.mod_self]; rfl, hcap_pos⟩
  obtain ⟨a, ha, hav, halt⟩ := ha_ex
  unfold Tcp.take_owed at ht
  rw [(owedLaw laws).as_ref, bind_ok] at ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  dsimp only at ht
  rw [ha, bind_ok, hd0, bind_ok] at ht
  simp only [lift, bind_ok] at ht
  by_cases hm0 : (s.deferred_mask &&& ~~~DEFERRED_OWED) = 0#u8
  · have hdm_f : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hm0
    simp only [hm0, hdm_f, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hav, hdv', halt⟩
  · have hdm_t : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = true :=
      bne_iff_ne.mpr hm0
    simp only [hm0, hdm_t, ↓reduceIte] at ht ⊢
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hav, hdv', halt⟩

end ResetLifecycle

end TcpLayerTopRowsInvPlusPrepare
