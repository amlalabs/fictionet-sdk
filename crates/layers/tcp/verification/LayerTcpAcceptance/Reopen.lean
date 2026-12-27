import Endpoints
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.FullHeaderLen
import TcpLayer.Effect.Tcp.Isn
import TcpLayer.Effect.Seq.Lt32
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Conn.OweChallengeAck
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Effect.Tcp.TsOffset
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Acceptable
import TcpSegmentRfc
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Seq.Constants
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.OfferRow.ResumeSettled
import TcpLayer.Acceptance.SliceFixtures
import TcpSegmentCheck
import LayerTcpAcceptance.Segments

/-! # Examples: the reopen ISN guard

The examples of `TcpLayerTier1.plan_row_reopen_isn_rfc` and
`TcpLayerTier1.challenge_ack_and_tw_reopen_rfc` in `LayerTcpAcceptanceTier1`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

theorem isn_v4_ok (key : Array U8 32#usize) :
    ∃ v, isn key row.incarnation.ends 0#u64 = ok v := by
  simp only [TcpEffect.isn_eq]
  have haddr : addresses_of row.incarnation.ends.network =
      ok (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32),
          fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) := by
    simp only [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4]
    simp [row, v4, lift]
  rw [haddr, bind_ok]
  simp only [row, uncurry_apply_pair, lift, bind_ok]
  obtain ⟨off, hoff⟩ := EndpointsProofs.isn_hash_total key
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16
  rw [hoff, bind_ok]
  exact ⟨_, rfl⟩


theorem ts_offset_v4_ok (key : Array U8 32#usize) :
    ∃ v, ts_offset key row.incarnation.ends = ok v := by
  simp only [TcpEffect.ts_offset_eq]
  have haddr : addresses_of row.incarnation.ends.network =
      ok (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32),
          fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) := by
    simp only [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4]
    simp [row, v4, lift]
  rw [haddr, bind_ok]
  simp only [row, uncurry_apply_pair]
  exact EndpointsProofs.ts_offset_hash_total key
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16
    (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u16


def reopenRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .SynSent,
        isn := .Due,
        send := { row.incarnation.send with iss := 4294967296#u64, una := 4294967296#u64,
                                            «next» := 4294967296#u64, «max» := 4294967296#u64 } },
    reopen := { defReopen with from_tw := true, prev_max := 100#u64 } }


theorem syn_unsent_reopen_wit :
    user.Conn.syn_unsent asRef asMut asRefRuns asMutRuns reopenRow = ok true := by
  simp only [TcpEffect.syn_unsent_eq, TcpEffect.synUnsent]
  simp [reopenRow, row]


theorem plan_row_reopen_wit :
    ∃ okFlag row' built',
      plan_row asRef asMut asRefRuns asMutRuns reopenRow (Array.repeat 32#usize 0#u8) 0#u64 emptyBuilt 0#u64 =
        ok (okFlag, row', built') := by
  simp only [TcpEffect.plan_row_eq]
  rw [TcpEffect.plan_row_clock (show reopenRow.now = 0#u64 from rfl), bind_ok]
  rw [syn_unsent_reopen_wit, bind_ok]
  simp only [↓reduceIte]
  simp only [TcpEffect.seat_syn_iss_eq]
  obtain ⟨iss, hiss⟩ := isn_v4_ok (Array.repeat 32#usize 0#u8)
  have hiss' : isn (Array.repeat 32#usize 0#u8) reopenRow.incarnation.ends 0#u64 = ok iss := hiss
  rw [hiss', bind_ok]
  simp only [reopenRow, ↓reduceIte, TcpEffect.sub0_eq, TcpEffect.wire_eq, TcpEffect.lt32_eq, lift, bind_ok]
  have hiss1 : ∃ iss1 : U32,
      (if (decide (0#u32 < core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64))) &&
          decide (core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64)) < 2147483648#u32)) = true
      then ok iss
      else ok (core.num.U32.wrapping_add (UScalar.cast UScalarTy.U32 (100#u64 &&& 4294967295#u64)) 1#u32)) =
      ok iss1 := by
    by_cases hc : (decide (0#u32 < core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64))) &&
          decide (core.num.U32.wrapping_sub iss
            (UScalar.cast UScalarTy.U32 (core.num.U64.saturating_sub 100#u64 1#u64 &&& 4294967295#u64)) < 2147483648#u32)) = true
    · rw [ite_eq_left hc]; exact ⟨_, rfl⟩
    · rw [ite_eq_right hc]; exact ⟨_, rfl⟩
  obtain ⟨iss1, hiss1_eq⟩ := hiss1
  rw [hiss1_eq, bind_ok]
  obtain ⟨st, hst, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := 4294967296#u64) (y := core.convert.num.FromU64U32.from iss1)
      (by have : (core.convert.num.FromU64U32.from iss1).val = iss1.val :=
            core.convert.num.FromU64U32.from_val_eq iss1
          have : iss1.val < 4294967296 := by scalar_tac
          scalar_tac))
  have hst' : seq.CYCLE + core.convert.num.FromU64U32.from iss1 = ok st := by
    rw [seq.CYCLE_eq]; exact hst
  have hseat : ∀ c : conn.Conn (Slice U8) (Slice assemble.Run),
      c.incarnation.send_cold.urgent_active = false →
      user.Conn.seat_iss asRef asMut asRefRuns asMutRuns c iss1 = ok (TcpEffect.seated c st) :=
    fun c hc => (TcpEffect.seat_iss_effect asRef asMut asRefRuns asMutRuns c iss1 _).mpr (.quiet hst' hc)
  rw [hseat _ ?quiet, bind_ok]
  case quiet => decide +kernel
  simp only [bind_ok, TcpEffect.seated]
  rw [TcpLayerTopTimersOfferRow.resume_wait_unacked rfl rfl, bind_ok]
  have hplan_syn : ∀ (c : conn.Conn (Slice U8) (Slice assemble.Run)),
      c.incarnation.state = .SynSent → c.incarnation.send.next = c.incarnation.send.iss →
      output.Conn.plan asRef asMut asRefRuns asMutRuns c =
        ok (output.Planned.Segment { seq := c.incarnation.send.iss, text := 0#u64, flags := arrive.SYN }) := by
    intro c hst_c hnx
    exact (TcpEffect.plan_effect _ _ _ _ _ _).mpr
      (.syn hst_c (TcpEffect.plan_syn_at_iss _ _ _ _ arrive.SYN hnx) (TcpEffect.segment_or_nothing_eq _))
  rw [hplan_syn _ rfl rfl, bind_ok]
  dsimp only
  rw [ite_eq_right (lt_irrefl (0#u64)), ite_eq_right (lt_irrefl _)]
  have hbuild : ∀ (c : conn.Conn (Slice U8) (Slice assemble.Run)) (pl : output.Plan),
      c.incarnation.recv = row.incarnation.recv → c.recv_buffer = row.recv_buffer →
      c.incarnation.agreed = row.incarnation.agreed → c.incarnation.ends = row.incarnation.ends →
      c.incarnation.ecn = defEcn → c.incarnation.send_cold.urgent_active = false →
      c.incarnation.send_cold.active_ts_offer = .Current → c.reports = defReports →
      pl.flags = arrive.SYN → pl.text = 0#u64 →
      ∃ o, output.Conn.build asRef asMut asRefRuns asMutRuns c pl = ok o := by
    intro c pl hrc hrb hag he _ hsc hts _ hfl htxt
    obtain ⟨w, hw, -⟩ := TcpLayerAcceptable.ok_of_spec
      (window_field_ok asRef asMut asRefRuns asMutRuns c pl.flags (sl []) (by rw [hrb]; rfl) (by rw [hrb]; simp [row])
        (by rw [hag]; simp [row]) (by rw [hrc, hag]; simp only [row]; scalar_tac) (by rw [hrc]; simp [row, seq.LIMIT_eq]))
    have hnf : output.Conn.needs_full_header asRef asMut asRefRuns asMutRuns c pl = ok true := by
      rw [TcpEffect.needs_full_header_val]
      simp only [hfl, arrive.SYN_eq, show (2#u8 &&& 2#u8 != 0#u8) = true from by decide,
        Bool.true_or]
    have hstamps : TcpEffect.optionsStampsOn c = false := by
      unfold TcpEffect.optionsStampsOn
      rw [hag]
      rfl
    have hsynOnly : TcpEffect.optionsSynOnly pl.flags = true := by
      unfold TcpEffect.optionsSynOnly
      rw [hfl, arrive.SYN_eq, arrive.ACK_eq]
      decide
    have hoffer : conn.Conn.syn_timestamp_offer asRef asMut asRefRuns asMutRuns c =
        ok c.settings.offer_timestamps := by
      rewrite [conn.Conn.syn_timestamp_offer_eq]
      rw [hts]
    have hbase : ∃ base, TcpEffect.OptionsBase asRef asMut asRefRuns asMutRuns c pl.flags base := by
      cases hoft : c.settings.offer_timestamps with
      | false =>
        rw [hoft] at hoffer
        exact ⟨_, .no_timestamps hoffer (by simp [hstamps, hsynOnly])⟩
      | true =>
        rw [hoft] at hoffer
        have htsval : conn.Conn.tx_tsval asRef asMut asRefRuns asMutRuns c =
            ok (core.num.U32.wrapping_add (UScalar.cast .U32 (c.now &&& 4294967295#u64))
              c.incarnation.send_cold.ts_offset) := by
          rewrite [conn.Conn.tx_tsval_eq, TcpEffect.wire_eq]
          simp only [bind_ok]
        exact ⟨_, .with_timestamps hoffer (by simp [hstamps, hsynOnly]) htsval⟩
    obtain ⟨base, hbase_run⟩ := hbase
    have hopts_run : TcpEffect.OptionsRun asRef asMut asRefRuns asMutRuns c pl.flags (pl.text > 0#u64)
        { base with
          mss := some (UScalar.cast .U16 c.incarnation.agreed.receive_mss),
          window_scale := TcpEffect.optionsSynWindowScale c pl.flags,
          sack_permitted := TcpEffect.optionsSynSackPermitted c pl.flags } :=
      .syn (by rw [hfl, arrive.SYN_eq]; decide) hbase_run
    have hopts := (TcpEffect.options_effect asRef asMut asRefRuns asMutRuns c pl.flags (pl.text > 0#u64) _).mpr hopts_run
    have hack_run : TcpEffect.OutgoingAck c pl 0#u32 :=
      .no_ack (by rw [hfl, arrive.SYN_eq, arrive.ACK_eq]; decide)
    have hurg_run : TcpEffect.OutgoingUrgent c pl
        (TcpEffect.outgoingBaseFlags c pl) (TcpEffect.outgoingBaseFlags c pl) 0#u16 :=
      .off (by simp [TcpEffect.outgoingUrgentCond, hsc])
    have hseq_ok : seq.wire pl.seq = ok (UScalar.cast .U32 (pl.seq &&& 4294967295#u64)) := by
      rewrite [TcpEffect.wire_eq]
      rfl
    have houtg := (TcpEffect.outgoing_effect asRef asMut asRefRuns asMutRuns c pl w _).mpr
      (.mk hack_run hurg_run hseq_ok hopts)
    obtain ⟨o, ho, -⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpSegmentRfc.header_len_spec v4 _ 0#usize (UScalar.cast UScalarTy.Usize 0#u64))
    have hnet : c.incarnation.ends.network = v4 := by
      rw [he]
      rfl
    have ho' : fictionet_proto_tcp.segment.header_len c.incarnation.ends.network
        { source_port := c.incarnation.ends.local_port,
          destination_port := c.incarnation.ends.remote_port,
          sequence := UScalar.cast .U32 (pl.seq &&& 4294967295#u64),
          acknowledgment := 0#u32,
          flags := TcpEffect.outgoingBaseFlags c pl,
          window := w,
          urgent := 0#u16,
          options :=
            { base with
              mss := some (UScalar.cast .U16 c.incarnation.agreed.receive_mss),
              window_scale := TcpEffect.optionsSynWindowScale c pl.flags,
              sack_permitted := TcpEffect.optionsSynSackPermitted c pl.flags } }
        0#usize (UScalar.cast .Usize pl.text) = ok o := by
      rw [hnet, htxt]
      exact ho
    have hfull := (TcpEffect.full_header_len_effect asRef asMut asRefRuns asMutRuns c pl w
      (UScalar.cast .Usize pl.text) o).mpr (.mk houtg ho')
    cases o with
    | none =>
      exact ⟨none, (TcpEffect.build_effect asRef asMut asRefRuns asMutRuns c pl none).mpr
        (.full_none hw hnf hfull)⟩
    | some hdr =>
      exact ⟨some { plan := pl, header := hdr, window := w },
        (TcpEffect.build_effect asRef asMut asRefRuns asMutRuns c pl _).mpr
          (.full_some hw hnf hfull)⟩
  have hsplit3 : ∀ {α β γ δ : Type} (r : Result α) (f : α → Result (β × γ × δ)),
      (∃ a, r = ok a) → (∀ a, ∃ b c d, f a = ok (b, c, d)) →
      ∃ b c d, (do let a ← r; f a) = ok (b, c, d) := by
    rintro _ _ _ _ _ _ ⟨a, ha⟩ hf; rw [ha, bind_ok]; exact hf a
  refine hsplit3 _ _ (hbuild _ _ rfl rfl rfl rfl rfl (by simp [row, defSendCold, conn.SendCold.EMPTY_eq])
    (by simp [row, defSendCold, conn.SendCold.EMPTY_eq]) rfl rfl rfl) (fun o => ?_)
  cases o <;> exact ⟨_, _, _, rfl⟩


def handoffTimeWaitRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { rowT with incarnation :=
      { rowT.incarnation with
        ack_owed := false,
        timers := { rowT.incarnation.timers with ack := seq.FAR },
        send := { rowT.incarnation.send with
          iss := 0#u64, una := 100#u64, «next» := 100#u64, «max» := 100#u64 } } }


theorem owe_chal_tw_ok :
    ∃ c_chal, conn.Conn.owe_challenge_ack asRef asMut asRefRuns asMutRuns handoffTimeWaitRow = ok c_chal :=
  ⟨_, TcpEffect.owe_challenge_ack_eq asRef asMut asRefRuns asMutRuns handoffTimeWaitRow⟩


end TcpLayerAcceptance
