import CodecMeaning.Checksum.Internet
import CodecMeaning.Checksum.Folding
import Pool
import RttProofs
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Congestion.LossThreshold
import TcpLayer.Effect.Congestion.InitialWindow
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Arrive.EchoesUnsent
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Icmp.Reading
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Effect.Output.WindowField
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpProtoSpec
import TcpWireSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.SackRecovery
import TcpSegment
import TcpSegmentRfc
import WirePrelude
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Conn.UpdateStep
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit
import TcpLayer.Effect.Seq.Constants
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Acceptance.SliceFixtures
import TcpSegmentCheck
import TcpSegmentRfc.Constants

/-! # Examples: segments, calls, arrival and output

The worked segments, rows and hosts the checks in `LayerTcpAcceptance` use:
acceptable segments, the user calls, the arrival, the segment out, the host,
ICMP errors, host dispatch, SYN-SENT and the congestion constants. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-- An empty ACK with sequence number 0: no data, no SYN, no FIN. -/
def emptyAck : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }


/-! ## The user calls (`TcpLayerUser`) -/


/-! ## The arrival -/


/-- Outside TIME-WAIT the FIN-again check leaves the row as it is. -/
theorem time_wait_again_est {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (flags : U8) (seq : U32) (text : Usize)
    (hst : c.incarnation.state = .Established) :
    arrive.Conn.time_wait_again iR iM eR eM c flags seq text = ok c := by
  unfold arrive.Conn.time_wait_again
  rw [hst]
  simp only [bind_ok, TcpLayerArrive.has_fin, TcpLayerArrive.has_syn, uncurry_apply_pair,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [← hst]


theorem arrive_open_refuses {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (L W : U64) (hL : arrive.segment_length sg = ok L)
    (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
    (hacc : arrive.acceptable c.incarnation.recv.next W sg.seq L = ok false)
    (hseq_ne : ∀ w, seq.wire c.incarnation.recv.next = ok w → sg.seq ≠ w)
    (hp_ne : ∀ p, seq.lift_seq c.incarnation.recv.next sg.seq = ok p →
      p ≠ c.incarnation.recv.next ∧ p ≠ core.num.U64.saturating_add c.incarnation.recv.next 1#u64)
    (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = false)
    (hstam : c.incarnation.agreed.stamps = .Off)
    (hst : c.incarnation.state = .Established) :
    ∃ r c', arrive.Conn.arrive_open iR iM eR eM c sg bytes = ok (r, c') := by
  have hgen : ∃ r c', arrive.Conn.arrive_open_general iR iM eR eM c sg bytes = ok (r, c') := by
    rw [TcpEffect.arrive_open_general_eq]
    obtain ⟨p, hp, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.incarnation.recv.next sg.seq hB2)
    obtain ⟨hne0, hne1⟩ := hp_ne p hp
    have huns : user.Conn.syn_ack_unsent iR iM eR eM c = ok false := by
      simp only [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent, hst]
    have hpaws : arrive.Conn.paws_rejects iR iM eR eM c sg = ok false := by
      rw [TcpLayerArrive.paws_rejects_eq, hrst, hstam]
      rfl
    let r : TcpEffect.OpenReads :=
      ⟨false, L, false, W, false, p, (TcpProtoSpec.Flags.ofNat sg.flags.val).syn,
        (TcpProtoSpec.Flags.ofNat sg.flags.val).ack, false⟩
    have checks : TcpEffect.OpenChecks iR iM eR eM c sg r :=
      ⟨(by rw [TcpLayerArrive.has_rst, hrst]), huns,
        hL, hpaws, hW, hacc, hp, TcpLayerArrive.has_syn _, TcpLayerArrive.has_ack _,
        (by rw [TcpLayerArrive.has_urg, hurg])⟩
    have rejected : r.rejected c.incarnation.recv.next = true := by
      simp [r, TcpEffect.OpenReads.rejected, TcpEffect.OpenReads.pawsHit,
        TcpEffect.OpenReads.zeroWindow, hne0, hne1]
    let pRes := TcpEffect.invalidAckPacedRow c (r.pacedLength c.incarnation.state)
    let challenge : conn.Conn B E := if pRes.1 then pRes.2 else TcpEffect.ackOwed pRes.2
    have hch_st : challenge.incarnation.state = .Established := by
      dsimp only [challenge, pRes, TcpEffect.invalidAckPacedRow, TcpEffect.ackOwed]
      split <;> (try split) <;> exact hst
    have same : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg = ok challenge :=
      TcpLayerArrive.crossing_arrived_inactive iR iM eR eM challenge sg (Or.inl (by rw [hch_st]; intro h; cases h))
    have tw := time_wait_again_est iR iM eR eM challenge sg.flags sg.seq sg.text hch_st
    refine ⟨.None, challenge, (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes _ _
      false _ _).mpr ?_⟩
    have pacing := TcpEffect.invalid_ack_paced_eq iR iM eR eM c (r.pacedLength c.incarnation.state)
    have retry := TcpEffect.retry_passive_syn_of_other_state iR iM eR eM c sg r.lifted r.pawsHit r.unsent
      (by rw [hst]; intro h; cases h)
    by_cases mask : pRes.1 = false ∧ sg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ||| arrive.ACK
    · exact .unacceptable checks rejected retry pacing rfl (.crossing rfl mask same tw)
    · exact .unacceptable checks rejected retry pacing rfl (.outside rfl mask tw)
  unfold arrive.Conn.arrive_open
  rw [hst]
  simp only [lift, bind_ok, uncurry_apply_pair]
  have hw : seq.wire c.incarnation.recv.next = ok (UScalar.cast .U32 (c.incarnation.recv.next &&& 4294967295#u64)) :=
    TcpEffect.wire_eq _
  rw [hw, bind_ok]
  have hne : (sg.seq = UScalar.cast .U32 (c.incarnation.recv.next &&& 4294967295#u64)) = False := by
    simp [hseq_ne _ hw]
  simp only [hne, decide_false]
  cases hc_fin : c.incarnation.send.fin <;> cases hc_idle : c.incarnation.idle <;> cases hc_st : c.incarnation.agreed.stamps <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hrew : { c with incarnation := { c.incarnation with state := .Established, idle := c.incarnation.idle, agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps }, send := { c.incarnation.send with fin := c.incarnation.send.fin } } } = c := by
      rw [← hst]
    rw [← hc_fin, ← hc_idle, ← hc_st, hrew, TcpLayerArrive.paws_rejects_fields_eq, bind_ok]
    exact hgen


theorem seg_of_ok (d : fictionet_proto_tcp.segment.Decoded) (len : Usize)
    (h : 4 * d.fields.data_offset.val ≤ len.val) : arrive.seg_of d len ⦃ _ => True ⦄ := by
  unfold arrive.seg_of
  have hd := d.fields.data_offset.hBounds
  step*
  have hi : i.val = d.fields.data_offset.val := by
    rw [i_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    have : d.fields.data_offset.val < 256 := by simpa using hd
    have : 256 ≤ 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    omega
  split <;> (simp only [bind_ok]; step*)


/-- `row` takes the octets `ackBytes`: the arrival completes. -/
theorem witness_arrive : ∃ (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn (Slice U8) (Slice assemble.Run)),
    fictionet_proto_tcp.segment.decode v4 (sl ackBytes) = ok (.Ok d) ∧
    arrive.seg_of d (Slice.len (sl ackBytes)) = ok sg ∧
    arrive.Conn.arrive_open asRef asMut asRefRuns asMutRuns row sg (sl ackBytes) = ok (reply, c') := by
  obtain ⟨r, hr, hm⟩ := TcpSegmentRfc.decode_rfc v4 (sl ackBytes)
  have hdec := ack_decodes
  simp only [v4] at hm hr ⊢
  rw [hdec] at hm
  rcases r with d | e
  · obtain ⟨hh, -⟩ := hm
    have hoff : d.fields.data_offset.val = 5 := by
      have := congrArg TcpProtoSpec.Header.dataOffset hh; simpa [ackSeg] using this.symm
    have hlen : (Slice.len (sl ackBytes)).val = 20 := by simp [sl, ackBytes]
    obtain ⟨sg, hsg, -⟩ := TcpLayerAcceptable.ok_of_spec (seg_of_ok d _ (by rw [hoff, hlen]))
    obtain ⟨gseq, gack, gfl, -, gat, gtext, -, gst⟩ := TcpLayerArrive.seg_of_facts d _ sg hsg
    rw [hlen, hoff] at gtext
    have hseq0 : sg.seq.val = 0 := by
      have := congrArg TcpProtoSpec.Header.seq hh
      simp only [ackSeg] at this
      have e := congrArg UInt32.toNat this
      rw [gseq]
      rw [TcpLayerArrive.ofNat32] at e
      have := d.fields.sequence.hBounds
      simp at this e
      omega
    have hfl : TcpProtoSpec.Flags.ofNat sg.flags.val = TcpProtoSpec.Flags.ofNat 16 := by
      have := congrArg TcpProtoSpec.Header.flags hh
      simp only [ackSeg] at this
      rw [gfl]; exact this.symm
    obtain ⟨L, hL, hLv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerArrive.segment_length_spec sg (by omega))
    rw [hfl] at hLv
    have hL0 : L.val = 0 := by rw [hLv, gtext]; decide
    obtain ⟨W, hW, hWv⟩ := TcpLayerArrive.receive_window_eq asRef asMut asRefRuns asMutRuns row
    have hW0 : W.val = 0 := by rw [hWv]; rfl
    have hacc := TcpLayerAcceptable.acceptable_rfc row.incarnation.recv.next W sg.seq L ackSeg (by decide)
      (by decide) (by rw [hW0]; decide) (by rw [hL0]; decide) (by rw [hseq0]; rfl)
      (by rw [hL0]; decide)
    rw [hW0] at hacc
    have hf : TcpProtoSpec.acceptableWith true true (UInt32.ofNat row.incarnation.recv.next.val) 0 ackSeg = false := by
      decide +kernel
    rw [hf] at hacc
    have hseq_ne : ∀ w, seq.wire row.incarnation.recv.next = ok w → sg.seq ≠ w := by
      intro w hw heq
      have h1 := TcpLayerSegmentOut.wire_val row.incarnation.recv.next w hw
      have h2 := congrArg UScalar.val heq
      rw [hseq0, h1] at h2
      simp [row] at h2
    have hp_ne : ∀ p, seq.lift_seq row.incarnation.recv.next sg.seq = ok p →
        p ≠ row.incarnation.recv.next ∧ p ≠ core.num.U64.saturating_add row.incarnation.recv.next 1#u64 := by
      intro p hp
      obtain ⟨p', hp', hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row.incarnation.recv.next sg.seq (by simp [row]))
      have hp_eq : p' = p := TcpLayerScoreboard.ok_inj (hp'.symm.trans hp)
      subst hp_eq
      rw [hseq0] at hpv
      have hlv : TcpLayerAcceptable.lifted row.incarnation.recv.next.val 0 = 4294967296 := by decide
      rw [hlv] at hpv
      have hsat : (core.num.U64.saturating_add row.incarnation.recv.next 1#u64).val = 4294967298 := by
        rw [core.num.U64.saturating_add_val_eq]; simp only [row]; scalar_tac
      constructor
      · intro h; have := congrArg UScalar.val h; simp [row] at this; omega
      · intro h; have := congrArg UScalar.val h; omega
    obtain ⟨r, c', ho⟩ := arrive_open_refuses asRef asMut asRefRuns asMutRuns row sg (sl ackBytes) L W hL hW hacc hseq_ne hp_ne
      (by simp [row]) (by rw [hfl]; decide) (by rw [hfl]; decide) rfl rfl
    exact ⟨d, sg, r, c', hr, hsg, ho⟩
  · exact hm.elim



/-! ## The segment out -/


theorem plan_T : output.Conn.plan asRef asMut asRefRuns asMutRuns rowT = ok (.Segment ackPlan) := by
  have same : TcpEffect.ackPlan rowT = ackPlan := by
    unfold TcpEffect.ackPlan
    rw [TcpEffect.emptySeqOf_idle (by rfl)]
    simp [rowT, rowA, ackPlan, arrive.ACK_eq]
  rw [← same]
  exact (TcpEffect.plan_effect _ _ _ _ _ _).mpr
    (.ack (by simp [TcpEffect.AckOnly, rowT])
      ((TcpEffect.plan_ack_effect _ _ _ _ _ _).mpr
        (.owed (by simp [rowT, rowA]) (by simp [TcpEffect.BeforeSync, rowT])))
      (TcpEffect.segment_or_nothing_eq _))


theorem window_offered_near_limit_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (room : U64)
    (hsh : c.incarnation.agreed.receive_shift.val < 64)
    (hn : c.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    conn.Conn.window_offered_near_limit iR iM eR eM c room ⦃ _ => True ⦄ := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  rw [hlim] at hn
  (rewrite [conn.Conn.window_offered_near_limit_eq]; simp only [TcpEffect.min64_eq, TcpEffect.lesser]; rewrite [seq.LIMIT_eq])
  step*
  split <;> (simp only [lift, bind_ok]; step*)


theorem window_field_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (f : U8) (st : Slice U8)
    (hst : iR.as_ref c.recv_buffer.storage = ok st) (hl : c.recv_buffer.len.val ≤ st.length)
    (hsh : c.incarnation.agreed.receive_shift.val < 64)
    (hk : c.incarnation.recv.edge.val - c.incarnation.recv.next.val + c.incarnation.agreed.send_mss.val ≤ U64.max)
    (hn : c.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    output.Conn.window_field iR iM eR eM c f ⦃ _ => True ⦄ := by
  obtain ⟨rm, hrm, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.sub_spec (x := Slice.len st) (y := c.recv_buffer.len)
      (by simpa only [Slice.len_val] using hl))
  have hwo_spec : conn.Conn.window_offered iR iM eR eM c ⦃ _ => True ⦄ := by
    simp only [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq,
      TcpEffect.room_query_eq, conn.Conn.update_step_eq, TcpEffect.capacity_eq hst, TcpEffect.sub0_eq]
    simp only [bind_ok, hst]
    rw [hrm, bind_ok]
    simp only [bind_ok]
    split
    · simp only [WP.spec_ok]
    · obtain ⟨half, hhalf, -⟩ := TcpLayerAcceptable.ok_of_spec
        (core.num.Usize.div_ceil.spec (Slice.len st) 2#usize (by decide))
      rw [hhalf, bind_ok]
      simp only [lift, bind_ok]
      obtain ⟨step, hstep, hstepv⟩ :=
        TcpEffect.min64_exists (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
      rw [hstep, bind_ok]
      have hkept_val : (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val =
          c.incarnation.recv.edge.val - c.incarnation.recv.next.val :=
        RttProofs.saturating_sub_u64_val c.incarnation.recv.edge c.incarnation.recv.next
      have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      have hu64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
      obtain ⟨sum, hsum, -⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next)
          (y := step) (by
            have : step.val ≤ c.incarnation.agreed.send_mss.val := by
              rw [hstepv]; exact Nat.min_le_right _ _
            rw [hkept_val, hmax64]; rw [hu64] at hk; omega))
      rw [hsum, bind_ok]
      split
      · obtain ⟨i2, hi2, hi2v, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
        have hsz64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
          rw [UScalar.size_def]; simp [UScalarTy.numBits]
        have hi2_val : i2.val = 2147483648 := by rw [hi2v, hsz64]; decide
        have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
        obtain ⟨i3, hi3, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.sub_spec (x := seq.LIMIT) (y := i2) (by rw [hi2_val, hlim_val]; decide))
        rw [hi2, bind_ok, hi3, bind_ok]
        split
        · exact window_offered_near_limit_ok iR iM eR eM c (UScalar.cast .U64 rm) hsh hn
        · simp only [WP.spec_ok]
      · simp only [WP.spec_ok]
  obtain ⟨offered, hwo, -⟩ := TcpLayerAcceptable.ok_of_spec hwo_spec
  by_cases hsyn : (f &&& arrive.SYN) = 0#u8
  · obtain ⟨shifted, hsh_ok, -⟩ := TcpLayerAcceptable.ok_of_spec
      (U64.ShiftRight_spec offered c.incarnation.agreed.receive_shift hsh)
    have roomRead : ∃ room, conn.Conn.room iR iM eR eM c = ok room := by
      rw [conn.Conn.room_eq, TcpEffect.room_eq hst, hrm, bind_ok]
      exact ⟨_, rfl⟩
    obtain ⟨_, choice⟩ := TcpEffect.tryRoundedWindow_total iR iM eR eM c
      (TcpEffect.lesser shifted 65535#u64) hsh roomRead
    have hw := (TcpEffect.window_field_effect iR iM eR eM c f _).mpr
      (.scaled hsyn hwo hsh_ok (TcpEffect.min64_eq shifted 65535#u64) choice)
    rw [hw]
    simp only [WP.spec_ok]
  · have hw : output.Conn.window_field iR iM eR eM c f =
        ok (UScalar.cast .U16 (TcpEffect.lesser offered 65535#u64)) :=
      (TcpEffect.window_field_effect iR iM eR eM c f _).mpr
        (.syn hsyn hwo (TcpEffect.min64_eq offered 65535#u64))
    rw [hw]
    simp only [WP.spec_ok]


theorem options_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (f : U8) (has_text : Bool)
    (hs : c.incarnation.agreed.stamps = .Off) (hsk : c.incarnation.agreed.sack = .Off) (hf : f &&& arrive.SYN = 0#u8) :
    output.Conn.options iR iM eR eM c f has_text = fictionet_proto_tcp.segment.Summary.absent := by
  have hstamps : TcpEffect.optionsStampsOn c = false := by
    unfold TcpEffect.optionsStampsOn
    rw [hs]
  have hsynOnly : TcpEffect.optionsSynOnly f = false := by
    unfold TcpEffect.optionsSynOnly
    simp [hf]
  have hbase : TcpEffect.OptionsBase iR iM eR eM c f TcpEffect.optionsAbsent :=
    .no_timestamps (TcpLayerUser.syn_timestamp_offer_readback iR iM eR eM c)
      (by simp [hstamps, hsynOnly])
  have hnot_syn : ((f &&& arrive.SYN) != 0#u8) = false := by simp [hf]
  have hrun : TcpEffect.OptionsRun iR iM eR eM c f has_text TcpEffect.optionsAbsent := by
    by_cases htry : TcpEffect.optionsTrySack c f = true
    · refine .sack_zero_cap hnot_syn hbase htry
        (TcpEffect.sack_blocks_cap_eq iR iM eR eM c has_text) ?_
      have hval : (TcpEffect.sackBlocksCapValue c has_text).val = 0 := by
        rw [TcpEffect.sackBlocksCapValue_val]
        simp [TcpEffect.sackBlocksCapNat, hsk]
      have hzero : TcpEffect.sackBlocksCapValue c has_text = 0#usize := UScalar.eq_of_val_eq hval
      intro hgt
      rw [hzero] at hgt
      exact absurd hgt (Nat.lt_irrefl _)
    · exact .no_sack hnot_syn hbase (Bool.eq_false_iff.mpr htry)
  have habs : ok TcpEffect.optionsAbsent = fictionet_proto_tcp.segment.Summary.absent := by
    unfold TcpEffect.optionsAbsent; rewrite [fictionet_proto_tcp.segment.Summary.absent_eq]
    rfl
  rw [← habs]
  exact (TcpEffect.options_effect iR iM eR eM c f has_text TcpEffect.optionsAbsent).mpr hrun


theorem needs_full_header_T :
    output.Conn.needs_full_header asRef asMut asRefRuns asMutRuns rowT ackPlan = ok false := by
  rw [TcpEffect.needs_full_header_val]
  simp only [rowT, rowA, ackPlan, arrive.SYN_eq, conn.COLD_TX_eq, Result.ok.injEq]
  decide


theorem build_T : ∃ w, output.Conn.build asRef asMut asRefRuns asMutRuns rowT ackPlan =
    ok (some { plan := ackPlan, header := 20#usize, window := w }) := by
  obtain ⟨w, hw, -⟩ := TcpLayerAcceptable.ok_of_spec
    (window_field_ok asRef asMut asRefRuns asMutRuns rowT ackPlan.flags (sl []) rfl (by simp [rowT, rowA])
      (by simp [rowT, rowA]) (by simp only [rowT, rowA]; scalar_tac) (by simp [rowT, rowA, seq.LIMIT_eq]))
  refine ⟨w, ?_⟩
  have h3 : UScalar.cast UScalarTy.Usize (0#u64 : U64) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have hhdr : TcpEffect.buildFastHeader rowT.incarnation.agreed.stamps = 20#usize := by
    simp [rowT, rowA, TcpEffect.buildFastHeader]
  have hcap : TcpEffect.buildFastCap rowT.incarnation.agreed.stamps = 65495#usize := by
    simp [rowT, rowA, TcpEffect.buildFastCap]
  have hrun : TcpEffect.BuildRun asRef asMut asRefRuns asMutRuns rowT ackPlan
      (some { plan := ackPlan, header := 20#usize, window := w }) :=
    hhdr ▸ TcpEffect.BuildRun.fast hw needs_full_header_T
      (by rw [hcap]; simp only [ackPlan, h3]; decide)
  exact (TcpEffect.build_effect asRef asMut asRefRuns asMutRuns rowT ackPlan _).mpr hrun


theorem write_T (w : U16) : ∃ out',
    output.Conn.write asRef asMut asRefRuns asMutRuns rowT { plan := ackPlan, header := 20#usize, window := w }
      (sl (List.replicate 20 0#u8)) = ok (true, out') := by
  let b : output.Built := { plan := ackPlan, header := 20#usize, window := w }
  let buf : Slice U8 := sl (List.replicate 20 0#u8)
  have h3 : (UScalar.cast UScalarTy.Usize (0#u64 : U64)) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have htxt : TcpEffect.writeText b = 0#usize := h3
  have h4 : (20#usize : Usize) + 0#usize = ok 20#usize := by
    obtain ⟨z, hz, hzv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 20#usize) (y := 0#usize) (by scalar_tac))
    rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hzv))
  have hlen_ok : b.header + TcpEffect.writeText b = ok 20#usize := by
    change (20#usize : Usize) + TcpEffect.writeText b = ok 20#usize
    rw [htxt]; exact h4
  have hlen_eq : Slice.len buf = 20#usize := by
    apply UScalar.eq_of_val_eq; simp [buf, sl]
  have hack_flag : (b.plan.flags &&& arrive.ACK != 0#u8) = true := by
    simp only [b, ackPlan, arrive.ACK_eq]; decide
  have hwire_ack : seq.wire rowT.incarnation.recv.next = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [rowT, rowA]
    exact congrArg ok (by decide)
  have hack_run : TcpEffect.OutputWriteAck rowT b.plan 1#u32 := .ack hack_flag hwire_ack
  have hts_run : TcpEffect.OutputWriteTimestamps asRef asMut asRefRuns asMutRuns rowT none :=
    .off (by simp [rowT, rowA])
  have hwire_seq : seq.wire b.plan.seq = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [b, ackPlan]
    exact congrArg ok (by decide)
  obtain ⟨⟨s1, back⟩, hs1, -, hs1l, hback⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize }
      buf (by simp [buf, sl, Slice.length]))
  have hs1_idx : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) buf { «end» := b.header } = ok (s1, back) := by
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]; exact hs1
  have hs1len : s1.length = 20 := by simpa using hs1l
  have hbeg_ok : ∃ sum s2, fictionet_proto_tcp.segment.begin_established 6#u64 65515#usize 0#u16 0#u16
      1#u32 1#u32 16#u8 w none s1 0#usize = ok (some sum, s2) := by
    unfold fictionet_proto_tcp.segment.begin_established
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_ok, lift]
    have hne : (Slice.len s1 != 20#usize || decide (65515#usize < 20#usize)) = false := by
      have hlen : Slice.len s1 = 20#usize := UScalar.eq_of_val_eq (by simpa using hs1len)
      rw [hlen]; decide
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : (65515#usize : Usize) - 20#usize = ok 65495#usize := by
      obtain ⟨z, hz, hzv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.sub_spec (x := 65515#usize) (y := 20#usize) (by decide))
      rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hzv))
    rw [hsub, bind_ok]
    have hlt0 : ¬ (65495#usize : Usize) < 0#usize := by decide
    simp only [hlt0, ↓reduceIte]
    have hfrom16 : ∀ x : U16, (core.convert.num.FromU64U16.from x).val = x.val :=
      core.convert.num.FromU64U16.from_val_eq
    have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val :=
      core.convert.num.FromU64U32.from_val_eq
    have hfrom8 : ∀ x : U8, (core.convert.num.FromU64U8.from x).val = x.val :=
      core.convert.num.FromU64U8.from_val_eq
    have hw_lt : w.val < 65536 := by scalar_tac
    have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hsz64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
      rw [UScalar.size_def]; simp [UScalarTy.numBits]
    obtain ⟨w1, hw1, hw1v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U16.from 0#u16) 48#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hw1_0 : w1.val = 0 := by rw [hw1v, hfrom16, hsz64]; decide
    obtain ⟨w2, hw2, hw2v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U16.from 0#u16) 32#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hw2_0 : w2.val = 0 := by rw [hw2v, hfrom16, hsz64]; decide
    have h11 : (20#usize : Usize) / 4#usize = ok 5#usize := by
      obtain ⟨z, hz, hzv⟩ := UScalar.div_spec 20#usize (y := 4#usize) (by decide)
      rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hzv))
    obtain ⟨a1, ha1, ha1v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := w1) (y := w2) (by rw [hw1_0, hw2_0, hmax64]; omega))
    obtain ⟨a2, ha2, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := a1) (y := core.convert.num.FromU64U32.from 1#u32) (by rw [ha1v, hw1_0, hw2_0, hfrom32, hmax64]; decide))
    obtain ⟨h1s, hh1s, hh1v⟩ := TcpLayerAcceptable.ok_of_spec (TcpSegmentRfc.put64_spec s1 0#usize a2 (by simp [hs1len]))
    have hh1l : h1s.length = 20 := by
      show h1s.val.length = 20
      rw [hh1v, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes, Slice.length] at *; omega)]; exact hs1len
    obtain ⟨b1, hb1, hb1v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U32.from 1#u32) 32#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hb1_v : b1.val = 4294967296 := by rw [hb1v, hfrom32, hsz64]; decide
    have h5u64 : (UScalar.cast UScalarTy.U64 (5#usize : Usize)).val = 5 := by rw [TcpLayerArrive.cast_usize_u64]; rfl
    obtain ⟨b2, hb2, hb2v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U64 (5#usize : Usize)) 28#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hb2_v : b2.val = 1342177280 := by rw [hb2v, h5u64, hsz64]; decide
    obtain ⟨b3, hb3, hb3v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := b1) (y := b2) (by rw [hb1_v, hb2_v, hmax64]; omega))
    obtain ⟨b4, hb4, hb4v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU64U8.from 16#u8) 16#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hb4_v : b4.val = 1048576 := by rw [hb4v, hfrom8, hsz64]; decide
    obtain ⟨b5, hb5, hb5v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := b3) (y := b4) (by rw [hb3v, hb1_v, hb2_v, hb4_v, hmax64]; omega))
    obtain ⟨b6, hb6, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := b5) (y := core.convert.num.FromU64U16.from w) (by rw [hb5v, hb3v, hb1_v, hb2_v, hb4_v, hfrom16, hmax64]; omega))
    obtain ⟨h2s, hh2s, hh2v⟩ := TcpLayerAcceptable.ok_of_spec (TcpSegmentRfc.put64_spec h1s 8#usize b6 (by simp [hh1l]))
    have hh2l : h2s.length = 20 := by
      show h2s.val.length = 20
      rw [hh2v, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes, Slice.length] at *; omega)]; exact hh1l
    obtain ⟨h3s, hh3s, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpSegmentRfc.put32_spec h2s 16#usize 0#u32 (by simp [hh2l]))
    have h20u64 : (UScalar.cast UScalarTy.U64 (20#usize : Usize)).val = 20 := by rw [TcpLayerArrive.cast_usize_u64]; rfl
    obtain ⟨c1, hc1, hc1v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 6#u64) (y := UScalar.cast .U64 (20#usize : Usize)) (by rw [h20u64, hmax64]; decide))
    obtain ⟨c2, hc2, hc2v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c1) (y := core.convert.num.FromU64U32.from 1#u32) (by rw [hc1v, h20u64, hfrom32, hmax64]; decide))
    obtain ⟨c3, hc3, hc3v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c2) (y := core.convert.num.FromU64U32.from 1#u32) (by rw [hc2v, hc1v, h20u64, hfrom32, hmax64]; decide))
    obtain ⟨c4, hc4, hc4v, _⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U64 (5#usize : Usize)) 12#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hc4_v : c4.val = 20480 := by rw [hc4v, h5u64, hsz64]; decide
    obtain ⟨c5, hc5, hc5v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c4) (y := core.convert.num.FromU64U8.from 16#u8) (by rw [hc4_v, hfrom8, hmax64]; decide))
    obtain ⟨c6, hc6, hc6v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c3) (y := c5) (by rw [hc3v, hc2v, hc1v, hc5v, h20u64, hfrom32, hc4_v, hfrom8, hmax64]; decide))
    obtain ⟨c7, hc7, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := c6) (y := core.convert.num.FromU64U16.from w) (by rw [hc6v, hc3v, hc2v, hc1v, hc5v, h20u64, hfrom32, hc4_v, hfrom8, hfrom16, hmax64]; simp; omega))
    obtain ⟨sm, hsm, -⟩ := TcpLayerAcceptable.ok_of_spec (CodecMeaning.of_total_spec c7)
    simp only [hw1, hw2, ha1, ha2, hh1s, hb1, h11, hb2, hb3, hb4, hb5, hb6, hh2s, hh3s, h4,
      hc1, hc2, hc3, hc4, hc5, hc6, hc7, bind_ok]
    exact ⟨sm, h3s, by
      show (do let i33 ← fictionet_codec.checksum.Internet.of_total c7; ok (some i33, h3s)) = ok (some sm, h3s)
      rw [hsm, bind_ok]⟩
  obtain ⟨sum, s2, hbeg⟩ := hbeg_ok
  have hbeg' : fictionet_proto_tcp.segment.begin_established
      rowT.incarnation.tx_base_sum rowT.incarnation.tx_max_len
      rowT.incarnation.ends.local_port rowT.incarnation.ends.remote_port
      1#u32 1#u32 b.plan.flags b.window none s1 (TcpEffect.writeText b) = ok (some sum, s2) := by
    rw [htxt]
    simpa only [rowT, rowA, b, ackPlan] using hbeg
  have hhdr_run : TcpEffect.OutputWriteHeader asRef asMut asRefRuns asMutRuns rowT b buf (some sum, back s2) :=
    .established needs_full_header_T hack_run hts_run hwire_seq hs1_idx hbeg'
  have hbl : (back s2).length = 20 := by
    show (back s2).val.length = 20
    have hb' : ∀ s', (back s').val = buf.val.setSlice! 0 s'.val := hback
    rw [hb', List.length_setSlice!]; simp [buf, sl]
  obtain ⟨⟨s5, back2⟩, hs5, -, hs5l, -⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize } (back s2)
      (by simp [hbl]))
  have hs5_idx : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) (back s2) { «end» := b.header } = ok (s5, back2) := by
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]; exact hs5
  obtain ⟨v, hv, -⟩ := TcpLayerAcceptable.ok_of_spec (CodecMeaning.value_spec sum)
  obtain ⟨s6, hs6, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpSegmentRfc.put16_spec s5 16#usize v (by simp only at hs5l; rw [hs5l]; simp))
  have hseal : fictionet_proto_tcp.segment.seal s5 sum = ok s6 := by
    unfold fictionet_proto_tcp.segment.seal
    rw [hv, bind_ok, hs6]
  have htail_run : TcpEffect.OutputWriteTail asRef asMut asRefRuns asMutRuns rowT b (back s2) sum (back2 s6) :=
    .empty_text htxt hs5_idx hseal
  refine ⟨back2 s6, ?_⟩
  exact (TcpEffect.output_write_effect asRef asMut asRefRuns asMutRuns rowT b buf (true, back2 s6)).mpr
    (.written hlen_ok hlen_eq hhdr_run htail_run)


/-- The plan, header and octets of `rowT`'s ACK, which complete. -/
theorem witness_out : ∃ (b : output.Built) (out' : Slice U8),
    output.Conn.build asRef asMut asRefRuns asMutRuns rowT ackPlan = ok (some b) ∧
    output.Conn.write asRef asMut asRefRuns asMutRuns rowT b (sl (List.replicate 20 0#u8)) = ok (true, out') := by
  obtain ⟨w, hb⟩ := build_T
  obtain ⟨out', hw⟩ := write_T w
  exact ⟨{ plan := ackPlan, header := 20#usize, window := w }, out', hb, hw⟩


theorem pseudo_const_v4_zero : fictionet_proto_tcp.segment.pseudo_const v4 = ok 6#u64 := by
  unfold fictionet_proto_tcp.segment.pseudo_const v4; rewrite [fictionet_proto_tcp.segment.PROTOCOL_eq]
  simp only [lift, bind_ok]
  have h1 : UScalar.cast UScalarTy.U64 (0#u32 : U32) = 0#u64 := UScalar.eq_of_val_eq (by simp)
  have h2 : UScalar.cast UScalarTy.U64 (6#u8 : U8) = 6#u64 := UScalar.eq_of_val_eq (by simp)
  rw [h1, h2]
  obtain ⟨a, ha, hav⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#u64) (y := 0#u64) (by scalar_tac))
  have ha0 : a = 0#u64 := UScalar.eq_of_val_eq (by simpa using hav)
  rw [ha, ha0, bind_ok]
  obtain ⟨b, hb, hbv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#u64) (y := 6#u64) (by scalar_tac))
  rw [hb]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hbv))


theorem rowT_hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const rowT.ends.network = ok pc ∧
    rowT.tx_base_sum.val = pc.val + rowT.ends.local_port.val + rowT.ends.remote_port.val :=
  ⟨6#u64, pseudo_const_v4_zero, by simp [rowT, rowA, conn.Conn.tx_base_sum, conn.Conn.ends]⟩


theorem rowT_hml : fictionet_proto_tcp.segment.max_segment_len rowT.ends.network = ok rowT.tx_max_len := by
  simp [rowT, rowA, v4, fictionet_proto_tcp.segment.max_segment_len]


/-- `rowT` owes no lost segment, so `segment_out_rfc` asks nothing of its
scoreboard. -/
theorem rowT_not_lost : rowT.resend = conn.Resend.Lost →
    ∃ lw : PoolProofs.Lawful asRefRuns asMutRuns,
      TcpProtoSpec.SackRecovery.Apart
        (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take rowT.sacked.len.val (lw.view rowT.sacked.rows).val)) ∧
      ∀ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take rowT.sacked.len.val (lw.view rowT.sacked.rows).val),
        r.2 ≤ rowT.send.max.val := by
  intro h
  simp [rowT, rowA] at h


/-- The scoreboard facts `segment_out_rfc` asks for while lost segments
are owed hold together: on the example connection of
`TcpLayerSackRecovery` (`resend = Lost`, one run `[12, 20)`, `max = 24`),
where `plan_lost` answers a segment. -/
theorem lost_hypothesis_holds (c0 : conn.Conn (Slice U8) (Slice assemble.Run)) :
    (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).resend = conn.Resend.Lost ∧
    (∃ pl, output.Conn.plan_lost TcpLayerSackRecovery.bufRef TcpLayerSackRecovery.bufMut
      TcpLayerSackRecovery.runsRef TcpLayerSackRecovery.runsMut
      (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64) = ok (some pl)) ∧
    ∃ lw : PoolProofs.Lawful TcpLayerSackRecovery.runsRef TcpLayerSackRecovery.runsMut,
      TcpProtoSpec.SackRecovery.Apart
        (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.len.val
            (lw.view (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.rows).val)) ∧
      ∀ r ∈ List.map (fun r : assemble.Run => (r.start.val, r.end.val))
          (List.take (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.len.val
            (lw.view (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).sacked.rows).val),
        r.2 ≤ (TcpLayerSackRecovery.exConn c0 conn.Resend.Lost 8#u64).send.max.val :=
  ⟨rfl, TcpLayerSackRecovery.witness_plan_lost c0, TcpLayerSackRecovery.runsLawful,
    TcpLayerSackRecovery.ex_apart c0 _ _,
    fun r hr => (TcpLayerSackRecovery.ex_within c0 _ _ r hr).2⟩


/-! ## The host (`TcpLayerHost`) -/


/-- A valid IPv4 packet with protocol TCP and an empty payload. TCP must
reject the short segment. -/
def shortTcpPacket : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 20#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8,
    0x8E#u8, 0xAD#u8, 192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, 2#u8]


def unicastNetwork : fictionet_proto_tcp.segment.Network := .V4 0xC0000201#u32 0xC6336402#u32


def plainDatagram : fictionet_interface_datagrams.Datagram (Slice U8) :=
  { packet := sl shortTcpPacket, endpoints := .V4 0xC0000201#u32 0xC6336402#u32,
    traffic_class := 0#u8, delivery := .Unicast, source_class := .Unicast,
    start := 20#u32, «end» := 20#u32, specific := .Destination, link := .Unicast,
    reply_allowed := true, directed_broadcast := false, source_directed_broadcast := false,
    from_outside := true, source_anycast := false, options_start := 20#u8, options_apart := 0#u16 }


/-- A SYN with no options, ports 1 and 2. -/
def synSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 2, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }


/-- A SYN from 192.0.2.1 to the multicast group 224.0.0.1. -/
def toGroup : fictionet_proto_tcp.segment.Network := .V4 0xC0000201#u32 0xE0000001#u32


def groupSynPacket : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 40#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8,
    0xD8#u8, 0xCD#u8, 192#u8, 0#u8, 2#u8, 1#u8, 224#u8, 0#u8, 0#u8, 1#u8,
    0#u8, 1#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0x50#u8, 2#u8, 0#u8, 0#u8, 0x0D#u8, 0xDD#u8, 0#u8, 0#u8]


def groupSynDatagram : fictionet_interface_datagrams.Datagram (Slice U8) :=
  { plainDatagram with
    packet := sl groupSynPacket,
    endpoints := .V4 0xC0000201#u32 0xE0000001#u32, «end» := 40#u32,
    delivery := .Multicast, link := .Multicast, reply_allowed := false }


def groupSyn : TcpProtoSpec.Segment :=
  { synSeg with header := { synSeg.header with checksum := 0x0DDD } }


/-! ## ICMP errors (`TcpLayerIcmp`) -/


def quenchMsg : fictionet_interface_datagrams.IcmpMessage :=
  { kind := 4#u8, code := 0#u8, rest := Std.Array.repeat 4#usize 0#u8 }


def quenchErr : TcpProtoSpec.IcmpError Unit where
  ipv6 := false
  messageLength := 8
  type := 4
  code := 0
  rest := [0, 0, 0, 0]
  protocol := 6
  quotedSource := .v4 0
  quotedDestination := .v4 0
  quotedTotalLength := 0
  quotedHeaderLength := 20
  quoted := []
  message := ()


theorem quench_reading : icmp.reading quenchMsg false = ok .Quench := by
  exact (TcpEffect.reading_effect quenchMsg false .Quench).mpr (.quench (kind := rfl))


theorem quench_kept :
    icmp.Conn.icmp_error_with_quote asRef asMut asRefRuns asMutRuns row quenchMsg false 0#u32 0#u16 0#u16 =
      ok (.Kept, row) := by
  exact (TcpEffect.icmp_error_with_quote_effect _ _ _ _ _ _ _ _ _ _ _).mpr (.quench quench_reading)


/-! ## Host dispatch, CLOSED and LISTEN (`TcpLayerDispatch`) -/


def asRefOwed : core.convert.AsRef (Slice Owed) (Slice Owed) := ⟨fun x => ok x⟩

def asMutOwed : core.convert.AsMut (Slice Owed) (Slice Owed) := ⟨fun x => ok (x, fun y => y)⟩


def lawfulOwed : PoolProofs.Lawful asRefOwed asMutOwed where
  view := id
  as_ref := fun _ => rfl
  as_mut := fun _ => ⟨id, rfl, fun _ _ => rfl⟩


def sliceRows : fictionet_core.layer.Rows (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun rs => ok (Slice.len rs)
  row := fun rs i => ok (rs.val[i.val]?.join)
  row_mut := fun rs i => ok (rs.val[i.val]?.join, fun _ => rs)


def testMem : memory.Memory Unit (Slice U8) (Slice assemble.Run) (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := asRef
  coreconvertAsMutSelf_BufferSliceU8Inst := asMut
  coreconvertAsRefSelf_RunsSliceRunInst := asRefRuns
  coreconvertAsMutSelf_RunsSliceRunInst := asMutRuns
  fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := sliceRows
  fictionet_corelayerPlacesSelf_RowsConnInst.place := fun rs _ x => ok (.Err x, rs)
  fictionet_corelayerPlacesSelf_RowsConnInst.take := fun rs _ => ok (none, rs)
  coreconvertAsRefSelf_OwedSliceOwedInst := asRefOwed
  coreconvertAsMutSelf_OwedSliceOwedInst := asMutOwed
  more_sent := memory.Memory.more_sent.default Unit (Slice U8) (Slice assemble.Run) (Slice Owed)


def owedRst : Owed where
  ends := { network := v4, local_port := 2#u16, remote_port := 1#u16 }
  seq := 0#u32
  ack := 0#u32
  flags := arrive.RST
  syn_mss := 0#u16
  tos := 0#u8
  hop_limit := none
  ts_present := false
  ts_val := 0#u32
  ts_ecr := 0#u32


def zeroSack : fictionet_proto_tcp.segment.SackBlock := { left := 0#u32, right := 0#u32 }


def emptySummary : fictionet_proto_tcp.segment.Summary where
  mss := none
  window_scale := none
  timestamps := none
  sack_permitted := .No
  sack := Std.Array.repeat 4#usize zeroSack
  sack_len := 0#u8


def emptyBuilt : output.Built where
  plan := { flags := 0#u8, seq := 0#u64, text := 0#u64 }
  header := 20#usize
  window := 0#u16


def sl1 {α : Type} (x : α) : Slice α := Slice.from [x] (by simp; scalar_tac)


@[simp] theorem sl1_val {α : Type} (x : α) : (sl1 x).val = [x] := Slice.from_val _ _


def testHost : Tcp Unit (Slice U8) (Slice assemble.Run) (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (Slice Owed) where
  rows := sl1 (some row)
  owed := sl1 owedRst
  owed_start := 0#usize
  owed_len := 1#usize
  owed_behind := 0#usize
  key := Std.Array.repeat 32#usize 0#u8
  cookies := none
  cookie_sent_at := none
  device_mtu := 0#u32
  micros := 0#u64
  generation := 0#u64
  turn := 0#usize
  prepared := .Nothing
  built := emptyBuilt
  reports_owed := false
  advice_owed := false
  too_big := none
  deferred_mask := 0#u8
  deferred_at := seq.FAR
  text_untimed := false
  clock := 0#u64
  flows := Std.Array.repeat 256#usize (Std.Array.repeat 4#usize FLOW_NONE)


def ackSegR : arrive.Seg where
  seq := 0#u32
  ack := 0#u32
  flags := 16#u8
  window := 0#u16
  urgent := 0#u16
  «at» := 20#usize
  text := 0#usize
  stamps := none


def plainAckArr : TcpProtoSpec.Arrival where
  segment := emptyAck


def rstSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 4, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }


def plainRstArr : TcpProtoSpec.Arrival where
  segment := rstSeg


def listenRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with incarnation := { row.incarnation with state := .Listen } }


def dummyDecoded : fictionet_proto_tcp.segment.Decoded where
  fields :=
    { source_port := 1#u16, destination_port := 2#u16, sequence := 0#u32, acknowledgment := 0#u32,
      data_offset := 5#u8, reserved := 0#u8, flags := 16#u8, window := 0#u16,
      checksum := 0#u16, urgent := 0#u16 }
  options := emptySummary


theorem ack_reset_for : arrive.reset_for ackSegR = ok (.Reset 0#u32) := by
  unfold arrive.reset_for
  rw [TcpLayerArrive.has_rst, bind_ok]
  have h1 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).rst = false := by decide
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerArrive.has_ack, bind_ok]
  have h2 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).ack = true := by decide
  rw [h2]
  rfl


theorem listen_ack_reply :
    fictionet_layer_tcp.listen asRef asMut asRefRuns asMutRuns listenRow (Array.repeat 32#usize 0#u8)
      dummyDecoded.options.mss dummyDecoded.options.window_scale dummyDecoded.options.sack_permitted
      ackSegR row.ends 0#u64 =
      ok (.Reset 0#u32, listenRow) := by
  simp only [TcpEffect.listen_eq]
  rw [TcpLayerArrive.has_rst, bind_ok]
  have h1 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).rst = false := by decide
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerArrive.has_ack, bind_ok]
  have h2 : (TcpProtoSpec.Flags.ofNat ackSegR.flags.val).ack = true := by decide
  rw [h2]
  rfl


theorem dummy_ack_segment : arrive.seg_of dummyDecoded 20#usize = ok ackSegR := by
  have offset : (UScalar.cast .Usize (5#u8) : Usize) = 5#usize := by
    apply UScalar.eq_of_val_eq
    rw [U8.cast_Usize_val_eq]
    scalar_tac
  have header : (4#usize * 5#usize : Result Usize) = ok 20#usize := by
    obtain ⟨size, run, value⟩ := TcpLayerAcceptable.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 5#usize) (by scalar_tac))
    have same : size = 20#usize := by scalar_tac
    simpa only [same] using run
  have text : (20#usize - 20#usize : Result Usize) = ok 0#usize := by
    obtain ⟨size, run, value⟩ := TcpLayerAcceptable.ok_of_spec (Usize.sub_spec (x := 20#usize) (y := 20#usize) (by scalar_tac))
    have same : size = 0#usize := by scalar_tac
    simpa only [same] using run
  simp [arrive.seg_of, dummyDecoded, emptySummary, ackSegR, offset, header, text, Std.lift, Std.bind_ok]


theorem testHost_count : testMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count testHost.rows = ok 1#usize := by
  simp only [testMem, sliceRows, testHost, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [sl1]


/-! ## SYN-SENT arrival (`TcpLayerSynSent`) -/


def synSentRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .SynSent,
        send :=
          { row.incarnation.send with
            iss := 4294967296#u64, una := 4294967296#u64,
            «next» := 4294967297#u64, «max» := 4294967297#u64 } } }


def testLocalCfg : TcpProtoSpec.LocalConfig where
  mmsR := 1460
  initialPathLimit := 1480
  rcvBuff := 65535
  rcvShiftWanted := 0
  clock := { ticks := id, offset := 0 }
  isnClock := fun t => t / 4
  isnOffset := fun _ _ _ => 0
  rfc5961Rst := false
  rfc5961Syn := false
  rfc5961Ack := false
  maxSndWndCap := none


def synTx : TcpProtoSpec.Tx where
  t := 0
  bytes := []
  seg := synSeg
  ect := false
  loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false }


def synSentLog : List TcpProtoSpec.Event := [.sent synTx]


def badAckRx : TcpProtoSpec.Rx where
  t := 1
  bytes := []
  arrival := plainAckArr
  d :=
    { rcvNxt := 0, rcvWnd := 0, inWindow := true, tsVal := none, invalidate := false,
      verdict := .accept, action := .replyRst, ceHonored := false }


theorem syn_sent_bad_ack :
    arrive.Conn.arrive_syn_sent asRef asMut asRefRuns asMutRuns synSentRow dummyDecoded.options.mss
      dummyDecoded.options.window_scale dummyDecoded.options.sack_permitted ackSegR (sl []) 0#u8 =
      ok (.Reset 0#u32, { synSentRow with owes := true }) := by
  obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec synSentRow.incarnation.send.una ackSegR.ack (by decide))
  have hp_eq : p = 4294967296#u64 := UScalar.eq_of_val_eq (by rw [hpv]; decide)
  subst hp_eq
  exact (TcpEffect.arrive_syn_sent_effect asRef asMut asRefRuns asMutRuns synSentRow
    dummyDecoded.options.mss dummyDecoded.options.window_scale dummyDecoded.options.sack_permitted
    ackSegR (sl []) 0#u8 (.Reset 0#u32, { synSentRow with owes := true })).mpr
    (.unacceptable_ack (by decide +kernel) hp (Or.inl (by decide)) ack_reset_for)


theorem syn_sent_no_timestamp_offer :
    conn.Conn.syn_timestamp_offer asRef asMut asRefRuns asMutRuns synSentRow ≠ ok true := by
  rw [TcpLayerUser.syn_timestamp_offer_readback]
  intro offered
  have equal := TcpLayerArrive.ok_inj offered
  revert equal
  decide +kernel


theorem syn_sent_no_unsent_echo :
    arrive.Conn.echoes_unsent asRef asMut asRefRuns asMutRuns synSentRow ackSegR.stamps =
      ok (testLocalCfg.checkSynSentTsEcho &&
        TcpProtoSpec.synSentUnsentEcho testLocalCfg synSentLog badAckRx) := by
  rw [TcpEffect.echoes_unsent_eq]
  change ok (TcpEffect.echoesUnsent synSentRow ackSegR.stamps) = ok false
  congr 1
  simp [TcpEffect.echoesUnsent, TcpEffect.echoesUnsentAt, ackSegR]


/-! ## Congestion control (`TcpLayerCongestion`) -/


def testCong : congestion.Congestion where
  cwnd := 4380#u64
  ssthresh := 65535#u64
  mss := 1460#u64
  duplicate_acks := 0#u64
  recovery := .None
  round_end := 0#u64
  recover := 0#u64
  repair := .Partial
  hystart := congestion.HyStart.INITIAL


/-- `seq.min64` on numbers. -/
theorem min64_lit {a b c : U64} (h : min a.val b.val = c.val) : seq.min64 a b = ok c := by
  rw [TcpEffect.min64_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.lesser_val]; exact h))


/-- `seq.max64` on numbers. -/
theorem max64_lit {a b c : U64} (h : max a.val b.val = c.val) : seq.max64 a b = ok c := by
  rw [TcpEffect.max64_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.greater_val]; exact h))


theorem iw_1460 : congestion.initial_window 1460#u64 = ok 4380#u64 :=
  (TcpEffect.Congestion.initial_window_effect _ _).mpr (.medium (by decide) (by decide) (by decide))


theorem lt_10000 : congestion.loss_threshold 10000#u64 1460#u64 = ok 5000#u64 :=
  (TcpEffect.Congestion.loss_threshold_effect _ _ _).mpr
    ⟨2920#u64, by decide, max64_lit (by rw [TcpEffect.Congestion.halfFlight_val]; decide)⟩


/-! ## Ingress dispatch and reset egress (`TcpLayerCalls`) -/


end TcpLayerAcceptance
