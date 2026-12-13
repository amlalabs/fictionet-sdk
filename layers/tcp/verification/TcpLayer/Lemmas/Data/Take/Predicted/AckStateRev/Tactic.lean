import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRoute

/-! # The steps of `ack_state_route_rev`, as tactics

The proof of `ack_state_route_rev` runs once for each state the pure-ACK
branch takes (`AckState`), each in a declaration of its own
(`AckStateRev/SynReceived` and the others). These tactics are its two
parts: `ack_state_rev_pre`, the steps before the state is known, and
`ack_state_rev_tail`, the steps after the branch's guard on the state and
the idle mark has been read. They name the hypotheses of
`ack_state_route_rev`, so they are written without hygiene.
-/

set_option hygiene false in
/-- The steps of `ack_state_route_rev` before the state is known. -/
macro "ack_state_rev_pre" : tactic => `(tactic| (
  intro arr sf hT
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  -- the host the branch runs on reads as `s1`, and so does every host it declines on
  have hobs1 := TcpLayerTopDataTakePredicted.obs_back mem laws s1 at_ row back hmut
  have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) at_ =
      ok (some row) := by
    obtain ⟨-, hread⟩ := laws.rows.2.1 s1.rows at_ row back hmut row
    rw [hread at_]; simp
  obtain ⟨o2, back2, hrow2, hmut2⟩ := laws.rows.1 (back (some row)) at_
  rw [hrow1] at hrow2; obtain rfl := ok_inj hrow2
  have hobs2 : TcpObsEq mem { s1 with rows := back2 (some row) } s1 := by
    have h := TcpLayerTopDataTakePredicted.obs_back mem laws { s1 with rows := back (some row) } at_ row back2 hmut2
    exact ⟨rfl, h.2.1.trans hobs1.2.1, fun j => (h.2.2 j).trans (hobs1.2.2 j)⟩
  have fall : ∀ s2, TcpObsEq mem s2 s1 → Tcp.take_predicted_state_ack mem { s1 with rows := back (some row) } at_
      bytes now1 = ok (none, s2) →
      ∃ s0 sg, TcpObsEq mem s0 s1 ∧ Tcp.take_general mem s0 net bytes sy false now1 = ok (arr, sg) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg := by
    intro s2 h2 hcall
    refine ⟨s2, sf, h2, ?_, TcpObsEq.refl mem sf⟩
    rw [← hT, ← htk, hcall, bind_ok, hk_none]
  have fall' : ∀ r', r' = row → k (none, { s1 with rows := back2 (some r') }) = T →
      ∃ s0 sg, TcpObsEq mem s0 s1 ∧ Tcp.take_general mem s0 net bytes sy false now1 = ok (arr, sg) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg := by
    intro r' hr' hk
    subst hr'
    refine ⟨_, sf, hobs2, ?_, TcpObsEq.refl mem sf⟩
    rw [← hT, ← hk, hk_none]
  have hrw := ackStateRow_of_slot hRows hslot0 hst
  have hst0 := hst
  rw [TcpEffect.Tcp.take_predicted_state_ack_eq] at htk
  have hnl : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    intro h; have := (uscalar_lt_iff _ _).mp h; have := (uscalar_le_iff _ _).mp hge20; omega
  obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.incarnation.recv.next = ok w := ⟨_, TcpEffect.wire_eq _⟩
  simp only [hnl, ↓reduceIte, hseqw, hackw, hw3, hi3, hi4, hw4, hhlen, hlift, bind_ok, hmut2,
    uncurry_apply_pair, hwire, TcpLayerTier1.reached_eq_le_lt] at htk))

set_option hygiene false in
/-- The steps of `ack_state_route_rev` after the guard on the state and the
idle mark. -/
macro "ack_state_rev_tail" : tactic => `(tactic| (
  have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  split at htk
  swap
  · simp only [bind_ok] at htk; exact fall' _ rfl htk
  rename_i hg
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hlen_eq⟩, -⟩, hseq_eq⟩, hearly⟩, hka⟩, hsw⟩, hwin⟩, hnot_due⟩, hnot_tw⟩ := hg
  have hlen_eqv : bytes.length = header_len.val := by
    have := congrArg UScalar.val hlen_eq; rwa [Slice.len_val] at this
  have hhl_le_len : header_len.val ≤ bytes.length := by omega
  obtain ⟨opt_ok, opt_sum, stamps, hopt_raw, hopt_lt, hopt_facts⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_options_spec mem bytes
      ({ row with incarnation.state := row.incarnation.state, incarnation.idle := row.incarnation.idle } :
        conn.Conn Bf Rn)
      i3 (UScalar.cast .U8 (i4 &&& 255#u32)) header_len hdo_cases hhl_val hhl_le_len
  have hopt := hopt_raw
  simp only [hlift, bind_ok, uncurry_apply_pair] at hopt
  erw [hopt] at htk
  simp only [bind_ok, uncurry_apply_pair] at htk
  cases opt_ok
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at htk
    exact fall' _ rfl htk
  simp only [↓reduceIte] at htk
  obtain ⟨hstamps_dec, hsack0, hpaws_r, hts_r⟩ :=
    TcpLayerTopDataTakePredictedHost.predicted_options_true mem net bytes d hdec
      ({ row with incarnation.state := row.incarnation.state, incarnation.idle := row.incarnation.idle } :
        conn.Conn Bf Rn)
      i3 (UScalar.cast .U8 (i4 &&& 255#u32)) _ opt_sum stamps hdo_cases hi3_eq (by exact hopt_raw)
  obtain ⟨ack, hlift_ack, -⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.incarnation.send.una ack_wire
    (by have := hrw.una_max; have := hrw.max_lim; rw [hlimv] at this; norm_num; omega))
  simp only [hlift_ack, bind_ok] at htk
  split at htk
  swap
  · simp only [bind_ok] at htk; exact fall' _ rfl htk
  rename_i hrange
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
  obtain ⟨hack_lt, hack_le⟩ := hrange
  -- the checksum checks: the octets decode
  obtain ⟨hpc_flip, -, pc, hpc, hpc_lt⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net net row.ends.network hmatch.2.2.2
  obtain ⟨i17, i19, hi17, hi19, hi19v⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.ends_sum_spec pc row.ends.local_port row.ends.remote_port hpc_lt
  have htxsum : i19.val = pc.val + (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val +
      (UScalar.cast UScalarTy.U16 i1).val := by
    rw [hi19v, hmatch.2.1, hmatch.2.2.1]
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo_cases with h5 | h8
    · left; rw [hhl_val, h5]; simp
    · right; rw [hhl_val, h8]; simp
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    have : 32 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
      cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  have hmx65 : bytes.length ≤ 65535 :=
    Nat.le_trans hmax (by cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen])
  obtain ⟨i20, i22, i24, i26, i28, hdr_total, sum_hdr,
    hi20, hi22, hi24, hi26, hi28, hhdr_tot, hsum_hdr, hhdr_holds⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_hdr_total_spec net bytes pc i19 w0 i1
      seq_wire ack_wire w3 w4 opt_sum header_len hge hmx65 hpc hpc_lt htxsum hw0v hi1v hsqm hakm hw3m hw4m
      hopt_lt (hopt_facts rfl).1 hhl_le_len hhl_cases
  simp only [hpc_flip, hpc, hlift, hi17, hi19, hi20, hi22, hi24, hi26, hi28, hhdr_tot, bind_ok] at htk
  have htake_all : bytes.val.take header_len.val = bytes.val :=
    List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
  have hholds_all : CodecMeaning.Holds sum_hdr (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
    rw [← htake_all]; exact hhdr_holds
  obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum_hdr)
  have hv0 : v = 0#u16 :=
    (TcpLayerTopHandshakeDiscardedHelpers.holds_value_iff_checksumOk net bytes hge hmax sum_hdr v hholds_all hv).mpr hck
  simp only [hsum_hdr, hv, hv0, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at htk
  -- the branch writes the row: from here `take_general` runs from `s1` itself
  obtain ⟨hsp, hdp, seg, text', hsg, htext', hseg_eq⟩ :=
    TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d hdec w0 seq_wire ack_wire w3 i1 i3 i4 header_len
      hw0 hseqw hackw hw3 hi1 hi3 hi4 hhlen
  obtain ⟨tx, htx, htxv, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := header_len)
    (by rw [Slice.len_val]; exact hhl_le_len))
  rw [htx] at htext'; obtain rfl := ok_inj htext'
  have hsegf : seg.flags = UScalar.cast .U8 (i4 &&& 255#u32) := by rw [hseg_eq]
  have hsegw : seg.window = UScalar.cast .U16 (w3 &&& 65535#u32) := by rw [hseg_eq]
  have hsegs : seg.stamps = stamps := by rw [hseg_eq]; exact hstamps_dec
  have hsegt : seg.text = tx := by rw [hseg_eq]
  have hsegq : seg.seq = seq_wire := by rw [hseg_eq]
  have hsegk : seg.ack = ack_wire := by rw [hseg_eq]
  have htz : ¬ seg.text > 0#usize := by
    rw [hsegt]; intro h
    have h1 : 0 < tx.val := by have := (uscalar_lt_iff _ _).mp h; simpa using this
    have h3 : (Slice.len bytes).val = bytes.length := Slice.len_val bytes
    omega
  have hflg' : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK := by rw [hsegf]; exact hflg
  have hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false := by
    simpa using hnot_due
  have hfar : row.tw_at_far = false := by simpa using hnot_tw
  have hfind_d : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_) := by
    rw [hsp, hdp]; exact hfind
  have hlu : seq.lift_seq row.incarnation.send.una seg.ack = ok ack := by rw [hsegk]; exact hlift_ack
  have hseqc : seq.wire row.incarnation.recv.next = ok seg.seq := by rw [hsegq, hseq_eq]; exact hwire
  have hpawsc : arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now1 > row.now then now1 else row.now } seg.flags seg.stamps = ok false := by
    rw [hsegf, hsegs]
    apply TcpLayerTopDataTakePredictedRow.paws_mono
    · by_cases h : now1 > row.now
      · simp only [h, ↓reduceIte]; exact Nat.le_of_lt h
      · simp only [h, ↓reduceIte]; exact Nat.le_refl _
    · exact hpaws_r
  have hwinseg : seg.window > 0#u16 := by rw [hseg_eq]; exact hwin
  obtain ⟨v, hM, hkv⟩ := bind_ok_inv (htk.trans hT)
  obtain ⟨c1', off', z', y', st', w', hopen', hoff', hz', hy', hw', hR⟩ :=
    TcpLayerTopDataTakePredictedStateAckTail.take_predicted_state_ack_tail_inv mem
      { s1 with rows := back (some row) } back2 at_ row row.incarnation.state row.incarnation.idle
      row.incarnation.agreed now1 seq_wire (UScalar.cast .U16 (w3 &&& 65535#u32)) ack seg rfl rfl rfl
      hsegq hsegw hack_lt (R := v) (by
        convert hM using 30
        all_goals (try (simp only [e, bind_ok, lift, hsegs]; try rfl)))
  have hres' := TcpLayerTopDataGeneralPredictedAckState.arrive_open_general_ack_state _ _ _ _
    { row with now := if now1 > row.now then now1 else row.now } c1' z' y' w' seg bytes ack off' st'
    hrw.next_lo hrw.next_lim hrw.wnd hrw.iss_una hrw.send_shift hst0 hflg' hseqc hidl hka hsw hwinseg hpawsc htz
    hlu hack_lt hack_le hopen' hoff' hz' hy' hw'
  obtain ⟨X', hX', hgenX⟩ : ∃ X',
      ((st' = .Go ∧ ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          (TcpLayerTopDataGeneralPredictedSpec.tsAfter w' seg.stamps) = ok u ∧
          X' = TcpLayerTopDataGeneralPredictedAckState.owedAfter
            (TcpLayerTopDataGeneralPredictedSpec.tsAfter w' seg.stamps) u) ∨
        (st' = .Drop ∧ X' = { w' with owes := w'.incarnation.ack_owed || w'.owes })) ∧
      arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg bytes = ok (.None, X') := by
    rcases hres' with ⟨hgo, u, hu, h⟩ | ⟨hdrop, h⟩
    · exact ⟨_, Or.inl ⟨hgo, u, hu, rfl⟩, h⟩
    · exact ⟨_, Or.inr ⟨hdrop, rfl⟩, h⟩
  exact ack_state_rev_finish mem laws hq net bytes sy now1 hs1clk hs1rep hs1adv d hdec seg hsg at_ row
    back back2 hslot hslot0 hmut hmut2 hfind_d hst0 ack hflg' hlu hack_lt hquiet hfar hsack0 X' hgenX
    (hR X' hX') hk_some hkv))
