import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRoute
import TcpSegmentRfc.Constants

/-! # The proof of `ack_state_route_rev`, as a tactic

The proof of `ack_state_route_rev` runs once for each state the pure-ACK
branch takes (`AckState`), each in a declaration of its own
(`AckStateRev/SynReceived` and the others). `ack_state_rev` is that proof: it
reads the take's answer as a run of `TakePredictedStateAckRun`
(`Tcp.take_predicted_state_ack_effect`). A run that declines leaves the host
`takeGeneral` then runs from; a run that takes the ACK made the steps
`arrive_open_general` makes (`ack_state_rev_finish`). `ack_state_rev_read`
reads what such a run read: the header words, the row, the options and the
checksum, as the arguments of `ack_state_route_rev` state them. The tactics
name the hypotheses of `ack_state_route_rev`, so they are written without
hygiene.
-/

set_option hygiene false in
/-- What a run that took the checksum read: the header words, the row, the options and
the sum, as the arguments of `ack_state_route_rev` state them. -/
macro "ack_state_rev_read" : tactic => `(tactic| (
  obtain ⟨hseq', hack', hw3', ⟨j1, hj1, rfl⟩, ⟨j2, hj2, rfl⟩, rfl, hw4', hlen'⟩ := header
  obtain rfl := ok_inj (hseqw.symm.trans hseq')
  obtain rfl := ok_inj (hackw.symm.trans hack')
  obtain rfl := ok_inj (hw3.symm.trans hw3')
  obtain rfl := ok_inj (hw4.symm.trans hw4')
  obtain rfl := ok_inj (hi3.symm.trans hj1)
  obtain rfl := ok_inj (hi4.symm.trans hj2)
  obtain rfl := ok_inj (hhlen.symm.trans hlen')
  obtain ⟨rfl, rfl⟩ := same row_some
  have ⟨_, _, hlen_eq, _, hseq_eq, hearly, hidl, hka, hsw, hwin, _, hnot_tw⟩ := test
  have hlen_eqv : bytes.length = header_len.val := by
    have := congrArg UScalar.val hlen_eq; rwa [Slice.len_val] at this
  have hhl_le_len : header_len.val ≤ bytes.length := by omega
  obtain ⟨okv, optSum', stamps', options', hopt_lt, hopt_facts⟩ :=
    TcpLayerTopDataTakePredictedStateAckTail.options_exist mem bytes row i3
      (UScalar.cast .U8 (i4 &&& 255#u32)) header_len hdo_cases hhl_val hhl_le_len
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    TcpLayerTopDataTakePredictedStateAckTail.options_unique mem options' options
  obtain ⟨hopt_mod, -, hopt_true⟩ := hopt_facts rfl
  obtain ⟨hstamps_dec, hsack0, hpaws_r, hts_r⟩ := hopt_true net d hdec hi3_eq
  obtain ⟨hpc_flip, -, pc', hpc, hpc_lt⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net net row.ends.network hmatch.2.2.2
  obtain rfl := ok_inj (pc_ok.symm.trans (hpc_flip.trans hpc))
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo_cases with h5 | h8
    · left; rw [hhl_val, h5]; simp
    · right; rw [hhl_val, h8]; simp
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    have : 32 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
      cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  have hmx65 : bytes.length ≤ 65535 := by omega
  obtain ⟨total', sum', htot', hsum', hhdr_holds⟩ :=
    TcpLayerTopDataTakePredictedStateAckTail.total_exist net bytes _
      row.incarnation.ends.local_port row.incarnation.ends.remote_port w0 i1 seq_wire ack_wire w3 w4
      _ header_len hge hmx65 hpc hpc_lt hmatch.2.1 hmatch.2.2.1 hw0v hi1v hsqm hakm hw3m hw4m
      hopt_lt hopt_mod hhl_le_len hhl_cases
  obtain rfl := u64_ext (htot'.trans total_eq.symm)
  obtain rfl := ok_inj (hsum'.symm.trans sum_ok)
  have htake_all : bytes.val.take header_len.val = bytes.val :=
    List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
  have hholds_all : CodecMeaning.Holds sum' (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
    rw [← htake_all]; exact hhdr_holds
  obtain ⟨v0, hv0, -⟩ := ok_of_spec (CodecMeaning.value_spec sum')
  obtain rfl : v0 = 0#u16 :=
    (TcpLayerTopHandshakeDiscardedHelpers.holds_value_iff_checksumOk net bytes hge hmax sum' v0
      hholds_all hv0).mpr hck))

set_option hygiene false in
/-- The segment the run took, as `arrive_open_general` reads it. -/
macro "ack_state_rev_seg" : tactic => `(tactic| (
  obtain ⟨hsp, hdp, seg, text', hsg, htext', hseg_eq⟩ :=
    TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d hdec w0 seq_wire ack_wire w3 i1 i3 i4 header_len
      hw0 hseqw hackw hw3 hi1 hi3 hi4 hhlen
  obtain ⟨tx, htx, htxv, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := header_len)
    (by rw [Slice.len_val]; exact hhl_le_len))
  rw [htx] at htext'; obtain rfl := ok_inj htext'
  have hsegf : seg.flags = UScalar.cast .U8 (i4 &&& 255#u32) := by rw [hseg_eq]
  have hsegw : seg.window = UScalar.cast .U16 (w3 &&& 65535#u32) := by rw [hseg_eq]
  have hsegs : seg.stamps = stamps' := by rw [hseg_eq]; exact hstamps_dec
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
    rw [TcpLayerTier1.reached_eq_le_lt] at wake_ok; exact ok_inj wake_ok
  have hfar : row.tw_at_far = false := hnot_tw
  have hfind_d : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_) := by
    rw [hsp, hdp]; exact hfind
  have hlu := lifted
  rw [← hsegk] at hlu
  have hseqc : seq.wire row.incarnation.recv.next = ok seg.seq := by rw [hsegq, hseq_eq]; exact rx_ok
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
  have hopen' := TcpLayerTopDataTakePredictedStateAckTail.arrive_opened_of_predicted mem
    (x := { row with now := if now1 > row.now then now1 else row.now }) hsegq hsegw
    (Library.ok_inj ((TcpLayerHas.has_eq _ _).symm.trans
      (TcpLayerTopDataGeneralPredictedSpec.pred_has seg.flags hflg').1)) inside.1 opened
  rw [← hsegw] at offered_ok advance_ok
  rw [← hsegs] at advance_ok
  obtain ⟨hack, hyfin, hyst, hres'⟩ := TcpLayerTopDataGeneralPredictedAckState.arrive_open_general_ack_state _ _ _ _
    { row with now := if now1 > row.now then now1 else row.now } _ _ _ _ seg bytes _ _ _
    hrw.next_lo hrw.next_lim hrw.wnd hrw.iss_una hrw.send_shift hst0 hflg' hseqc hidl hka hsw hwinseg
    hpawsc htz hlu inside.1 inside.2 hopen' offered_ok advance_ok window_ok after_ok
  have hstill := ack_state_waited hRows hslot0 (take_window_waited _ _ _ _ window_ok) hyfin hyst after_ok hack hlu hrw.iss_una
    inside.1 inside.2))

set_option hygiene false in
/-- The proof of `ack_state_route_rev`. -/
macro "ack_state_rev" : tactic => `(tactic| (
  intro arr sf hT
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  have u64_ext : ∀ {x y : U64}, x.val = y.val → x = y := fun e => by scalar_tac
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
      ∃ s0 sg, TcpObsEq mem s0 s1 ∧ TcpEffect.takeGeneral mem s0 net bytes sy traffic now1 deviceMtu = ok (arr, sg) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg := by
    intro s2 h2 hcall
    refine ⟨s2, sf, h2, ?_, TcpObsEq.refl mem sf⟩
    rw [← hT, ← htk, hcall, bind_ok, hk_none]
  have same : ∀ {r : conn.Conn Bf Rn} {b : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some row)) at_ =
        ok (some r, b) → row = r ∧ back2 = b := fun h => by
    have e := ok_inj (hmut2.symm.trans h)
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    exact e
  have agreed : ∀ {r : conn.Conn Bf Rn} {dataOffset : Usize} {flags : U8} {a : conn.Agreed}
      {okv : Bool} {sum : U64} {stamps : Option (U32 × U32)},
      TcpEffect.PredictedOptions mem r bytes dataOffset flags a okv sum stamps →
      a = r.incarnation.agreed := by
    intro _ _ _ _ _ _ _ o; cases o <;> rfl
  have hrw := ackStateRow_of_slot hRows hslot0 hst
  have hst0 := hst
  have hnl : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
    rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]
    intro h; have := (uscalar_lt_iff _ _).mp h; have := (uscalar_le_iff _ _).mp hge20; omega
  obtain ⟨v, hM, hkv⟩ := bind_ok_inv (htk.trans hT)
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem _ at_ bytes now1 v).mp hM with
  | short short => exact absurd short hnl
  | no_row _ _ row_none =>
    rw [hmut2] at row_none; cases (Prod.mk.inj (ok_inj row_none)).1
  | declined _ _ row_some =>
    obtain ⟨rfl, rfl⟩ := same row_some; exact fall _ hobs2 hM
  | options_bad _ _ row_some _ _ _ options =>
    obtain ⟨rfl, rfl⟩ := same row_some; obtain rfl := agreed options; exact fall _ hobs2 hM
  | ack_outside _ _ row_some _ _ _ options =>
    obtain ⟨rfl, rfl⟩ := same row_some; obtain rfl := agreed options; exact fall _ hobs2 hM
  | bad_sum _ header row_some rx_ok wake_ok test options lifted inside pc_ok total_eq sum_ok
      value_ok bad =>
    ack_state_rev_read
    exact absurd (ok_inj (value_ok.symm.trans hv0)) bad
  | taken_go _ header row_some rx_ok wake_ok test options lifted inside pc_ok total_eq sum_ok
      value_ok opened offered_ok advance_ok window_ok after_ok unsent_ok =>
    ack_state_rev_read
    ack_state_rev_seg
    rcases hres' with ⟨-, u', hu', hgen⟩ | ⟨hdrop, -⟩
    swap
    · cases hdrop
    rw [hsegs] at hu' hgen
    obtain rfl := ok_inj (hu'.symm.trans unsent_ok)
    exact ack_state_rev_finish mem laws hq net bytes sy traffic unmarked now1 hs1clk hs1rep hs1adv d hdec seg hsg at_ row
      back back2 hslot hslot0 hmut hmut2 hfind_d hst0 _ hflg' hlu inside.1 hquiet hfar hsack0 _ hgen
      (owedAfter_waited (TcpLayerTopDataTakePredictedRow.tsAfter_waited hstill _) _) rfl hk_some hkv
  | taken_other _ header row_some rx_ok wake_ok test options lifted inside pc_ok total_eq sum_ok
      value_ok opened offered_ok advance_ok window_ok after_ok not_go =>
    ack_state_rev_read
    ack_state_rev_seg
    rcases hres' with ⟨hgo, -⟩ | ⟨-, hgen⟩
    · exact absurd hgo not_go
    exact ack_state_rev_finish mem laws hq net bytes sy traffic unmarked now1 hs1clk hs1rep hs1adv d hdec seg hsg at_ row
      back back2 hslot hslot0 hmut hmut2 hfind_d hst0 _ hflg' hlu inside.1 hquiet hfar hsack0 _ hgen
      (waitedRow_still hstill rfl rfl rfl rfl rfl rfl rfl rfl) rfl hk_some hkv))
