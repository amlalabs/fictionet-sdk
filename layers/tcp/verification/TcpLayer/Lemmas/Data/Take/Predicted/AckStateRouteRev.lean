import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRoute
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTailInv
import TcpLayer.Lemmas.Data.Take.Predicted.HostAckStateTotal

/-! # The pure-ACK branch outside ESTABLISHED, read backwards (`ack_state_route_rev`)

The converse of `ack_state_route`: when the take answers, `take_general` from
a host that reads the same answers the same arrival, with a host equal up to
the flow table and the row table's representation. Where the branch declines,
the take is `take_general` on the host it wrote the row back to. Where it
takes the ACK, its steps answered (`take_predicted_state_ack_tail_inv`), so
`arrive_open_general` answers with no reply
(`arrive_open_general_ack_state`), so `take_general` answers too
(`take_general_ack_state_total`), and `take_general_ack_state_run` reads
its row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedStateAck

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakePredictedHostAckState
open TcpLayerTopHandshakeDiscardedHelpers (be32_mod)

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The end of `ack_state_route_rev`'s taken branch, in a declaration of its
own: `arrive_open_general` answered `X'`, so `take_general` from `s1` answers
(`take_general_ack_state_total`) the row `take_general_ack_state_run` reads,
and the branch's host, the row `X'` filed, reads as that answer. -/
theorem ack_state_rev_finish (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s1 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (now1 : U64)
    (hs1clk : s1.clock = now1)
    (hs1rep : s1.reports_owed = s.reports_owed) (hs1adv : s1.advice_owed = s.advice_owed)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (seg : arrive.Seg) (hsg : arrive.seg_of d (Slice.len bytes) = ok seg)
    (at_ : Usize) (row : conn.Conn Bf Rn) (back back2 : Option (conn.Conn Bf Rn) → Rw)
    (hslot : SlotSome mem s1 at_ row) (hslot0 : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some row, back))
    (hmut2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some row)) at_ =
      ok (some row, back2))
    (hfind : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_))
    (hst : AckState row.incarnation.state) (ack : U64)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hlu : seq.lift_seq row.incarnation.send.una seg.ack = ok ack)
    (hlt : row.incarnation.send.una < ack)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.tw_at_far = false)
    (hsack : d.options.sack_len = 0#u8)
    (X : conn.Conn Bf Rn)
    (hgen : arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg bytes = ok (.None, X))
    {v : Option Arrived × Tcp M Bf Rn Rw Ow}
    (hv : v = (some (Arrived.Row at_), if X.reports.pending then
      { ({ s1 with rows := back (some row) } : Tcp M Bf Rn Rw Ow) with
        rows := back2 (some X), reports_owed := true }
      else { ({ s1 with rows := back (some row) } : Tcp M Bf Rn Rw Ow) with rows := back2 (some X) }))
    {sp dp : U16} {k : Option Arrived × Tcp M Bf Rn Rw Ow → Result (Arrived × Tcp M Bf Rn Rw Ow)}
    (hk_some : ∀ a s2, k (some a, s2) = (do
      let s3 ← TcpLayerFlow.afterPredicted mem s1 net sp dp at_ a s2
      ok (a, s3)))
    {arr : Arrived} {sf : Tcp M Bf Rn Rw Ow} (hkv : k v = ok (arr, sf)) :
    ∃ s0 sg, TcpObsEq mem s0 s1 ∧ Tcp.take_general mem s0 net bytes sy false now1 = ok (arr, sg) ∧
      TcpObsEq mem { sf with flows := sg.flows } sg := by
  obtain ⟨sgX, htgX⟩ := take_general_ack_state_total mem laws s1 net bytes sy now1 d seg at_ row ack X
    hs1clk hdec hsg hflg hlu hlt hfind hslot hst hquiet hfar hsack hgen
  obtain ⟨rep, X2, hgen2, hpost⟩ := take_general_ack_state_run mem laws s1 net bytes sy now1 d seg at_ row ack
    _ _ hs1clk hdec hsg hflg hlu hlt hfind hslot hst hquiet hfar hsack htgX
  rw [hgen] at hgen2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hgen2)
  obtain ⟨-, rows2, hsg', hcnt2, hrow2, hother2⟩ := hpost rfl
  rw [hv, hk_some] at hkv
  obtain ⟨s3, hs3, hkv'⟩ := bind_ok_inv hkv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hkv')
  refine ⟨s1, sgX, TcpObsEq.refl mem s1, htgX, ?_⟩
  obtain ⟨hcA, hrA⟩ := laws.rows.2.1 (back (some row)) at_ row back2 hmut2 X
  obtain ⟨hc1, hr1⟩ := laws.rows.2.1 s1.rows at_ row back hmut row
  have hobsX := TcpLayerTopDataTakePredicted.obs_rows mem s1 at_ row X (back2 (some X)) rows2 (hcA.trans hc1)
    (by rw [hrA at_]; simp)
    (fun j hj => by rw [hrA j, hr1 j]; simp [hj])
    hcnt2 hrow2 hother2
    (fun h => hq.reports_owed_sound (by rw [← hs1rep]; exact h) at_ row hslot0)
    (fun h => hq.advice_owed_sound (by rw [← hs1adv]; exact h) at_ row hslot0)
  have hs3e := TcpLayerFlow.afterPredicted_flows hs3
  rw [hs3e, hsg']
  cases hp : X.reports.pending <;>
    simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hobsX ⊢ <;>
    exact hobsX

theorem ack_state_route_rev {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s1 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (now1 : U64)
    (hs1rows : s1.rows = s.rows) (hs1clk : s1.clock = now1)
    (hs1rep : s1.reports_owed = s.reports_owed) (hs1adv : s1.advice_owed = s.advice_owed)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hge20 : Slice.len bytes >= 20#usize) (hge : 20 ≤ bytes.length)
    (w0 seq_wire ack_wire w3 w4 i1 i3 i4 : U32) (header_len : Usize)
    (hw0 : be32 bytes 0#usize = ok w0) (hseqw : be32 bytes 4#usize = ok seq_wire)
    (hackw : be32 bytes 8#usize = ok ack_wire) (hw3 : be32 bytes 12#usize = ok w3)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hi1 : w0 >>> 16#i32 = ok i1) (hi3 : w3 >>> 28#i32 = ok i3) (hi4 : w3 >>> 16#i32 = ok i4)
    (hhlen : UScalar.cast .Usize i3 * 4#usize = ok header_len)
    (hdo_cases : UScalar.cast .Usize i3 = 5#usize ∨ UScalar.cast .Usize i3 = 8#usize)
    (hflg : UScalar.cast UScalarTy.U8 (i4 &&& 255#u32) &&&
        (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
          arrive.ACK) = arrive.ACK)
    (at_ : Usize) (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (hslot : SlotSome mem s1 at_ row) (hslot0 : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some row, back))
    (hfind : Tcp.find_for mem s1 net (UScalar.cast UScalarTy.U16 i1)
      (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) = ok (some at_))
    (hmatch : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
      (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)))
    (hst : AckState row.incarnation.state)
    (hw0v : w0.val = bytes.val[0]!.val * 16777216 + bytes.val[1]!.val * 65536 + bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (hi1v : i1.val = w0.val >>> (16#i32 : I32).toNat)
    (hsqm : (Wire.words16 [bytes.val[4]!, bytes.val[5]!, bytes.val[6]!, bytes.val[7]!]).sum % 65535 = seq_wire.val % 65535)
    (hakm : (Wire.words16 [bytes.val[8]!, bytes.val[9]!, bytes.val[10]!, bytes.val[11]!]).sum % 65535 = ack_wire.val % 65535)
    (hw3m : (Wire.words16 [bytes.val[12]!, bytes.val[13]!, bytes.val[14]!, bytes.val[15]!]).sum % 65535 = w3.val % 65535)
    (hw4m : (Wire.words16 [bytes.val[16]!, bytes.val[17]!, bytes.val[18]!, bytes.val[19]!]).sum % 65535 = w4.val % 65535)
    (hi3_eq : (UScalar.cast .Usize i3).val = bytes.val[12]!.val / 16)
    (hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4)
    (hck : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true)
    (hcnt1 : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n)
    {k : Option Arrived × Tcp M Bf Rn Rw Ow → Result (Arrived × Tcp M Bf Rn Rw Ow)}
    {T : Result (Arrived × Tcp M Bf Rn Rw Ow)}
    (hk_none : ∀ s2, k (none, s2) = Tcp.take_general mem s2 net bytes sy false now1)
    (hk_some : ∀ a s2, k (some a, s2) = (do
      let s3 ← TcpLayerFlow.afterPredicted mem s1 net (UScalar.cast UScalarTy.U16 i1)
        (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) at_ a s2
      ok (a, s3)))
    (htk : Std.bind (Tcp.take_predicted_state_ack mem { s1 with rows := back (some row) } at_ bytes now1) k = T) :
    ∀ arr sf, T = ok (arr, sf) →
      ∃ s0 sg, TcpObsEq mem s0 s1 ∧ Tcp.take_general mem s0 net bytes sy false now1 = ok (arr, sg) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg := by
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
    uncurry_apply_pair, hwire, TcpLayerTier1.reached_eq_le_lt] at htk
  rcases hst with e | e | e | e | e <;>
    simp only [e, bind_ok, uncurry_apply_pair] at htk <;>
    cases hidl : row.incarnation.idle <;>
    simp only [hidl, bind_ok, uncurry_apply_pair, Bool.true_and, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htk
  all_goals try (exact fall' _ (by rw [← e, ← hidl]) htk)
  all_goals rw [← e, ← hidl] at htk
  all_goals (trace_state; sorry)
  all_goals (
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
    (hR X' hX') hk_some hkv)

#print axioms ack_state_route_rev

end TcpLayerTopDataTakePredictedStateAck
