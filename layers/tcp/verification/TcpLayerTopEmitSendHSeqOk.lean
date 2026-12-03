import TcpLayerTopEmitSendCtx
import TcpLayerTopTimersRowEmitStreamSendData

/-! # Row emit: `SendSequenceOk` for the segment a row emits

RFC 9293 sections 3.1, 3.4 and 3.6: a retransmitted octet repeats the octet first sent at its
sequence number, a new octet extends SND.NXT, every data octet lies before our FIN, and a FIN
sits at the end of the stream.

* `inc_trace`: the endpoint trace of the row's incarnation (`HostReads`).
* `stream_values`: the log's retransmission queue holds octets of `sendStream`
  (`SendStream.seqState` with the value property of `SendDataOk`).
* `row_data_stream`: the `i`-th data octet `write` copies is the stream's octet
  `sendStream.length - len + (seq - SND.UNA) + i` (`send_buf_bytes`).
* `seqOk_of_ctx`: the clause. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

namespace TcpLayerTopEmitSendHSeqOk

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-! ## Sequence-number arithmetic -/

theorem ofNat_toNat (n : Nat) : (UInt32.ofNat n).toNat = n % 4294967296 :=
  TcpProtoSpec.SendStream.u32_ofNat_toNat n

theorem lt32_ofNat {x y : Nat} (h1 : x < y) (h2 : y - x < 2147483648) :
    lt32 (UInt32.ofNat x) (UInt32.ofNat y) = true := by
  rw [TcpProtoSpec.SendStream.lt32_iff,
    TcpProtoSpec.SendStream.u32_ofNat_sub_ofNat (Nat.le_of_lt h1) (by omega)]
  omega

theorem le32_ofNat {x y : Nat} (h1 : x ≤ y) (h2 : y - x < 2147483648) :
    le32 (UInt32.ofNat x) (UInt32.ofNat y) = true := by
  rw [TcpProtoSpec.SendStream.le32_iff,
    TcpProtoSpec.SendStream.u32_ofNat_sub_ofNat h1 (by omega)]
  exact h2

theorem inRange32_ofNat {lo x n : Nat} (h1 : lo ≤ x) (h2 : x - lo < n) (h3 : n ≤ 4294967296) :
    inRange32 (UInt32.ofNat lo) n (UInt32.ofNat x) = true := by
  rw [TcpProtoSpec.SendStream.inRange32_toNat,
    TcpProtoSpec.SendStream.u32_ofNat_sub_ofNat h1 (by omega)]
  exact decide_eq_true h2

theorem add_ofNat_mod (a b : Nat) :
    (UInt32.ofNat a + UInt32.ofNat b).toNat = (a + b) % 4294967296 := by
  rw [TcpProtoSpec.SendStream.u32_add_toNat, ofNat_toNat, ofNat_toNat]
  omega

/-! ## The incarnation's log -/

/-- The endpoint trace of the row's incarnation, as `HostReads` records it. -/
theorem inc_trace (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened := by
  have hnet_eq : network inc.pair = some (rowNet row.ends.network) := by
    rw [← C.hrm0.pair_eq C.hft]
    unfold endsToPair rowNet network
    cases row.incarnation.ends.network <;> rfl
  have hrec0 := C.hR.1 _ C.hrm0.in_names
  rw [C.hcs_nm] at hrec0
  obtain ⟨net0, hnet0, _, htr⟩ := hrec0.2.2.2.2.2.2.2.2 inc (by simp)
  obtain rfl : net0 = rowNet row.ends.network := Option.some.inj (hnet0.symm.trans hnet_eq)
  exact htr

/-- **The retransmission queue holds octets of the stream.** Once ISS is `s`, every octet the
log's retransmission queue keeps sits at ISS + 1 + m for a stream position m below `sentNew`,
and its value is octet m of what the application gave SEND (`SendDataOk`). -/
theorem stream_values
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    {s : UInt32} (hiss : (sndState inc.agreed inc.proto).iss = some s) :
    ∃ U, TcpProtoSpec.SendStream.HasIss (fun m v => (sendStream (entries inc.log))[m]? = some v)
      inc.agreed inc.proto s (sentNew inc.agreed (entries inc.log)) U := by
  have htr := inc_trace C
  have hshape : ShapeOk (entries inc.log) := htr.1
  have hev := htr.events_ok
  have hsd : SendDataOk inc.agreed (entries inc.log) := by
    have h := htr
    unfold EndpointTraceUntimed at h
    iterate 32 (replace h := h.2)
    exact h.1
  rcases TcpProtoSpec.SendStream.seqState (a := inc.agreed)
      (fun m v => (sendStream (entries inc.log))[m]? = some v) (entries inc.log) hshape hev (by
        intro pe hpe
        have hdata := hsd pe hpe
        obtain ⟨rest, hrest⟩ := TcpProtoSpec.SendStream.prefixes_split hpe
        cases he : pe.2 with
        | sent x m =>
          rw [he] at hdata
          simp only at hdata ⊢
          intro hss i hi hsb
          have := hdata hss i hi hsb
          rw [hrest, he, TcpProtoSpec.SendStream.sendStream_append, List.getElem?_append_left]
          · exact this
          · exact (List.getElem?_eq_some_iff.1 this).1
        | _ => trivial) with
    ⟨h, -⟩ | ⟨s0, U, hs0, hi⟩
  · change (sndState inc.agreed inc.proto).iss = none at h
    rw [hiss] at h
    cases h
  · change (sndState inc.agreed inc.proto).iss = some s0 at hs0
    rw [hiss] at hs0
    cases hs0
    exact ⟨U, hi⟩

/-! ## The octets `write` copies -/

/-- **The octets of a planned segment are the stream's.** The ring's octet `k` is the stream's
octet `sendStream.length - len + k` (`send_buf_bytes`), and `write` copies the text from the
ring at `seq - SND.UNA`. -/
theorem row_data_stream {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (pl : output.Plan) (seg : Segment)
    (hrm : RowMatchesInc lwB lwE l nm row inc) (h4 : HasFourTuple row.state)
    (hring : RingWf lwB row.send_buffer)
    (hune : row.send.una.val ≤ pl.seq.val)
    (hend : pl.seq.val + pl.text.val ≤ row.send.una.val + row.send_buffer.len.val)
    (hlen : seg.data.length = pl.text.val)
    (hdata : seg.data = tcpOcts ((((lwB.view row.send_buffer.storage).val ++
        (lwB.view row.send_buffer.storage).val).drop
        (if row.send_buffer.start.val + (pl.seq.val - row.send.una.val) <
            (lwB.view row.send_buffer.storage).length
          then row.send_buffer.start.val + (pl.seq.val - row.send.una.val)
          else row.send_buffer.start.val + (pl.seq.val - row.send.una.val) -
            (lwB.view row.send_buffer.storage).length)).take seg.data.length)) :
    ∀ i < seg.data.length,
      (sendStream (entries inc.log))[(sendStream (entries inc.log)).length -
        row.send_buffer.len.val + (pl.seq.val - row.send.una.val + i)]? =
        some (seg.data.getD i 0) := by
  intro i hi
  have hsbb := hrm.send_buf_bytes h4
  dsimp only at hsbb
  obtain ⟨hslen, hbytes⟩ := hsbb
  rw [← Nat.sub_eq_of_eq_add hslen] at hbytes
  have hk : pl.seq.val - row.send.una.val + i < row.send_buffer.len.val := by omega
  rw [hbytes _ hk]
  congr 1
  obtain ⟨-, hlen_cap, hstart, -⟩ := hring
  have hcpos : 0 < (lwB.view row.send_buffer.storage).length := by
    change row.send_buffer.len.val ≤ (lwB.view row.send_buffer.storage).length at hlen_cap
    omega
  have hstart' : row.send_buffer.start.val < (lwB.view row.send_buffer.storage).length :=
    hstart hcpos
  have hwin := TcpLayerTopTimersRowEmitStreamSendData.ring_window_getD
    (lwB.view row.send_buffer.storage).val
    (lwB.view row.send_buffer.storage).length row.send_buffer.start.val
    (pl.seq.val - row.send.una.val) i seg.data.length rfl hstart' hi
    (by change row.send_buffer.len.val ≤ (lwB.view row.send_buffer.storage).length at hlen_cap
        omega)
  have hmod : (row.send_buffer.start.val + (pl.seq.val - row.send.una.val) + i) %
      (lwB.view row.send_buffer.storage).length < (lwB.view row.send_buffer.storage).val.length :=
    Nat.mod_lt _ hcpos
  have hgi := congrArg (fun d : List UInt8 => d[i]?) hdata
  simp only [tcpOcts, List.getElem?_map] at hgi
  rw [hwin, List.getElem?_eq_getElem hmod] at hgi
  have hne0 : ¬ (lwB.view row.send_buffer.storage).length = 0 := by omega
  rw [List.getD_eq_getElem?_getD, hgi]
  simp only [ringByteAt, Option.map_some, Option.getD_some, hne0, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, ← Nat.add_assoc, List.getElem?_eq_getElem hmod]
  rfl

/-- The same for the segment the row emits. -/
theorem data_stream
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (htext : 0 < s'.built.plan.text.val) :
    ∀ i < seg.data.length,
      (sendStream (entries inc.log))[(sendStream (entries inc.log)).length -
        row.send_buffer.len.val + (s'.built.plan.seq.val - row.send.una.val + i)]? =
        some (seg.data.getD i 0) := by
  obtain ⟨-, -, -, -, -, st, hst, hdata⟩ :=
    TcpLayerTopTimersRowEmitInputs.write_ports_rst_and_data mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len out out' seg
      C.ready C.hspan ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ C.hwr C.hencs
  have hst' : st = (bufLaw laws).view row.send_buffer.storage :=
    (TcpLayerScoreboard.ok_inj (((bufLaw laws).as_ref row.send_buffer.storage).symm.trans hst)).symm
  subst hst'
  have hring : RingWf (bufLaw laws) row.send_buffer := (C.hRows.slot_wf at_ row C.hslot).send_ring
  obtain ⟨hune, hend, -⟩ := C.hspan htext
  exact row_data_stream s'.built.plan seg C.hrm0 C.hft hring hune hend C.hdlen hdata

/-! ## Facts of a planned text -/

/-- Sequence arithmetic of a retransmitted octet. The queue's octet at ISS + 1 + m that
names the same sequence number as the text octet at `seq + i` is the same stream position:
both lie within one window below SND.MAX, and SND.UNA sits at ISS + U. -/
theorem retrans_index (iss una max seq i N F U m kU len buflen : Nat)
    (hiu : iss < una) (hum : una ≤ max) (hspan : max - una ≤ 1073741826)
    (hune : una ≤ seq) (hsm : seq + i < max)
    (hN : N + 1 + F = max - iss) (hF : F ≤ 1)
    (e2 : una % 4294967296 = (iss + U) % 4294967296)
    (e3 : (iss + (1 + m)) % 4294967296 = (seq + i) % 4294967296)
    (huLe : U ≤ 1 + N + F) (hspanU : 1 + N ≤ U + 2 ^ 30 + 2 ^ 16)
    (hmN : m < N) (hUk : U < kU) (hkU2 : kU ≤ 1 + m + 65535)
    (hlen : len = una - iss - 1 + buflen) :
    len - buflen + (seq - una + i) = m := by
  have hU : U = una - iss := by omega
  subst hU
  omega

section Ctx

variable (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-- What a positive text gives: our SYN is acknowledged, the text starts at or past SND.UNA
inside the queue, and its first data octet is at SEG.SEQ. -/
theorem text_facts (ht : 0 < s'.built.plan.text.val) :
    row.send.iss.val < row.send.una.val ∧ textStart row = row.send.una.val ∧
      row.send.una.val ≤ s'.built.plan.seq.val ∧
      s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.send.una.val + row.send_buffer.len.val ∧
      seg.firstDataSeq = UInt32.ofNat s'.built.plan.seq.val := by
  obtain ⟨hune, hend, hsyn0⟩ := C.hspan ht
  have hiu : row.send.iss.val < row.send.una.val :=
    TcpLayerTopTimersRowEmitStreamSendData.text_iss_lt_una C.hff C.hspan C.ready.iss_una
      (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2
      (fun h1 h2 => C.hrm0.syn_unacked_no_text C.hft h2 h1) C.hreads.closing_no_text ht
  refine ⟨hiu, by unfold textStart; omega, hune, hend, ?_⟩
  unfold Segment.firstDataSeq; rw [C.hsyn, hsyn0, C.hseq]; rfl

/-- SND.MAX is within one window of SND.UNA. -/
theorem max_span : row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val - row.send.una.val ≤ 1073741826 := by
  have f_max_span := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).send_room
  have := f_max_span.1
  exact ⟨C.ready.una_max, by omega⟩

/-- Where our FIN sits once sent, while the plan has text: at the end of the queue, below
SND.MAX. -/
theorem fin_pos (ht : 0 < s'.built.plan.text.val) (at0 : U64) (hf : row.send.fin = conn.Fin.Sent at0) :
    at0.val = row.send.una.val + row.send_buffer.len.val ∧ at0.val < row.send.max.val := by
  have f_fin_slot := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).fin_sent
  obtain ⟨_, hts, hune, hend, -⟩ := text_facts C ht
  have hpos := f_fin_slot at0 hf
  have hlt := (C.hreads.fin_past_iss C.hft at0 hf).2
  by_cases hle : row.send.una.val ≤ at0.val
  · have := hpos.1 hle
    rw [hts] at this
    exact ⟨this, hlt⟩
  · have := hpos.2 (by omega)
    omega

/-- The stream sent so far, by the row: `sendStream` reaches the queue's end and
`sentNew`, with our FIN, reaches SND.MAX (`send_buf_bytes`, `written_eq`, `send_max_le_buf`). -/
theorem stream_counts (ht : 0 < s'.built.plan.text.val) :
    (sendStream (entries inc.log)).length =
        row.send.una.val - row.send.iss.val - 1 + row.send_buffer.len.val ∧
      sentNew inc.agreed (entries inc.log) + 1 + (ourFinSeq inc.proto).isSome.toNat =
        row.send.max.val - row.send.iss.val := by
  have h4 := C.hft
  have hrm := C.hrm0
  obtain ⟨hiu, hts, hune, hend, -⟩ := text_facts C ht
  have hum := (max_span C).1
  have hmaxbuf := C.hRows.send_max_le_buf at_ row C.hslot h4
  have hsbb := hrm.send_buf_bytes h4
  dsimp only at hsbb
  have hslen := hsbb.1
  have hwr := hrm.written_eq h4
  unfold written at hwr
  rw [hts] at hwr
  cases hf : row.send.fin with
  | None =>
    have hnone := (hrm.fin_sent_iff h4).2 (Or.inl hf)
    rw [hnone]
    have hmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val := by
      have := hmaxbuf; rw [hf] at this; simpa using this
    rw [hts] at hmb
    simp only [hf] at hslen
    rw [hts] at hslen
    refine ⟨by omega, ?_⟩
    simp only [Option.isSome_none, Bool.toNat_false]
    have : max row.send.max.val row.send.una.val = row.send.max.val := by omega
    rw [this] at hwr
    omega
  | Queued =>
    have hnone := (hrm.fin_sent_iff h4).2 (Or.inr hf)
    rw [hnone]
    have hmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val := by
      have := hmaxbuf; rw [hf] at this; simpa using this
    rw [hts] at hmb
    simp only [hf] at hslen
    rw [hts] at hslen
    refine ⟨by omega, ?_⟩
    simp only [Option.isSome_none, Bool.toNat_false]
    have : max row.send.max.val row.send.una.val = row.send.max.val := by omega
    rw [this] at hwr
    omega
  | Sent at0 =>
    have hsome := (hrm.fin_sent_iff h4).1 at0 hf
    rw [hsome]
    obtain ⟨hat, hatm⟩ := fin_pos C ht at0 hf
    have hmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val + 1 := by
      have := hmaxbuf; rw [hf] at this
      simp only at this
      have hle : row.send.una.val ≤ at0.val := by omega
      simp only [hle, ↓reduceIte] at this
      exact this
    rw [hts] at hmb
    have hnlt : ¬ at0.val < row.send.una.val := by omega
    simp only [hf, hnlt, ↓reduceIte] at hslen
    rw [hts] at hslen
    refine ⟨by omega, ?_⟩
    simp only [Option.isSome_some, Bool.toNat_true]
    have : max row.send.max.val row.send.una.val = row.send.max.val := by omega
    rw [this] at hwr
    omega

/-! ## The data octets -/

/-- A retransmitted octet carries the value the queue holds at its sequence number. -/
theorem retrans_value (i : Nat) (hi : i < seg.data.length) (h : SentOctet)
    (hfind : (sentOctets inc.agreed inc.proto).find?
      (fun h => h.seq == UInt32.ofNat (s'.built.plan.seq.val + i)) = some h) :
    seg.data.getD i 0 = h.value := by
  have h4 := C.hft
  have ht : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
  obtain ⟨hiu, hts, hune, hend, -⟩ := text_facts C ht
  obtain ⟨hum, hspanmax⟩ := max_span C
  have htext_le : s'.built.plan.text.val ≤ 65535 :=
    TcpLayerTopTimersRowEmitStreamPush.ready_text_le _ _ _ _ row s'.built hd.len C.ready C.hspan
  have hseqmax : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hmaxiss : row.send.iss.val < row.send.max.val := by omega
  have hsnd := C.hrm0.snd_sync h4 hmaxiss
  dsimp only at hsnd
  obtain ⟨hissE, hunaE, -, -⟩ := hsnd
  have hdl := C.hdlen
  have hsb : sentBefore inc.agreed inc.proto (UInt32.ofNat (s'.built.plan.seq.val + i)) =
      decide (s'.built.plan.seq.val + i < row.send.max.val) :=
    C.hrm0.sent_before h4 (s'.built.plan.seq.val + i) (by rw [hts]; omega)
      (Nat.lt_min.mpr ⟨by rw [hts]; omega, by omega⟩)
  have hmem := List.mem_of_find?_eq_some hfind
  have hseqh : h.seq = UInt32.ofNat (s'.built.plan.seq.val + i) := by
    have := List.find?_some hfind
    simpa using this
  have hsm : s'.built.plan.seq.val + i < row.send.max.val := by
    have htrue : sentBefore inc.agreed inc.proto (UInt32.ofNat (s'.built.plan.seq.val + i)) = true := by
      unfold sentBefore
      exact List.any_eq_true.2 ⟨h, hmem, by simp [hseqh]⟩
    rw [hsb] at htrue
    exact of_decide_eq_true htrue
  obtain ⟨U, hasIss⟩ := stream_values C hissE
  obtain ⟨m, kU, hpos, hmN, -, -, -, hUk, hkU2, hval⟩ := hasIss.octets h hmem
  have huna := hasIss.una
  rw [hunaE] at huna
  obtain ⟨hslen, hNmax⟩ := stream_counts C ht
  have e2 := congrArg UInt32.toNat huna
  have e3 := congrArg UInt32.toNat (hpos.symm.trans hseqh)
  rw [ofNat_toNat, add_ofNat_mod] at e2
  rw [add_ofNat_mod, ofNat_toNat] at e3
  have hF : (ourFinSeq inc.proto).isSome.toNat ≤ 1 := by
    cases (ourFinSeq inc.proto).isSome <;> simp
  have hidx := retrans_index row.send.iss.val row.send.una.val row.send.max.val
    s'.built.plan.seq.val i (sentNew inc.agreed (entries inc.log))
    (ourFinSeq inc.proto).isSome.toNat U m kU (sendStream (entries inc.log)).length
    row.send_buffer.len.val hiu hum hspanmax hune hsm hNmax hF e2 e3 hasIss.uLe hasIss.span hmN
    hUk hkU2 hslen
  have hdat := data_stream C ht i hi
  rw [hidx] at hdat
  have hv : (sendStream (entries inc.log))[m]? = some h.value := hval
  rw [hv] at hdat
  exact (Option.some.inj hdat).symm

/-- A data octet not in the queue is new: at or past SND.MAX = SND.NXT, within the segment. -/
theorem new_in_range (i : Nat) (hi : i < seg.data.length)
    (hfind : (sentOctets inc.agreed inc.proto).find?
      (fun h => h.seq == UInt32.ofNat (s'.built.plan.seq.val + i)) = none) :
    (sndState inc.agreed inc.proto).iss = none ∨
      inRange32 (sndState inc.agreed inc.proto).nxt seg.data.length
        (UInt32.ofNat (s'.built.plan.seq.val + i)) = true := by
  have h4 := C.hft
  have ht : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
  obtain ⟨hiu, hts, hune, hend, -⟩ := text_facts C ht
  obtain ⟨hum, hspanmax⟩ := max_span C
  have htext_le : s'.built.plan.text.val ≤ 65535 :=
    TcpLayerTopTimersRowEmitStreamPush.ready_text_le _ _ _ _ row s'.built hd.len C.ready C.hspan
  have hseqmax : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hmaxiss : row.send.iss.val < row.send.max.val := by omega
  have hsnd := C.hrm0.snd_sync h4 hmaxiss
  dsimp only at hsnd
  obtain ⟨-, -, hnxtE, -⟩ := hsnd
  have hdl := C.hdlen
  have hsb : sentBefore inc.agreed inc.proto (UInt32.ofNat (s'.built.plan.seq.val + i)) =
      decide (s'.built.plan.seq.val + i < row.send.max.val) :=
    C.hrm0.sent_before h4 (s'.built.plan.seq.val + i) (by rw [hts]; omega)
      (Nat.lt_min.mpr ⟨by rw [hts]; omega, by omega⟩)
  right
  have hpast : row.send.max.val ≤ s'.built.plan.seq.val + i := by
    by_contra hlt
    have htrue : sentBefore inc.agreed inc.proto
        (UInt32.ofNat (s'.built.plan.seq.val + i)) = true := by
      rw [hsb]; exact decide_eq_true (by omega)
    unfold sentBefore at htrue
    obtain ⟨x, hx, hpx⟩ := List.any_eq_true.1 htrue
    exact List.find?_eq_none.1 hfind x hx hpx
  rw [hnxtE]
  have hil : i < s'.built.plan.text.val := by rw [← hdl]; exact hi
  apply inRange32_ofNat hpast
  · rw [hdl]; omega
  · rw [hdl]; omega

/-- Every data octet lies before our FIN. -/
theorem before_fin (i : Nat) (hi : i < seg.data.length) :
    ∀ f, ourFinSeq inc.proto = some f →
      lt32 (UInt32.ofNat (s'.built.plan.seq.val + i)) f = true := by
  have h4 := C.hft
  have hrm := C.hrm0
  have ht : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
  obtain ⟨_, _, hune, hend, -⟩ := text_facts C ht
  obtain ⟨_, hspanmax⟩ := max_span C
  have hdl := C.hdlen
  intro f hf
  cases hfr : row.send.fin with
  | None =>
    rw [(hrm.fin_sent_iff h4).2 (Or.inl hfr)] at hf
    cases hf
  | Queued =>
    rw [(hrm.fin_sent_iff h4).2 (Or.inr hfr)] at hf
    cases hf
  | Sent at0 =>
    rw [(hrm.fin_sent_iff h4).1 at0 hfr] at hf
    cases hf
    obtain ⟨hat, hatm⟩ := fin_pos C ht at0 hfr
    exact lt32_ofNat (by omega) (by omega)

/-! ## The FIN -/

/-- With SND.UNA = ISS a FIN-bearing plan has an empty buffer. -/
theorem fin_empty (hbit0 : s'.built.plan.flags.val.testBit 0 = true) :
    row.send.una = row.send.iss → row.send_buffer.len.val = 0 := by
  intro hu
  have hlen : row.send_buffer.len = 0#usize := by
    rcases (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 hu with h | h | h | h
    · have h0 := (C.hff.synSent_only h).2.1
      rw [h0] at hbit0; cases hbit0
    · exact C.hff.synRecv_fin_empty h hbit0
    · exact C.hrm0.syn_unacked_no_text C.hft hu h
    · exact C.hreads.closing_no_text h hu
  rw [hlen]; rfl

/-- A FIN that goes again goes at its own position (`fin_sent_fresh`, `FinOk`, `slot_wf`). -/
theorem fin_resent (hbit0 : s'.built.plan.flags.val.testBit 0 = true) (at0 : U64)
    (hfr : row.send.fin = conn.Fin.Sent at0) :
    s'.built.plan.seq.val + s'.built.plan.text.val = at0.val := by
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).edge_lt_limit
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).irs_le_next
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).irs_min
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).keep_alive_from
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).last_heard
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).max_lt_limit
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).max_window_limit
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).next_le_edge
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).next_le_max
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).outstanding_since
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).receive_shift_le
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).rto_max
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).rto_min
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).send_room
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).send_shift_le
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).send_window_limit
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_since
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).window_fits_shift
  have := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).window_limit
  have f_iss_una := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).iss_le_una
  have f_una_nxt := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  have f_fin_slot := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).fin_sent
  obtain ⟨-, -, -, hend_ge, hend_le⟩ := C.hfinOk hbit0
  have hend_ge' : row.send.una.val + row.send_buffer.len.val ≤
      s'.built.plan.seq.val + s'.built.plan.text.val := hend_ge
  rcases C.hff.fin_sent_fresh hbit0 at0 hfr with h | ⟨hseqn, hni⟩
  · exact h
  rcases C.hff.fin_sent_at_ge hbit0 at0 hfr with h | hle
  · exact h
  have hseqv : s'.built.plan.seq.val = row.send.next.val := by rw [hseqn]
  have hniv : row.send.next.val ≠ row.send.iss.val := fun e => hni (UScalar.eq_of_val_eq e)
  have hle' : row.send.next.val ≤ at0.val := hle
  have hat := (f_fin_slot at0 hfr).1 (by omega)
  have hts1 : textStart row = max row.send.una.val (row.send.iss.val + 1) := rfl
  by_cases hu : row.send.una = row.send.iss
  · have huv : row.send.una.val = row.send.iss.val := congrArg UScalar.val hu
    have hl := fin_empty C hbit0 hu
    rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht | ht
    · omega
    · have : s'.built.plan.seq.val + s'.built.plan.text.val ≤
          row.send.una.val + row.send_buffer.len.val := hend_le ht
      omega
  · have hne : row.send.una.val ≠ row.send.iss.val := fun e => hu (UScalar.eq_of_val_eq e)
    rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht | ht
    · omega
    · have : s'.built.plan.seq.val + s'.built.plan.text.val ≤
          row.send.una.val + row.send_buffer.len.val := hend_le ht
      omega

/-- A FIN sits at our FIN's position once sent, else at or past SND.NXT. -/
theorem fin_clause (hfinb : seg.header.flags.fin = true) :
    match ourFinSeq inc.proto with
    | some f => finSeqOf seg = f
    | none => le32 (sndState inc.agreed inc.proto).nxt (finSeqOf seg) = true := by
  have h4 := C.hft
  have hrm := C.hrm0
  have hbit0 : s'.built.plan.flags.val.testBit 0 = true := C.hfin.symm.trans hfinb
  obtain ⟨hfnn, hbit1, hu_seq, hend_ge, -⟩ := C.hfinOk hbit0
  have hend_ge' : row.send.una.val + row.send_buffer.len.val ≤
      s'.built.plan.seq.val + s'.built.plan.text.val := hend_ge
  have hnosyn : seg.header.flags.syn = false := C.hsyn.trans hbit1
  have htext_le : s'.built.plan.text.val ≤ 65535 :=
    TcpLayerTopTimersRowEmitStreamPush.ready_text_le _ _ _ _ row s'.built hd.len C.ready C.hspan
  have hseqmax : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hfs : finSeqOf seg = UInt32.ofNat (s'.built.plan.seq.val + s'.built.plan.text.val) := by
    rw [TcpProtoSpec.SendStream.finSeqOf_eq seg hfinb]
    unfold Segment.firstDataSeq
    rw [hnosyn, C.hseq, C.hdlen]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← UInt32.ofNat_add]
  rw [hfs]
  cases hfr : row.send.fin with
  | None => exact absurd hfr hfnn
  | Queued =>
    rw [(hrm.fin_sent_iff h4).2 (Or.inr hfr)]
    dsimp only
    obtain ⟨hseqn, hni⟩ := C.hff.fin_queued_at_next hbit0 hfr
    have hseqv : s'.built.plan.seq.val = row.send.next.val := by rw [hseqn]
    have hniv : row.send.next.val ≠ row.send.iss.val := fun e =>
      hni (UScalar.eq_of_val_eq e)
    have hnm : row.send.next.val ≤ row.send.max.val := C.ready.next_max
    have hin : row.send.iss.val ≤ row.send.next.val := C.ready.iss_next
    have hmaxiss : row.send.iss.val < row.send.max.val := by omega
    have hsnd := hrm.snd_sync h4 hmaxiss
    dsimp only at hsnd
    rw [hsnd.2.2.1]
    have hmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val := by
      have := C.hRows.send_max_le_buf at_ row C.hslot h4
      rw [hfr] at this; simpa using this
    have hiu : row.send.iss.val ≤ row.send.una.val := C.ready.iss_una
    have hmle : row.send.max.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val := by
      unfold textStart at hmb
      by_cases hu : row.send.una = row.send.iss
      · have huv : row.send.una.val = row.send.iss.val := congrArg UScalar.val hu
        have := fin_empty C hbit0 hu
        omega
      · have hne : row.send.una.val ≠ row.send.iss.val := fun e => hu (UScalar.eq_of_val_eq e)
        omega
    exact le32_ofNat hmle (by omega)
  | Sent at0 =>
    rw [(hrm.fin_sent_iff h4).1 at0 hfr]
    dsimp only
    rw [fin_resent C hbit0 at0 hfr]

end Ctx

/-! ## The clause -/

/-- **`SendSequenceOk` for the segment a row emits** (RFC 9293 sections 3.1, 3.4, 3.6). -/
theorem seqOk_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    SendSequenceOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg := by
  show SendSequenceOk inc.agreed inc.proto seg
  unfold SendSequenceOk
  split
  · trivial
  intro _
  refine ⟨fun hs => ?_, fun i hi => ?_, fun hfinb => fin_clause C hfinb⟩
  · have h := C.hff.syn_at_iss (C.hsyn.symm.trans hs)
    rw [C.hfin]
    exact h.2.2
  · have ht : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
    have hy : seg.firstDataSeq + UInt32.ofNat i = UInt32.ofNat (s'.built.plan.seq.val + i) := by
      rw [(text_facts C ht).2.2.2.2, ← UInt32.ofNat_add]
    dsimp only
    rw [hy]
    refine ⟨?_, before_fin C i hi⟩
    cases hfind : (sentOctets inc.agreed inc.proto).find?
        (fun h => h.seq == UInt32.ofNat (s'.built.plan.seq.val + i)) with
    | none => exact new_in_range C i hi hfind
    | some h => exact retrans_value C i hi h hfind

end TcpLayerTopEmitSendHSeqOk

#print axioms TcpLayerTopEmitSendHSeqOk.seqOk_of_ctx
