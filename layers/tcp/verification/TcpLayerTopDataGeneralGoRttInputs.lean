import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopHandshakeSynRecvGoStep

/-! # The RTT inputs of the processed arrival past the ACK check (`TcpLayerTopDataGeneralGoRttInputs`)

Three producers of a processed arrival past the ACK check name the same RTT
inputs: ESTABLISHED (`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`), CLOSING
and LAST-ACK (`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs`) and
SYN-RECEIVED (`TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs`):

* the decision's RTTM sample `samp` (`Rx.d.rttSampleTicks`) and its timestamp
  witness (`hsamp` in `goStep_adv`, the first conjunct after the `let`s in
  `CloseGoInputs`, the second in `SynRecvGoInputs`): RFC 7323 section 4.1,
  the current TSval less the echoed TSecr, taken on an ACK of new data with
  Timestamps in use;
* the RTT reaction `optRtt` of the receive and its match against the log,
  the clause `∀ r, optRtt = some r → ReceiveRttWitness a (entries inc.log) x r`
  of `AdvReactionOk` (RFC 6298 section 3 and Karn's rule; RFC 7323 section
  4.1), with `optRtt` the run's own sample (`goStep_adv`'s `w_rtt_native`).

This module produces both from the native run for the ordinary arrival, the
same way for every state:

* `sampOf`: the native measurement `tx_tsval() - TSecr` (`arrive.rs`
  `sample`) when Timestamps are on, the ACK advances SND.UNA and the age is
  below 2^31; `rttOf`: `ackRttSample`'s duration when the ACK advances.
* `advancing_post_una`: on an ACK the check accepts that advances SND.UNA,
  the log's SND.UNA after the receive is SEG.ACK and `acksNew` holds
  (`RowMatchesInc.snd_sync`).
* `ts_sample_witness`: the timestamp witness of `sampOf`
  (`TcpLayerTopDataGeneralGoHost.rttm_ok_open_native_timestamp`).
* `karn_rtt_witness`: the Karn branch of `ReceiveRttWitness` (Timestamps
  off), from `RowMatchesInc.karn_sync` through
  `TcpLayerTopDataGeneralGoAckObs.karn_sample_history`.
* `ts_rtt_witness`: the Timestamps branch, from `EchoSent`: the echoed TSecr
  is the TSval of a segment of the log sent less than 2^32 ms ago.
  `ReceiveRttWitness` (like `RttSamplesOk`) asks for such a segment; the
  native run takes any echo whose age is below 2^31, so this is the one
  named hypothesis (`EchoSentOn`).
* `rtt_inputs_core`: both inputs for any row meeting the snd/karn clauses of
  `RowMatchesInc`; `open_rtt_inputs` (any `OpenEnv` row, so ESTABLISHED for
  `goStep_adv` and CLOSING / LAST-ACK for `CloseGoInputs`) and
  `synRecv_rtt_inputs` (the SYN-RECEIVED row after its clock step, for
  `SynRecvGoInputs`) read its premises off the invariants.

How each user plugs in:

* `goStep_adv`: `samp := sampOf c sg.stamps ack tv`, `hsamp :=
  (open_rtt_inputs …).1 bts (ce && ecnOn c)`; `optRtt := rttOf c sg.stamps
  ack tv`, `w_rtt_native := w_rtt_native_of hadv htv`, and the RTT clause of
  `hreact` is `(open_rtt_inputs …).2 bts (ce && ecnOn c) q samp`.
* `CloseGoInputs`: the same `samp` and `optRtt`, with `bts` and
  `arv.ce && ecnOn c` at queue `[]`.
* `SynRecvGoInputs`: `samp := sampOf { row with now := eff } sg.stamps ack
  tv` and `optRtt := rttOf …` on the row after its clock step, with
  `synRecv_rtt_inputs` at `segIn.bytes`, `ceHonOf …` and the decision's
  queue.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopCloseArriveAckSpec (ackRttSample ack_timestamp_elapsed)
open TcpLayerTopDataProcBurst (ReceiveRttWitness)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoRttInputs

/-! ## The samples -/

section Samples

variable {B E : Type}

/-- The decision's RTTM sample (RFC 7323 section 4.1): the current TSval `tv`
less the echoed TSecr when Timestamps are on, none when the age is 2^31 or
more (`arrive.rs` `sample` takes no sample then). -/
def tsSample (c : conn.Conn B E) (stamps : Option (U32 × U32)) (tv : U32) : Option UInt32 :=
  match c.agreed.stamps, stamps with
  | .On, some (_, echo) =>
    if (core.num.U32.wrapping_sub tv echo).val < 2147483648 then
      some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val)
    else none
  | _, _ => none

/-- The decision's RTTM sample of an arrival whose ACK lifts to `ack`: taken
only on an ACK that advances SND.UNA (`sample_from_ack` runs only there). -/
def sampOf (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64) (tv : U32) :
    Option UInt32 :=
  if c.send.una.val < ack.val then tsSample c stamps tv else none

/-- The receive's RTT reaction: the duration of the sample the run takes
(`ackRttSample`), on an ACK that advances SND.UNA. -/
def rttOf (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64) (tv : U32) :
    Option Nat :=
  if c.send.una.val < ack.val then
    (ackRttSample c stamps ack tv).map fun sample => sample.acknowledged_at.val - sample.sent_at.val
  else none

/-- The echoed TSecr `echo` is the TSval of a segment of the log `tr`, sent
at most 2^32 - 1 ms before `t` (RFC 7323 section 4.1: the TSecr echoes a TSval
this end sent). -/
def EchoSent (c : conn.Conn B E) (tr : List (Entry Msg)) (t : Nat) (echo : U32) : Prop :=
  ∃ (i : Nat) (sent : Tx) (more : SendMore) (sentStamp : UInt32 × UInt32),
    sentStamp ∈ sent.seg.tsValues ∧ i < tr.length ∧ tr[i]? = some (Entry.sent sent more) ∧
    UInt32.ofNat echo.val = sentStamp.1 ∧
    sentStamp.1 = UInt32.ofNat sent.t + UInt32.ofNat c.send_cold.ts_offset.val ∧
    sent.t ≤ t ∧ t - sent.t < 4294967296

/-- `EchoSent` for the echo a sample is taken from: Timestamps on, the
segment's TSopt `(value, echo)`, and an age below 2^31. -/
def EchoSentOn (c : conn.Conn B E) (tr : List (Entry Msg)) (stamps : Option (U32 × U32))
    (tv : U32) : Prop :=
  ∀ value echo, c.agreed.stamps = .On → stamps = some (value, echo) →
    (core.num.U32.wrapping_sub tv echo).val < 2147483648 → EchoSent c tr c.now.val echo

theorem sampOf_of_advancing {c : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    {tv : U32} (hadv : c.send.una.val < ack.val) :
    sampOf c stamps ack tv = tsSample c stamps tv := by
  simp only [sampOf, hadv, ↓reduceIte]

theorem rttOf_of_advancing {c : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    {tv : U32} (hadv : c.send.una.val < ack.val) :
    rttOf c stamps ack tv =
      (ackRttSample c stamps ack tv).map fun sample =>
        sample.acknowledged_at.val - sample.sent_at.val := by
  simp only [rttOf, hadv, ↓reduceIte]

end Samples

/-! ## The witnesses, for any row -/

section Witnesses

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `goStep_adv`'s `w_rtt_native` for `rttOf`. -/
theorem w_rtt_native_of {c : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    {tv : U32} (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    ∀ tv' : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv' →
      rttOf c stamps ack tv =
        (ackRttSample c stamps ack tv').map fun sample =>
          sample.acknowledged_at.val - sample.sent_at.val := by
  intro tv' htv'
  rw [htv] at htv'
  obtain rfl := TcpLayerArrive.ok_inj htv'
  exact rttOf_of_advancing hadv

private theorem ofNat32_lifted (base s : Nat) (hge : 4294967296 ≤ base) (hs : s < 4294967296) :
    UInt32.ofNat (lifted base s) = UInt32.ofNat s := by
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat']
  have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq base s hge hs, Nat.mod_eq_of_lt hs]

private theorem serial_lt (a b : Nat) (ordered : a < b) (span : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  simp only [TcpProtoSpec.Before.lt32,
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt ordered) (by omega),
    Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> omega

/-- An ACK the check accepts (`SND.UNA < SEG.ACK ≤ SND.MAX` on the lifted
line) moves the log's SND.UNA to SEG.ACK, so the receive acknowledges new
data (`acksNew`): RFC 9293 section 3.10.7.4, fifth check, "If SND.UNA <
SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK". -/
theorem advancing_post_una
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {sg : arrive.Seg} {ack : U64}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (cyc : seq.CYCLE.val ≤ c.send.iss.val) (issUna : c.send.iss.val ≤ c.send.una.val)
    (unaMax : c.send.una.val ≤ c.send.max.val) (lim : c.send.max.val < seq.LIMIT.val)
    (flight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (ackField : x.seg.header.ack = UInt32.ofNat sg.ack.val)
    (process : x.d.action = .process) (isAck : x.seg.header.flags.ack = true)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val) :
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
    acksNew inc.agreed inc.proto x = true := by
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by omega
  have hU2 : c.send.una.val < 2 ^ 62 := by omega
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [lift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  have hxack : x.seg.header.ack = UInt32.ofNat ack.val := by
    rw [ackField, hackv, ofNat32_lifted _ _ hU haw]
  obtain ⟨iss, una, nxt, -⟩ := matched.snd_sync four (by omega)
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [iss]; rfl
  have adv32 : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) = true := by
    rw [una, nxt, hxack, Bool.and_eq_true]
    exact ⟨serial_lt _ _ advancing (by omega),
      TcpLayerTopDataProcPos.le32_ofNat_true ackMax (by omega)⟩
  have hupd := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack inc.agreed
    inc.proto x process isAck hiss
  dsimp only at hupd
  have postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat ack.val := by
    rw [hupd]
    simp only [adv32, ↓reduceIte]
    exact hxack
  refine ⟨postUna, ?_⟩
  unfold acksNew
  rw [una, postUna]
  exact serial_lt _ _ advancing (by omega)

#print axioms advancing_post_una

/-- The timestamp witness of the decision's sample (`sampOf`, RFC 7323
section 4.1): Timestamps are in use, the ACK acknowledges new data, and the
sample is the TSval at the arrival less the segment's TSecr. -/
theorem ts_sample_witness (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {sg : arrive.Seg} {arv : Arrival}
    {tv : U32}
    (decode : SegRel sg arv.segment) (tsNow : tsOkNow a p = rxTsOn c)
    (noSyn : arv.segment.header.flags.syn = false) (noRst : arv.segment.header.flags.rst = false)
    (isAck : arv.segment.header.flags.ack = true)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (acks : ∀ x : Rx, x.arrival = arv → x.d.action = .process → acksNew a p x = true)
    (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32) :
    ∀ sample, tsSample c sg.stamps tv = some sample →
      tsOkNow a p = true ∧
      acksNew a p (openRx c c.now.val bytes arv .process ceHon queued samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2 := by
  intro sample hs
  cases hst : c.agreed.stamps with
  | Off => simp [tsSample, hst] at hs
  | On =>
    cases hstamps : sg.stamps with
    | none => simp [tsSample, hst, hstamps] at hs
    | some pr =>
      obtain ⟨value, echo⟩ := pr
      by_cases age : (core.num.U32.wrapping_sub tv echo).val < 2147483648
      · simp only [tsSample, hst, hstamps, age, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        have negotiated : tsOkNow a p = true := by rw [tsNow]; simp [rxTsOn, hst]
        have rttm := TcpLayerTopDataGeneralGoHost.rttm_ok_open_native_timestamp rb key net
          (p := p) (bytes := bytes) (ce := ceHon) (queued := queued)
          decode hstamps hst negotiated noSyn noRst isAck offset tsval (acks _ rfl rfl)
        obtain ⟨-, -, -, -, -, q, hq, htsv, hsample⟩ := rttm
        exact ⟨negotiated, acks _ rfl rfl, q, hq, htsv, hsample⟩
      · simp only [tsSample, hst, hstamps, age, ↓reduceIte] at hs
        cases hs

#print axioms ts_sample_witness

/-- The Karn branch of the receive's RTT witness (RFC 6298 section 3,
Timestamps off): the sample `ackRttSample` takes is the time since the
timed segment's only send, newly acknowledged by this ACK. -/
theorem karn_rtt_witness
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    {sample : fictionet_core.rtt.TcpSample}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (issUna : c.send.iss.val ≤ c.send.una.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (ackMax : ack.val ≤ c.send.max.val)
    (postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (clock : x.t = c.now.val) (off : c.agreed.stamps = .Off)
    (selected : ackRttSample c stamps ack tv = some sample) :
    ReceiveRttWitness inc.agreed (entries inc.log) x
      (sample.acknowledged_at.val - sample.sent_at.val) := by
  by_cases picked : c.karn.active = true ∧ c.karn.seq.val ≤ ack.val ∧
      c.karn.sent_at.val ≤ c.now.val
  · simp only [ackRttSample, off, picked, true_and, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    obtain ⟨acks, i, sent, more, index, entry, stream, covered, elapsed, once⟩ :=
      TcpLayerTopDataGeneralGoAckObs.karn_sample_history matched four picked.1 issUna flight
        picked.2.1 ackMax postUna clock
    exact ⟨acks, Or.inl ⟨i, sent, more, index, entry, stream, covered, elapsed, once⟩⟩
  · simp [ackRttSample, off, picked] at selected

#print axioms karn_rtt_witness

/-- The Timestamps branch of the receive's RTT witness (RFC 7323 section
4.1): with the echoed TSecr the TSval of a logged segment sent less than
2^32 ms ago (`EchoSent`), the sample `ackRttSample` takes is the time since
that send. -/
theorem ts_rtt_witness {c : conn.Conn B E} {inc : Inc Msg} {x : Rx} {sg : arrive.Seg}
    {arv : Arrival} {ack : U64} {tv value echo : U32}
    {sample : fictionet_core.rtt.TcpSample}
    (decode : SegRel sg arv.segment) (arrival : x.arrival = arv) (clock : x.t = c.now.val)
    (enabled : c.agreed.stamps = .On) (stamps : sg.stamps = some (value, echo))
    (negotiated : tsOkNow inc.agreed inc.proto = true)
    (acks : acksNew inc.agreed inc.proto x = true)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (echoSent : EchoSent c (entries inc.log) x.t echo)
    (selected : ackRttSample c sg.stamps ack tv = some sample) :
    ReceiveRttWitness inc.agreed (entries inc.log) x
      (sample.acknowledged_at.val - sample.sent_at.val) := by
  obtain ⟨i, sent, more, sentStamp, sentHasStamp, index, entry, echoMatches, encoded,
    chronology, fresh⟩ := echoSent
  have rxStamp : (UInt32.ofNat value.val, UInt32.ofNat echo.val) ∈ x.seg.tsValues := by
    change (UInt32.ofNat value.val, UInt32.ofNat echo.val) ∈ x.arrival.segment.tsValues
    rw [arrival]
    apply List.mem_of_head?
    exact (by simpa only [stamps, Option.map_some] using decode.stamps.symm)
  by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have elapsed := ack_timestamp_elapsed iR iM eR eM c tsval (echoMatches.trans encoded)
      (by rw [← clock]; exact chronology)
    rw [← clock, Nat.mod_eq_of_lt fresh] at elapsed
    refine ⟨acks, Or.inr ⟨negotiated, i, sent, more, index, entry, ?_,
      (UInt32.ofNat value.val, UInt32.ofNat echo.val), rxStamp, sentStamp, sentHasStamp,
      echoMatches⟩⟩
    change (core.num.U32.wrapping_sub tv echo).val - 0 = x.t - sent.t
    rwa [Nat.sub_zero]
  · have rejected : ackRttSample c sg.stamps ack tv = none := by
      simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte]
    rw [rejected] at selected
    cases selected

#print axioms ts_rtt_witness

/-- **Both RTT inputs** for a row whose snd and Karn clauses
(`RowMatchesInc`) hold and whose ACK lifts to `ack`, in range when it
advances SND.UNA: the timestamp witness of `sampOf` and the RTT witness of
`rttOf`, for the decision at the row's clock with any octets, CE mark,
queue and sample. -/
theorem rtt_inputs_core (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64} {tv : U32}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (cyc : seq.CYCLE.val ≤ c.send.iss.val) (issUna : c.send.iss.val ≤ c.send.una.val)
    (unaMax : c.send.una.val ≤ c.send.max.val) (lim : c.send.max.val < seq.LIMIT.val)
    (flight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (decode : SegRel sg arv.segment)
    (noSyn : arv.segment.header.flags.syn = false) (noRst : arv.segment.header.flags.rst = false)
    (isAck : arv.segment.header.flags.ack = true)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (inRange : c.send.una.val < ack.val → ack.val ≤ c.send.max.val)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (echo : EchoSentOn c (entries inc.log) sg.stamps tv) :
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) sample,
      sampOf c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) ∧
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32) r,
      rttOf c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c c.now.val bytes arv .process ceHon queued samp) r) := by
  have post : ∀ x : Rx, x.arrival = arv → x.d.action = .process →
      c.send.una.val < ack.val →
      (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
      acksNew inc.agreed inc.proto x = true := by
    intro x hxa hact hadv
    have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
    exact advancing_post_una matched four cyc issUna unaMax lim flight
      (by rw [hxseg]; exact decode.ack) hact (by rw [hxseg]; exact isAck) lift hadv
      (inRange hadv)
  refine ⟨?_, ?_⟩
  · intro bytes ceHon queued sample hs
    have hadv : c.send.una.val < ack.val := by
      by_contra h
      simp [sampOf, h] at hs
    rw [sampOf_of_advancing hadv] at hs
    exact ts_sample_witness rb key net decode tsNow noSyn noRst isAck offset tsval
      (fun x hxa hact => (post x hxa hact hadv).2) bytes ceHon queued _ sample hs
  · intro bytes ceHon queued samp r hr
    have hadv : c.send.una.val < ack.val := by
      by_contra h
      simp [rttOf, h] at hr
    rw [rttOf_of_advancing hadv] at hr
    obtain ⟨sample, hsel, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨postUna, acks⟩ := post (openRx c c.now.val bytes arv .process ceHon queued samp)
      rfl rfl hadv
    cases hst : c.agreed.stamps with
    | Off =>
      exact karn_rtt_witness matched four issUna (by omega) (inRange hadv) postUna rfl hst hsel
    | On =>
      cases hstamps : sg.stamps with
      | none => simp [ackRttSample, hst, hstamps] at hsel
      | some pr =>
        obtain ⟨value, e⟩ := pr
        have accepted : (core.num.U32.wrapping_sub tv e).val < 2147483648 := by
          by_contra h
          simp only [ackRttSample, hst, hstamps, h, ↓reduceIte] at hsel
          cases hsel
        have negotiated : tsOkNow inc.agreed inc.proto = true := by
          rw [tsNow]; simp [rxTsOn, hst]
        exact ts_rtt_witness decode rfl rfl hst hstamps negotiated acks tsval
          (echo value e hst hstamps accepted) hsel

#print axioms rtt_inputs_core

end Witnesses

/-! ## The users -/

section Users

/-- The row's TSval offset is the one the RFC clock gives its connection
(`RowsInv.ts_offset_sync`), read at the pair's network and ports. -/
theorem ts_offset_of_pair {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network} {dp sp : UInt16}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (four : HasFourTuple c.state) (hpair : endsToPair c.ends = inc.pair)
    (hnet : network inc.pair = some net)
    (hdp : dp = inc.pair.localSocket.port) (hsp : sp = inc.pair.remoteSocket.port) :
    c.send_cold.ts_offset.val = tcpTsOffset key net dp sp % 4294967296 := by
  have hoff := hRows.ts_offset_sync at_ c hslot four
  dsimp only at hoff
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair hpair
  have hnet_eq : net = (match c.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.1] at hnet; exact Option.some.inj hnet.symm
  rw [hdp, hsp, hinfo.2.2.2.1, hinfo.2.2.2.2.1, hnet_eq]
  exact hoff

#print axioms ts_offset_of_pair

/-- **The RTT inputs on an open row** (ESTABLISHED for `goStep_adv`, CLOSING
and LAST-ACK for `CloseGoInputs`): `samp := sampOf c sg.stamps ack tv` with
its timestamp witness, and `optRtt := rttOf c sg.stamps ack tv` with its RTT
witness, from the run's ACK check (`arrive_ack_with` answers `Go`). -/
theorem open_rtt_inputs {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {tv : U32}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hecho : EchoSentOn c (entries inc.log) sg.stamps tv) :
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) sample,
      sampOf c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32) r,
      rttOf c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c c.now.val bytes arv .process ceHon queued samp) r) := by
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have inRange : c.send.una.val < ack.val → ack.val ≤ c.send.max.val := by
    intro _
    by_contra hr
    have dropped := (hout (Or.inr (by omega))).1
    cases dropped
  exact rtt_inputs_core config.receive_bytes key net hmatch0 four env.iss_lo env.iss_le_una
    env.una_le_max env.max_lim env.flight_le env.ts_now hseg hsyn hrst hack
    (ts_offset_of_pair hRows hslot four (hmatch0.pair_eq four) hnet hdst hsrc)
    hlift inRange htv hecho

#print axioms open_rtt_inputs

/-- **The RTT inputs on the SYN-RECEIVED row after its clock step**
(`SynRecvGoInputs`): `samp := sampOf c sg.stamps ack tv` and `optRtt :=
rttOf c sg.stamps ack tv` for `c := { row with now := eff }`, the ACK in
range as `SynRecvGoInputs`' ACK premise states it. -/
theorem synRecv_rtt_inputs {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {arv : Arrival} {sg : arrive.Seg} {ack : U64} {tv : U32}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ row)
    (hm1 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row)
      ({ row with now := eff } : conn.Conn Bf Rn) inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws)
      ({ row with now := eff } : conn.Conn Bf Rn) inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hle : ack.val ≤ row.send.max.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ({ row with now := eff } : conn.Conn Bf Rn) = ok tv)
    (hecho : EchoSentOn ({ row with now := eff } : conn.Conn Bf Rn) (entries inc.log) sg.stamps tv) :
    let c : conn.Conn Bf Rn := { row with now := eff }
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) sample,
      sampOf c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c eff.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort eff.val - v.2) ∧
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32) r,
      rttOf c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c eff.val bytes arv .process ceHon queued samp) r) := by
  intro c
  have fourRow : HasFourTuple row.state := by
    have h : row.state = .SynReceived := env.state
    rw [h]; trivial
  have four : HasFourTuple c.state := fourRow
  have offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296 :=
    ts_offset_of_pair (c := row) hRows hslot fourRow (hm1.pair_eq four) hnet hdst hsrc
  exact rtt_inputs_core config.receive_bytes key net hm1 four env.send_cycle env.send_iss_una
    (Nat.le_trans env.send_una_nxt env.send_nxt_max) env.send_max_lim env.send_span env.ts_now
    hseg hsyn hrst hack offset hlift (fun _ => hle) htv hecho

#print axioms synRecv_rtt_inputs

end Users

end TcpLayerTopDataGeneralGoRttInputs
