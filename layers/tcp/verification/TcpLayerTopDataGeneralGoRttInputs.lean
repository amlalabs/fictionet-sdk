import TcpLayerTopHandshakeSynRecvProcGo
import TcpLayerTopDataGeneralGoAdvReact
import TcpLayerTopDataGeneralGoAckInputs
import TcpLayerTopRowRecovery

/-! # The RTT inputs of the processed arrival past the ACK check (`TcpLayerTopDataGeneralGoRttInputs`)

Three producers of a processed arrival past the ACK check name the same RTT
inputs: ESTABLISHED (`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`), CLOSING
and LAST-ACK (`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs`) and
SYN-RECEIVED (`TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs`):

* the decision's RTTM sample `samp` (`Rx.d.rttSampleTicks`) and its timestamp
  witness (`hsamp` in `goStep_adv`; `CloseGoInputs` fixes `samp` to `sampOf`
  and `closeGoStep_of_inputs` proves the witness; the second conjunct in
  `SynRecvGoInputs`): RFC 7323 section 4.1,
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
* `ts_rtt_witness`: the Timestamps branch: the sample is the decision's own
  `rttSampleTicks` (`sampOf`), the TSval at the arrival less the echoed
  TSecr, with its age below 2^31 (RFC 7323 section 4.1, as `RttSamplesOk`
  states it). The echo need not be a TSval this end logged.
* `rtt_inputs_core`: both inputs for any row meeting the snd/karn clauses of
  `RowMatchesInc`; `open_rtt_inputs` (any `OpenEnv` row, so ESTABLISHED for
  `goStep_adv` and CLOSING / LAST-ACK for `CloseGoInputs`) and
  `synRecv_rtt_inputs` (the SYN-RECEIVED row after its clock step, for
  `SynRecvGoInputs`) read its premises off the invariants.

How each user plugs in:

* `goStep_adv`: `samp := sampOf c sg.stamps ack tv`, `hsamp :=
  (open_rtt_inputs …).1 bts (ce && ecnOn c)`; `optRtt := rttOf c sg.stamps
  ack tv`, `w_rtt_native := w_rtt_native_of hadv htv`, and the RTT clause of
  `hreact` is `(open_rtt_inputs …).2 bts (ce && ecnOn c) q`.
* `CloseGoInputs`: the same `samp` (fixed in its statement) and `optRtt`,
  with `bts` and `arv.ce && rxInWin c arv.segment && ecnOn c` at queue `[]`;
  `closeGoStep_of_inputs` passes `(open_rtt_inputs …).1` to `close_go_procOut`.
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
open TcpLayerTopCloseArriveAckSpec (ackRttSample)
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

/-- **The settle fact of a step whose RTT reaction is the run's own** (RFC 6298 section 3,
Karn's algorithm): when the processed row `c'` advanced SND.UNA to the lifted ACK `ack` past the
end of the segment an active marker times, with Timestamps off, the run took Karn's sample
(`arrive.rs` `sample_karn`), so the receive's RTT reaction `rttOf` is a sample. The timed send
went no later than the row's clock (`karn_sync`, the log's times). -/
theorem settle_of_rttOf {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {stamps : Option (U32 × U32)} {ack : U64} {tv : U32} {optRtt : Option Nat}
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (hstamps : c'.agreed.stamps = c.agreed.stamps)
    (huna : c.send.una.val < c'.send.una.val → c'.send.una = ack)
    (hrtt : optRtt = rttOf c stamps ack tv) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.send.una.val < c'.send.una.val → c.karn.seq.val ≤ c'.send.una.val →
      ∃ r, optRtt = some r := by
  intro hoff _ hact adv hcov
  have e := huna adv
  rw [e] at adv hcov
  have hoffc : c.agreed.stamps = .Off := by rw [← hstamps]; exact hoff
  obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hmatch0.karn_sync hft).1 hact
  have hsent : c.karn.sent_at.val ≤ c.now.val := by
    rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
  rw [hrtt, rttOf_of_advancing adv]
  simp only [ackRttSample, hoffc, hact, hcov, hsent, and_self, ↓reduceIte, Option.map_some]
  exact ⟨_, rfl⟩

/-- The old log's entries are no later than the row's clock (the host's times, `clock_inv`). -/
theorem entries_time_le_now {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now) :
    ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
    (by rw [hcs_nm]; simp)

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
    acksNew inc.agreed inc.proto x = true ∧
    -- SYN-RECEIVED (SND.UNA = ISS): the ACK acknowledges our SYN (section 3.10.7.4,
    -- fifth check, "If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state")
    (c.send.una = c.send.iss →
      (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true) := by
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
  refine ⟨postUna, ?_, fun hui => ?_⟩
  · unfold acksNew
    rw [una, postUna]
    exact serial_lt _ _ advancing (by omega)
  · have hissUna : (sndState inc.agreed inc.proto).iss = some (sndState inc.agreed inc.proto).una := by
      rw [iss, una, hui]
    rw [hupd]
    simp only [hissUna, adv32, beq_self_eq_true, Bool.and_self, Bool.or_true]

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
4.1, "The difference between a received TSecr value and the current
timestamp clock value provides an RTT measurement."): the sample
`ackRttSample` takes is the decision's own `rttSampleTicks`, the TSval at the
arrival less the echoed TSecr, with its age below 2^31. -/
theorem ts_rtt_witness {c : conn.Conn B E} {inc : Inc Msg} {x : Rx} {sg : arrive.Seg}
    {ack : U64} {tv value echo : U32}
    {sample : fictionet_core.rtt.TcpSample}
    (enabled : c.agreed.stamps = .On) (stamps : sg.stamps = some (value, echo))
    (negotiated : tsOkNow inc.agreed inc.proto = true)
    (acks : acksNew inc.agreed inc.proto x = true)
    (ticks : x.d.rttSampleTicks = tsSample c sg.stamps tv)
    (selected : ackRttSample c sg.stamps ack tv = some sample) :
    ReceiveRttWitness inc.agreed (entries inc.log) x
      (sample.acknowledged_at.val - sample.sent_at.val) := by
  by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have hval : (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val).toNat =
        (core.num.U32.wrapping_sub tv echo).val := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le accepted (by decide))]
    have hticks : x.d.rttSampleTicks =
        some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val) := by
      rw [ticks]
      simp only [tsSample, enabled, stamps, accepted, ↓reduceIte]
    refine ⟨acks, Or.inr ⟨negotiated, _, hticks, by rw [hval]; exact accepted, ?_⟩⟩
    change (core.num.U32.wrapping_sub tv echo).val - 0 = _
    rw [Nat.sub_zero, hval]
  · have rejected : ackRttSample c sg.stamps ack tv = none := by
      simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte]
    rw [rejected] at selected
    cases selected

#print axioms ts_rtt_witness

/-- **Both RTT inputs** for a row whose snd and Karn clauses
(`RowMatchesInc`) hold and whose ACK lifts to `ack`, in range when it
advances SND.UNA: the timestamp witness of `sampOf` and the RTT witness of
`rttOf`, for the decision at the row's clock with any octets, CE mark and
queue, and the sample `sampOf`. -/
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
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) sample,
      sampOf c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) ∧
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) r,
      rttOf c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c c.now.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) r) := by
  have post : ∀ x : Rx, x.arrival = arv → x.d.action = .process →
      c.send.una.val < ack.val →
      (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
      acksNew inc.agreed inc.proto x = true := by
    intro x hxa hact hadv
    have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
    have h := advancing_post_una matched four cyc issUna unaMax lim flight
      (by rw [hxseg]; exact decode.ack) hact (by rw [hxseg]; exact isAck) lift hadv
      (inRange hadv)
    exact ⟨h.1, h.2.1⟩
  refine ⟨?_, ?_⟩
  · intro bytes ceHon queued sample hs
    have hadv : c.send.una.val < ack.val := by
      by_contra h
      simp [sampOf, h] at hs
    rw [sampOf_of_advancing hadv] at hs
    exact ts_sample_witness rb key net decode tsNow noSyn noRst isAck offset tsval
      (fun x hxa hact => (post x hxa hact hadv).2) bytes ceHon queued _ sample hs
  · intro bytes ceHon queued r hr
    have hadv : c.send.una.val < ack.val := by
      by_contra h
      simp [rttOf, h] at hr
    rw [rttOf_of_advancing hadv] at hr
    obtain ⟨sample, hsel, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨postUna, acks⟩ := post
      (openRx c c.now.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) rfl rfl hadv
    cases hst : c.agreed.stamps with
    | Off =>
      exact karn_rtt_witness matched four issUna (by omega) (inRange hadv) postUna rfl hst hsel
    | On =>
      cases hstamps : sg.stamps with
      | none => simp [ackRttSample, hst, hstamps] at hsel
      | some pr =>
        obtain ⟨value, e⟩ := pr
        have negotiated : tsOkNow inc.agreed inc.proto = true := by
          rw [tsNow]; simp [rxTsOn, hst]
        exact ts_rtt_witness hst hstamps negotiated (by rw [← hstamps]; exact acks)
          (by rw [← hstamps]; exact sampOf_of_advancing hadv) hsel

#print axioms rtt_inputs_core

/-- **`goStep_adv`'s `w_karn_covered`** (RFC 6298 section 3, Karn's algorithm): on the
ESTABLISHED pre-FIN receive whose ACK advances SND.UNA, a Karn marker the run leaves
inactive with Timestamps off was covered by this ACK. The ACK stage keeps a marker it does
not cover (`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept`) and the receive
tail keeps the marker (`TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit`). -/
theorem karn_covered_open (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (synAcked : c.send.iss.val < c.send.una.val) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val := by
  intro off cleared wasActive
  obtain ⟨frame, -, -, -, -, marker, stamps, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom
      hle hedge hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  obtain ⟨ackMax, -, -, -, -, -, -, -, agreed, -⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback lwB lwE env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hgo hlift hadv frame
  have offBefore : c.agreed.stamps = .Off := by rw [← agreed, ← stamps]; exact off
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have kept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept iR iM eR eM lwB lwE
    c sg sack sack_len ack env.cold env.send_buf env.sacked env.iss_lo
    (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
    (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong env.rtt_valid
    env.rtt_bounded flight c2 (Or.inl hest) synAcked hadv ackMax hlift hgo
  by_contra covered
  have active := kept offBefore wasActive (Nat.lt_of_not_le covered)
  rw [← marker, cleared] at active
  cases active

#print axioms karn_covered_open

/-- A covered Karn marker,
sent no later than now (the log's entries are, `htime`), is sampled (`arrive.rs`
`sample_from_ack`). -/
theorem karn_sample_of_covered
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    (hm : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (hadv : c.send.una.val < ack.val) (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val) :
    c.agreed.stamps = .Off → c.karn.active = true → c.karn.seq.val ≤ ack.val →
      ∃ r, rttOf c stamps ack tv = some r := by
  intro off act cov
  obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hm.karn_sync four).1 act
  have time : c.karn.sent_at.val ≤ c.now.val := by
    rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
  rw [rttOf_of_advancing hadv]
  simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, off, act, cov, time, and_self,
    ↓reduceIte, Option.map_some]
  exact ⟨_, rfl⟩

#print axioms karn_sample_of_covered

end Witnesses

/-! ## The once-sent RTT clause (`honce` of `adv_reaction_rest_open`) -/

section Once

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem lt_of_lt32_ofNat {a b U : Nat} (ha : U ≤ a) (hb : U ≤ b)
    (sa : a - U < 2147483648) (sb : b - U < 2147483648)
    (h : lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true) : a < b := by
  rw [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32,
    decide_eq_true_eq] at h
  omega

/-- **`honce` of `adv_reaction_rest_open`, Timestamps off** (RFC 6298 section 3, "at least
one RTT measurement per RTT (unless that is not possible per Karn's algorithm)"): on an
advancing ACK, a once-sent stream segment whose sampling Karn permits (the ACK covers all of
it, no loss, RTO or retransmission since) has a sample after it in the log, or the run
samples now. A segment with no settling entry after it (`RowRecovery.karn_unsampled`) was
sent while the marker times a segment, and occupies the marker's last octet or only
positions from the marker's end on; the ACK covers it, so the marker is covered and the run
samples (`hsample`, from `rttOf`). -/
theorem once_rtt_karn
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt : Option Nat} {ack : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (four : HasFourTuple c.state) (off : c.agreed.stamps = .Off)
    (hts : tsOkNow inc.agreed (proj (entries inc.log) ++ [Event.received x]) = false)
    (hU : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (adv : c.send.una.val < ack) (ackMax : ack ≤ c.send.max.val)
    (postUna : (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una =
      UInt32.ofNat ack)
    (hsample : c.karn.active = true → c.karn.seq.val ≤ ack → ∃ r, optRtt = some r) :
    ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r := by
  intro i s n hi hs hss hso hy hposs
  have htk : (entries inc.log ++ [Entry.received x m]).take (entries inc.log).length =
      entries inc.log := List.take_left' rfl
  have htk1 : proj ((entries inc.log ++ [Entry.received x m]).take ((entries inc.log).length + 1)) =
      proj (entries inc.log) ++ [Event.received x] := by
    rw [List.take_of_length_le (by simp)]
    exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received (entries inc.log) x m
  have karnBranch := hposs.1
  rw [htk] at karnBranch
  obtain ⟨-, gap, whole⟩ := karnBranch (by rw [htk1]; exact hts)
  rw [htk1, postUna] at whole
  obtain ⟨y, hocc, hout, -⟩ := hy
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    (by omega) hout
  -- every octet of `s` is below the new SND.UNA, SEG.ACK
  have covered : ∀ zN, c.send.una.val ≤ zN → zN < c.send.max.val →
      occupies s.seg (UInt32.ofNat zN) = true → zN < ack := by
    intro zN hz1 hz2 hz
    have w : lt32 (UInt32.ofNat zN) (UInt32.ofNat ack) = true := whole s n hs _ hz
    exact lt_of_lt32_ofNat (U := c.send.una.val) hz1 (Nat.le_of_lt adv) (by omega) (by omega) w
  have settledOrSample : TcpLayerTopRowRecovery.KarnEv inc.agreed (entries inc.log) i →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r := by
    rintro (rtt | ⟨k, e, hik, hk, hke, hmm⟩)
    · exact Or.inl rtt
    · have g := gap k e hik hk (by rw [List.getElem?_append_left hk]; exact hke)
      rw [List.take_append_of_le_length (Nat.le_of_lt hk)] at g
      exfalso
      cases e with
      | lossDetected => exact g
      | timerExpired => exact g
      | sent z _ =>
        dsimp only at g hmm
        obtain ⟨y', hy'⟩ := hmm
        rw [g y'] at hy'
        cases hy'
      | _ => exact hmm
  by_cases settled : TcpLayerTopRowRecovery.KarnEv inc.agreed (entries inc.log) i
  · exact settledOrSample settled
  · have hlen : 0 < s.seg.segLen := by
      by_contra h0
      have h0' : s.seg.segLen = 0 := by omega
      unfold occupies inRange32 at hocc
      rw [h0'] at hocc
      revert hocc
      cases SerialArithmetic.distance SerialArithmetic.tcpBits s.seg.header.seq.toNat
        (UInt32.ofNat yN).toNat with
      | none => simp
      | some d => simp
    obtain ⟨act, below⟩ := hrec.karn_unsampled four off i s n hs hss hso hlen settled
    obtain ⟨unaM, mMax, -⟩ := (hm.karn_sync four).1 act
    refine Or.inr (hsample act ?_)
    rcases Nat.lt_or_ge yN c.karn.seq.val with lt | ge
    · have hoccT := below yN h1 h2 hocc lt
      have hcov := covered (c.karn.seq.val - 1) (by omega) (by omega) hoccT
      omega
    · have hcov := covered yN h1 h2 hocc
      omega

#print axioms once_rtt_karn

/-- **A TSval this end logged on a segment other than a reset is its timestamp clock at
the send** (RFC 7323 sections 3.2 and 5.4, `SendRules`). -/
theorem sent_tsval_clock {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tol : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Msg)} {reopened : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tol cfg a tr reopened)
    {k : Nat} {s : Tx} {n : SendMore} (hk : tr[k]? = some (.sent s n))
    (hrst : s.seg.header.flags.rst = false)
    {v : UInt32 × UInt32} (hv : v ∈ s.seg.tsValues) :
    v.1 = (cfgOf secret).tsValue net s.seg.header.srcPort s.seg.header.dstPort s.t := by
  have hlt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
  have hget : tr[k] = .sent s n := (List.getElem?_eq_some_iff.mp hk).2
  have split : tr = tr.take k ++ [Entry.sent s n] ++ tr.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k tr]
    rw [List.drop_eq_getElem_cons hlt, hget, List.append_assoc]
    rfl
  have hproj : proj tr = proj (tr.take k) ++ [Event.sent s] ++ proj (tr.drop (k + 1)) := by
    conv_lhs => rw [split]
    simp [proj, List.filterMap_append, Entry.event?]
  have mem : (proj (tr.take k), Event.sent s) ∈ withPrefix (proj tr) := by
    rw [hproj]
    apply TcpProtoSpec.SendStream.withPrefix_append_mem
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have ok := htr.events_ok _ mem
  obtain ⟨-, -, -, -, -, -, sendOk⟩ := ok
  have rules := sendOk.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, tsRule, -⟩ := rules
  rcases (tsRule v hv).1 with clock | ⟨isRst, -, -⟩
  · exact clock
  · rw [hrst] at isRst
    cases isRst

#print axioms sent_tsval_clock

/-- **`hecho` of `once_rtt_open`** (RFC 7323 section 4.1): on an advancing ACK with
Timestamps in use, an ACK whose first TSecr echoes the first TSval of a segment other
than a reset this end sent less than 2^31 ms before (`TsEchoRecent`) is sampled by the run:
that TSval is the clock at its send (`sent_tsval_clock`), so the run's `tx_tsval() - TSecr`
is the time since, below 2^31 (`arrive.rs` `sample`). -/
theorem echo_rtt_open {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {sg : arrive.Seg} {ack : U64} {tv : U32} {reopened : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) reopened)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (decode : SegRel sg x.seg) (clock : x.t = c.now.val)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296)
    (ports : ∀ y ∈ inc.proto.filterMap (fun ev => match ev with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received t => some (t.seg.header.dstPort, t.seg.header.srcPort)
        | _ => none),
      y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (hadv : c.send.una.val < ack.val) :
    tsOkNow inc.agreed inc.proto = true →
      TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length →
      ∃ r, rttOf c sg.stamps ack tv = some r := by
  intro negotiated echo
  have enabled : c.agreed.stamps = .On := by
    cases hst : c.agreed.stamps with
    | On => rfl
    | Off => rw [tsNow] at negotiated; simp [rxTsOn, hst] at negotiated
  obtain ⟨x', m', hj, q, hq, k, s, n, hkj, hk, hsrst, hle, hage, v, hv, hecho⟩ := echo
  have same : x' = x := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
    exact hj.1.symm
  rw [same] at hq hle hage
  have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [List.getElem?_append_left hkj] at hk
  cases hstamps : sg.stamps with
  | none =>
    have := decode.stamps
    rw [hstamps, hq] at this
    simp at this
  | some pr =>
    obtain ⟨value, echoed⟩ := pr
    have head : (UInt32.ofNat value.val, UInt32.ofNat echoed.val) = q := by
      have := decode.stamps
      rw [hstamps, hq] at this
      simpa using this
    -- the echoed TSval is the clock at the send of `s`
    have sentClock := sent_tsval_clock htr hk hsrst (List.mem_of_head? hv)
    -- `s` has the connection's ports
    have sentPorts : (s.seg.header.srcPort, s.seg.header.dstPort) =
        (x.seg.header.dstPort, x.seg.header.srcPort) := by
      apply ports
      have hent : Entry.sent s n ∈ entries inc.log := List.mem_of_getElem? hk
      rw [List.mem_filterMap]
      refine ⟨.sent s, ?_, rfl⟩
      show Event.sent s ∈ (entries inc.log).filterMap Entry.event?
      rw [List.mem_filterMap]
      exact ⟨_, hent, rfl⟩
    obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj sentPorts
    rw [srcEq, dstEq] at sentClock
    -- the run's TSval is the clock now
    obtain ⟨native, nativeRun, nativeClock⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
    rw [tsval] at nativeRun
    obtain rfl := Result.ok_injective nativeRun
    have period : UScalar.size UScalarTy.U32 = 4294967296 := by
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
      rfl
    have tvBound : tv.val < 4294967296 := tv.hBounds
    have echoBound : echoed.val < 4294967296 := echoed.hBounds
    have nowNat : tv.val = (c.now.val + c.send_cold.ts_offset.val) % 4294967296 := by
      have h := congrArg UInt32.toNat nativeClock
      rw [UInt32.toNat_ofNat_of_lt' tvBound, UInt32.toNat_add, UInt32.toNat_ofNat',
        UInt32.toNat_ofNat'] at h
      rw [h2] at h
      omega
    have echoNat : echoed.val =
        (tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort + s.t) % 4294967296 := by
      have h1 : v.1 = q.2 := hecho
      rw [← head] at h1
      rw [sentClock] at h1
      have h := congrArg UInt32.toNat h1
      simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq,
        UInt32.toNat_ofNat'] at h
      rw [h2] at h
      omega
    have age : (core.num.U32.wrapping_sub tv echoed).val < 2147483648 := by
      rw [core.num.U32.wrapping_sub_val_eq, period, nowNat, echoNat, offset, ← clock]
      omega
    rw [rttOf_of_advancing hadv]
    simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, enabled, hstamps, age, ↓reduceIte,
      Option.map_some]
    exact ⟨_, rfl⟩

#print axioms echo_rtt_open

/-- **`honce` of `adv_reaction_rest_open`**: Timestamps off by `once_rtt_karn`; with
Timestamps on, from `hecho`: an ACK echoing a TSval this end sent less than 2^31 ms before
(`TsEchoRecent`) is sampled by the run. The RTT rules read Timestamps over the log through
the ACK, which leaves them as they were (`tsAfter`: an arrival that is no SYN changes
neither side's handshake SYNs). -/
theorem once_rtt_open
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt : Option Nat} {ack : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (four : HasFourTuple c.state)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (adv : c.send.una.val < ack) (ackMax : ack ≤ c.send.max.val)
    (postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack)
    (hsample : c.agreed.stamps = .Off → c.karn.active = true → c.karn.seq.val ≤ ack →
      ∃ r, optRtt = some r)
    (hecho : tsOkNow inc.agreed inc.proto = true →
      TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length →
      ∃ r, optRtt = some r) :
    ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r := by
  cases hst : c.agreed.stamps with
  | Off =>
    have hts : tsOkNow inc.agreed (inc.proto ++ [.received x]) = false := by
      rw [tsAfter, tsNow]; simp [rxTsOn, hst]
    exact once_rtt_karn hm hrec four hst hts hU hN hle flight adv ackMax postUna
      (hsample hst)
  | On =>
    have hts : tsOkNow inc.agreed inc.proto = true := by rw [tsNow]; simp [rxTsOn, hst]
    intro i s n _ _ _ _ _ hposs
    have htk1 : proj ((entries inc.log ++ [Entry.received x m]).take
        ((entries inc.log).length + 1)) = inc.proto ++ [Event.received x] := by
      rw [List.take_of_length_le (by simp)]
      exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received (entries inc.log) x m
    exact Or.inr (hecho hts (hposs.2 (by rw [htk1, tsAfter]; exact hts)))

#print axioms once_rtt_open


/-- **`honce` of `adv_reaction_rest_open`** for the run's own sample `rttOf c sg.stamps ack tv`,
from the row's invariants and its log alone: `once_rtt_open` with `hsample` from `karn_sample_of_covered` and `hecho` from
`echo_rtt_open`. -/
theorem honce_open {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {sg : arrive.Seg} {ack : U64} {tv : U32} {reopened : Bool}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (four : HasFourTuple c.state)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) reopened)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (hadv : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (decode : SegRel sg x.seg) (clock : x.t = c.now.val)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296)
    (ports : ∀ y ∈ inc.proto.filterMap (fun ev => match ev with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received t => some (t.seg.header.dstPort, t.seg.header.srcPort)
        | _ => none),
      y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r :=
  once_rtt_open hm hrec four tsNow tsAfter hU hN hle flight hadv ackMax postUna
    (karn_sample_of_covered hm four hadv htime)
    (echo_rtt_open (iR := iR) (iM := iM) (eR := eR) (eM := eM) (m := m) htr tsNow decode clock
      offset ports tsval hadv)

#print axioms honce_open

end Once

/-! ## The users -/

section Users

/-- The row's TSval offset is the one the RFC clock gives its connection
(`RowsInv.ts_offset_sync`), read at the pair's network and ports. -/
theorem ts_offset_of_pair {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
theorem open_rtt_inputs {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv) :
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) sample,
      sampOf c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) r,
      rttOf c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c c.now.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) r) := by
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
    hlift inRange htv

#print axioms open_rtt_inputs

/-- **The RTT inputs on the SYN-RECEIVED row after its clock step**
(`SynRecvGoInputs`): `samp := sampOf c sg.stamps ack tv` and `optRtt :=
rttOf c sg.stamps ack tv` for `c := { row with now := eff }`, the ACK in
range as `SynRecvGoInputs`' ACK premise states it. -/
theorem synRecv_rtt_inputs {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst ({ row with now := eff } : conn.Conn Bf Rn) = ok tv) :
    let c : conn.Conn Bf Rn := { row with now := eff }
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) sample,
      sampOf c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c eff.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort eff.val - v.2) ∧
    (∀ (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) r,
      rttOf c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c eff.val bytes arv .process ceHon queued (sampOf c sg.stamps ack tv)) r) := by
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
    hseg hsyn hrst hack offset hlift (fun _ => hle) htv

#print axioms synRecv_rtt_inputs

end Users

end TcpLayerTopDataGeneralGoRttInputs
