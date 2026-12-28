import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Ack.TableSample
import TcpLayer.Lemmas.Data.General.Go.Host.Rtt.GoSliceAdvancingRttObservation
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopCloseArriveAckSpec (ackRttSample ackRttSample_of_karn ackRttSample_of_own ownSentAt)
open TcpLayerTopDataGeneralGoAckObs (serial_lt)
open TcpLayerPathRetry (RowPathRetry)
open TcpLayerTopDataProcBurst (ReceiveRttWitness)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoRttInputs

section Samples

variable {B E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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
* `own_rtt_witness`: the branch of this end's own clock, from
  `RowMatchesInc.karn_sync` for the segment Karn's algorithm times
  (`karn_sample_history`) and from the row's `RowPathRetry` for one the packet
  table shows (`table_sample_history`).
* `ts_rtt_witness`: the Timestamps branch: the sample is the decision's own
  `rttSampleTicks` (`sampOf`), the TSval at the arrival less the echoed
  TSecr, with its age below 2^31 (RFC 7323 section 4.1, as `RttSamplesOk`
  states it). The echo need not be a TSval this end logged.
* `ts_inputs_core` and `rtt_witness_core`: the inputs for any row meeting the
  snd/karn clauses of `RowMatchesInc`. `open_ts_sample` and `open_rtt_witness`
  (any `OpenEnv` row, so ESTABLISHED for `goStep_adv` and CLOSING / LAST-ACK for
  `CloseGoInputs`) and `synRecv_rtt_inputs` (the SYN-RECEIVED row after its
  clock step, for `SynRecvGoInputs`) read their premises off the invariants.

How each user plugs in:

* `goStep_adv`: `samp := sampOf lwE c sg.stamps ack tv`, `hsamp :=
  open_ts_sample … bts (ce && ecnOn c)`; `optRtt := rttOf lwE c sg.stamps
  ack tv`, `w_rtt_native := w_rtt_native_of hadv htv`, and the RTT clause of
  `hreact` is `open_rtt_witness … bts (ce && ecnOn c) q`.
* `CloseGoInputs`: the same `samp` (fixed in its statement) and `optRtt`,
  with `bts` and `arv.ce && rxInWin c arv.segment && ecnOn c` at queue `[]`;
  `closeGoStep_of_inputs` passes `open_ts_sample …` to `close_go_procOut`.
* `SynRecvGoInputs`: `samp := sampOf { row with now := eff } sg.stamps ack
  tv` and `optRtt := rttOf …` on the row after its clock step, with
  `synRecv_rtt_inputs` at `segIn.bytes`, `ceHonOf …` and the decision's
  queue.
-/

/-! ## The samples -/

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
only on an ACK that advances SND.UNA when this end's own clock has no
measurement (`sample_from_ack` takes that one first, then Timestamps). -/
def sampOf (_ : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (tv : U32) : Option UInt32 :=
  if c.send.una.val < ack.val ∧ ownSentAt eR eM c c.incarnation.send.una ack = none then
    tsSample c stamps tv
  else none

/-- The receive's RTT reaction: the duration of the sample the run takes
(`ackRttSample`), on an ACK that advances SND.UNA. -/
def rttOf (_ : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (tv : U32) : Option Nat :=
  if c.send.una.val < ack.val then
    (ackRttSample eR eM c stamps c.incarnation.send.una ack tv).map
      fun sample => sample.acknowledged_at.val - sample.sent_at.val
  else none

variable {lwE : PoolProofs.Lawful eR eM}

theorem sampOf_of_advancing {c : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    {tv : U32} (hadv : c.send.una.val < ack.val)
    (own : ownSentAt eR eM c c.incarnation.send.una ack = none) :
    sampOf lwE c stamps ack tv = tsSample c stamps tv :=
  ite_eq_left ⟨hadv, own⟩

theorem rttOf_of_advancing {c : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    {tv : U32} (hadv : c.send.una.val < ack.val) :
    rttOf lwE c stamps ack tv =
      (ackRttSample eR eM c stamps c.incarnation.send.una ack tv).map fun sample =>
        sample.acknowledged_at.val - sample.sent_at.val :=
  ite_eq_left hadv

/-- An ACK that covers the segment Karn's algorithm times measures the time since its send. -/
theorem rttOf_of_karn {c : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    (hadv : c.send.una.val < ack.val) (active : c.karn.active = true)
    (covered : c.karn.seq.val ≤ ack.val) (past : c.karn.sent_at.val ≤ c.now.val) :
    rttOf lwE c stamps ack tv = some (c.now.val - c.karn.sent_at.val) := by
  rw [rttOf_of_advancing hadv, ackRttSample_of_karn eR eM active covered past]
  rfl

end Samples

section Witnesses

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The witnesses, for any row -/

/-- `goStep_adv`'s `w_rtt_native` for `rttOf`. -/
theorem w_rtt_native_of {lwE : PoolProofs.Lawful eR eM} {c : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    {tv : U32} (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    ∀ tv' : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv' →
      rttOf lwE c stamps ack tv =
        (ackRttSample eR eM c stamps c.incarnation.send.una ack tv').map fun sample =>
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
    (hmatch0 : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (huna : c.send.una.val < c'.send.una.val → c'.send.una = ack)
    (hrtt : optRtt = rttOf lwE c stamps ack tv) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.send.una.val < c'.send.una.val → c.karn.seq.val ≤ c'.send.una.val →
      ∃ r, optRtt = some r := by
  intro _ _ hact adv hcov
  have e := huna adv
  rw [e] at adv hcov
  obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hmatch0.karn_sync hft).1 hact
  have hsent : c.karn.sent_at.val ≤ c.now.val := by
    rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
  exact ⟨_, hrtt.trans (rttOf_of_karn adv hact hcov hsent)⟩

private theorem ofNat32_lifted (base s : Nat) (hge : 4294967296 ≤ base) (hs : s < 4294967296) :
    UInt32.ofNat (lifted base s) = UInt32.ofNat s := by
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat']
  have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq base s hge hs, Nat.mod_eq_of_lt hs]

/-- An ACK the check accepts (`SND.UNA < SEG.ACK ≤ SND.MAX` on the lifted
line) moves the log's SND.UNA to SEG.ACK, so the receive acknowledges new
data (`acksNew`): RFC 9293 section 3.10.7.4, fifth check, "If SND.UNA <
SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK". -/
theorem advancing_post_una
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {sg : arrive.Seg} {ack : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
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
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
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
    (kept : ∀ x : Rx, x.arrival = arv → x.d.action = .process →
      tsOkNow a (p ++ [.received x]) = tsOkNow a p)
    (noRst : arv.segment.header.flags.rst = false)
    (isAck : arv.segment.header.flags.ack = true)
    (offset : TsMay c → c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (acks : ∀ x : Rx, x.arrival = arv → x.d.action = .process → acksNew a p x = true)
    (x : Rx) (same : x.arrival = arv) (taken : x.d.action = .process) :
    ∀ sample, tsSample c sg.stamps tv = some sample →
      tsOkNow a p = true ∧ acksNew a p x = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb deviceMtu key).tsValue net arv.segment.header.dstPort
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
        have rttm := TcpLayerTopDataGeneralGoHost.rttm_ok_open_native_timestamp (deviceMtu := deviceMtu) rb key net
          (p := p) (bytes := []) (ce := false) (queued := [])
          decode hstamps hst negotiated kept noRst isAck (offset (Or.inl hst)) tsval (acks _ rfl rfl)
        obtain ⟨-, -, -, -, -, q, hq, htsv, hsample⟩ := rttm
        exact ⟨negotiated, acks x same taken, q, hq, htsv, hsample⟩
      · simp only [tsSample, hst, hstamps, age, ↓reduceIte] at hs
        cases hs

#print axioms ts_sample_witness

/-- The branch of this end's own clock in the receive's RTT witness (RFC 6298 section 3): the
sample is the time since the only send of a segment that this ACK newly acknowledges. -/
theorem own_rtt_witness
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {ack sentAt : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (table : RowFlightWf lwE c) (retry : RowPathRetry lwE c inc.agreed (entries inc.log))
    (issUna : c.send.iss.val ≤ c.send.una.val) (limit : c.send.max.val ≤ seq.LIMIT.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (acks : acksNew inc.agreed inc.proto x = true) (clock : x.t = c.now.val)
    (own : ownSentAt eR eM c c.incarnation.send.una ack = some sentAt) :
    ReceiveRttWitness inc.agreed (entries inc.log) x (c.now.val - sentAt.val) := by
  have chosen := (Option.filter_eq_some_iff.mp own).1
  split at chosen
  · rename_i picked
    cases chosen
    exact ⟨acks, Or.inl (TcpLayerTopDataGeneralGoAckObs.karn_sample_history matched four picked.1
      issUna flight picked.2 ackMax postUna clock).2⟩
  · split at chosen
    · cases chosen
    · exact ⟨acks, Or.inl (TcpLayerTopDataGeneralGoAckObs.table_sample_history table retry limit
        flight advancing ackMax postUna clock chosen)⟩

#print axioms own_rtt_witness

/-- The Timestamps branch of the receive's RTT witness (RFC 7323 section
4.1, "The difference between a received TSecr value and the current
timestamp clock value provides an RTT measurement."): when this end's own
clock has no measurement, the sample `ackRttSample` takes is the decision's own
`rttSampleTicks`, the TSval at the arrival less the echoed TSecr, with its age
below 2^31. -/
theorem ts_rtt_witness {c : conn.Conn B E} {inc : Inc Msg} {x : Rx} {sg : arrive.Seg}
    {ack : U64} {tv value echo : U32}
    {sample : fictionet_core.rtt.TcpSample}
    (own : ownSentAt eR eM c c.incarnation.send.una ack = none)
    (enabled : c.agreed.stamps = .On) (stamps : sg.stamps = some (value, echo))
    (negotiated : tsOkNow inc.agreed inc.proto = true)
    (acks : acksNew inc.agreed inc.proto x = true)
    (ticks : x.d.rttSampleTicks = tsSample c sg.stamps tv)
    (selected : ackRttSample eR eM c sg.stamps c.incarnation.send.una ack tv = some sample) :
    ReceiveRttWitness inc.agreed (entries inc.log) x
      (sample.acknowledged_at.val - sample.sent_at.val) := by
  by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · simp only [ackRttSample, own, ↓reduceIte, enabled, stamps, accepted, Option.some.injEq] at selected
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
  · have rejected : ackRttSample eR eM c sg.stamps c.incarnation.send.una ack tv = none := by
      simp only [ackRttSample, own, ↓reduceIte, enabled, stamps, accepted]
    rw [rejected] at selected
    cases selected

#print axioms ts_rtt_witness

/-- **The timestamp witness of `sampOf`** for a row whose snd clauses (`RowMatchesInc`) hold and
whose ACK lifts to `ack`, in range when it advances SND.UNA, for every decision that processes the
arrival. -/
theorem ts_inputs_core (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64} {tv : U32}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (cyc : seq.CYCLE.val ≤ c.send.iss.val) (issUna : c.send.iss.val ≤ c.send.una.val)
    (unaMax : c.send.una.val ≤ c.send.max.val) (lim : c.send.max.val < seq.LIMIT.val)
    (flight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (decode : SegRel sg arv.segment)
    (kept : ∀ x : Rx, x.arrival = arv → x.d.action = .process →
      tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto)
    (noRst : arv.segment.header.flags.rst = false)
    (isAck : arv.segment.header.flags.ack = true)
    (offset : TsMay c → c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (inRange : c.send.una.val < ack.val → ack.val ≤ c.send.max.val)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (x : Rx) (same : x.arrival = arv) (taken : x.d.action = .process) :
    ∀ sample, sampOf lwE c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2 := by
  intro sample hs
  by_cases hcond : c.send.una.val < ack.val ∧ ownSentAt eR eM c c.incarnation.send.una ack = none
  · rw [sampOf_of_advancing hcond.1 hcond.2] at hs
    refine ts_sample_witness rb key net decode tsNow kept noRst isAck offset tsval
      (fun y arrived processed => ?_) x same taken sample hs
    have segment : y.seg = arv.segment := congrArg (·.segment) arrived
    exact (advancing_post_una matched four cyc issUna unaMax lim flight (by rw [segment]; exact decode.ack)
      processed (by rw [segment]; exact isAck) lift hcond.1 (inRange hcond.1)).2.1
  · simp only [sampOf, hcond, ↓reduceIte] at hs
    cases hs

/-- **The RTT witness of `rttOf`** for a row whose snd and Karn clauses (`RowMatchesInc`), packet
table and path retry hold, for a decision that processes the arrival at the row's clock with the
sample `sampOf`. -/
theorem rtt_witness_core
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64} {tv : U32}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (table : RowFlightWf lwE c) (retry : RowPathRetry lwE c inc.agreed (entries inc.log))
    (cyc : seq.CYCLE.val ≤ c.send.iss.val) (issUna : c.send.iss.val ≤ c.send.una.val)
    (unaMax : c.send.una.val ≤ c.send.max.val) (lim : c.send.max.val < seq.LIMIT.val)
    (flight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (decode : SegRel sg arv.segment) (isAck : arv.segment.header.flags.ack = true)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (inRange : c.send.una.val < ack.val → ack.val ≤ c.send.max.val)
    (x : Rx) (same : x.arrival = arv) (taken : x.d.action = .process) (clock : x.t = c.now.val)
    (ticks : x.d.rttSampleTicks = sampOf lwE c sg.stamps ack tv) :
    ∀ r, rttOf lwE c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log) x r := by
  intro r hr
  have hadv : c.send.una.val < ack.val := by
    by_contra h
    simp [rttOf, h] at hr
  have segment : x.seg = arv.segment := congrArg (·.segment) same
  obtain ⟨postUna, acks, -⟩ := advancing_post_una matched four cyc issUna unaMax lim flight
    (by rw [segment]; exact decode.ack) taken (by rw [segment]; exact isAck) lift hadv (inRange hadv)
  rw [rttOf_of_advancing hadv] at hr
  cases own : ownSentAt eR eM c c.incarnation.send.una ack with
  | some sentAt =>
    rw [ackRttSample_of_own eR eM own] at hr
    cases hr
    exact own_rtt_witness matched four table retry issUna lim.le (by omega) hadv (inRange hadv)
      postUna acks clock own
  | none =>
    obtain ⟨sample, hsel, rfl⟩ := Option.map_eq_some_iff.mp hr
    cases hst : c.agreed.stamps with
    | Off => simp [ackRttSample, own, hst] at hsel
    | On =>
      cases hstamps : sg.stamps with
      | none => simp [ackRttSample, own, hst, hstamps] at hsel
      | some pr =>
        have negotiated : tsOkNow inc.agreed inc.proto = true := by
          rw [tsNow]; simp [rxTsOn, hst]
        exact ts_rtt_witness own hst hstamps negotiated acks
          (ticks.trans (sampOf_of_advancing hadv own)) hsel

#print axioms rtt_witness_core

/-- A covered Karn marker,
sent no later than now (the log's entries are, `htime`), is sampled (`arrive.rs`
`sample_from_ack`). -/
theorem karn_sample_of_covered
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (hadv : c.send.una.val < ack.val) (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val) :
    c.agreed.stamps = .Off → c.karn.active = true → c.karn.seq.val ≤ ack.val →
      ∃ r, rttOf lwE c stamps ack tv = some r := by
  intro _ act cov
  obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hm.karn_sync four).1 act
  have time : c.karn.sent_at.val ≤ c.now.val := by
    rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
  exact ⟨_, rttOf_of_karn hadv act cov time⟩

#print axioms karn_sample_of_covered

end Witnesses

section Once

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The once-sent RTT clause (`honce` of `adv_reaction_rest_open`) -/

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
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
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
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r := by
  intro i s n hi hs hck hss hso hy hposs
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
    obtain ⟨act, below⟩ := hrec.karn_unsampled four off i s n hs hck hss hso hlen settled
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
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tol cfg a tr reopened staleOffer handedOff cookie)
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

/-- **`honce` of `adv_reaction_rest_open`**: Timestamps off by `once_rtt_karn`; with
Timestamps on, from `hecho`: an ACK echoing a TSval this end sent less than 2^31 ms before
(`TsEchoRecent`) is sampled by the run. The RTT rules read Timestamps over the log through
the ACK, which leaves them as they were (`tsAfter`: an arrival that is no SYN changes
neither side's handshake SYNs). -/
theorem once_rtt_open
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt : Option Nat} {ack : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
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
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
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
    intro i s n _ _ _ _ _ _ hposs
    have htk1 : proj ((entries inc.log ++ [Entry.received x m]).take
        ((entries inc.log).length + 1)) = inc.proto ++ [Event.received x] := by
      rw [List.take_of_length_le (by simp)]
      exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received (entries inc.log) x m
    exact Or.inr (hecho hts (hposs.2 (by rw [htk1, tsAfter]; exact hts)))

#print axioms once_rtt_open

end Once
end TcpLayerTopDataGeneralGoRttInputs
