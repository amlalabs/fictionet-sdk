import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.General.Go.Host.Rtt.GoSliceAdvancingRttObservation
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Recv
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the bare arrival

RFC 9293 section 3.10.7.3, SYN-SENT: a `<SYN,ACK>` whose ACK is acceptable
(first check), without RST (second check), with SYN (fourth check) and no
URG, text or FIN, on a quiet SYN-SENT row whose SYN was sent, moves the row to
ESTABLISHED with no reply, and the record's log takes the processed arrival
and its reactions, read from then on under the `Agreed` the `<SYN,ACK>`
fixes.

* `synAck_bare_after`: the native run's row, with the facts the field lemmas
  read (`synAck_after_facts`, `synAck_offered_rowFacts`,
  `synAck_offered_facts`).
* The arrival itself (`arrive_synSent_synAck_bare`, its records form and
  its carried form) is in `TcpLayerTopHandshakeSynSentEstArriveRecords`.

Named inputs, each a `Prop` over the step's context:

* `SynSentFactsOk`: the SYN-SENT row facts `TcpTopRel` does not carry
  (`SynSentFacts`: the `SynSentFresh` fields, `RowRecovery`,
  the RTT estimate's containment and the octets sent; `RowSackCong`), from
  the records of the witness; proved by
  `TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records`.
* `SynAckReactOk`: the RTT value of the burst (the native sample against the
  log's segments, RFC 6298 section 3, RFC 7323 section 4) and the burst's
  SMSS cap, from the row records (`SynAckBareReact`); proved by
  `TcpLayerTopHandshakeSynSentEstReact.synAckReactOk`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The native row -/

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The row `arrive_syn_sent` leaves for a bare `<SYN,ACK>` with an acceptable
ACK, no RST and a nonzero send MSS: no reply, the row of
`SynAckRowFacts` with its receive side RCV.NXT = IRS + 1 = SEG.SEQ + 1 and
RCV.WND above it, the text queues and the early FIN marker as they were. -/
theorem synAck_bare_after {lwB : PoolProofs.Lawful bR bM} (lwE : PoolProofs.Lawful eR eM)
    {c after : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64} {rep : arrive.Reply}
    (hst : c.state = .SynSent) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hearly0 : c.early.len = 0#usize) (hrfin0 : c.recv.fin = false)
    (far : c.incarnation.recv_cold.early_fin = seq.FAR)
    (hwf : RingWf lwB c.recv_buffer)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent c seg.stamps = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (shiftOk : shift.val ≤ 14)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack seg bytes shift = ok (rep, after))
    (hbare : TcpLayerTopHandshakeSynSentEstText.Textual seg = false) :
    rep = .None ∧
    ∃ (irs nxt edge ours smss : U64) (cgN : congestion.Congestion)
      (rttN : fictionet_core.rtt.Tcp) (kact : Bool),
      SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact after ∧
      after.incarnation.recv = { c.incarnation.recv with
        next := nxt, edge := edge, irs := irs, urgent := nxt } ∧
      after.early = c.early ∧ after.recv_buffer = c.recv_buffer ∧
      irs.val = seq.CYCLE.val + seg.seq.val ∧ nxt.val = irs.val + 1 ∧
      nxt.val ≤ edge.val ∧ edge.val ≤ nxt.val + 65535 * 2 ^ 14 ∧
      keptPeerFin after = none ∧ smss.val ≤ 65535 := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, -, markerKept, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts bR bM eR eM lwB lwE c mss ws sack seg
      bytes shift ack ackSet lifted good echoOk accepts noRst synSet room shiftOk hrfin0 hearly0 far hwf
      hlt hfit hrun
  have hafter : after = offered := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [hbare] at stage
    exact stage
  subst hafter
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts bR bM eR eM c mss ws sack seg
      shift ack hst hmax1 good shiftOk hvalid hbnd lifted hheard hagree hmasked hack1 rfl hacked
      hoffered
      (fun v hv => room v (by rw [TcpEffect.send_mss_for_eq] at hv ⊢; exact hv))
  obtain ⟨-, edge, -, -, o_recv, -, -, -, -, -, -, o_mss, -, -, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts bR bM eR eM c mss ws sack seg shift ack
      shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  have hsmss : smss.val ≤ 65535 := by
    rw [hf.agreed, (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).1] at o_mss
    exact o_mss
  have hedge : after.incarnation.recv.edge = edge := by rw [o_recv]
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [markerKept, far]; rewrite [seq.FAR_eq]; rfl
    have hed : after.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := upper
    have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
    unfold keptPeerFin
    split
    · rename_i hc
      exfalso
      obtain ⟨-, -, h3⟩ := hc
      omega
    · rfl
  refine ⟨rfl, irs, nxt, edge, ours, smss, cgN, rttN, kact, hf, o_recv, o_early, o_rbuf, hirsv,
    hnxtv, ?_, ?_, hkf, hsmss⟩
  · rw [← hedge]; exact lower
  · rw [← hedge]; exact upper

end

#print axioms synAck_bare_after

/-! ## Named inputs -/

/-- The SYN-SENT row facts the `<SYN,ACK>` step reads that `TcpTopRel` does
not carry, for the row `row` against its last log `inc`. -/
structure SynSentFacts {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  ack_far : row.timers.ack = seq.FAR
  unacked_zero : row.recv.unacknowledged = 0#u8
  urgent_clear : row.recv_cold.urgent_signaled = false
  no_owed : owedReplies inc.agreed inc.proto = []
  ts_bytes_zero : row.send_cold.ts_bytes.val = 0
  ts_bytes_at_le : row.send_cold.ts_bytes_at.val ≤ row.now.val
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64
  ece_clear : row.ecn.ece_owed = false
  hold_clear : row.ecn.timer_hold = false
  early_far : row.incarnation.recv_cold.early_fin = seq.FAR
  recovery : TcpLayerTopRowRecovery.RowRecovery row inc
  contains : RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.incarnation.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate
  bytes_zero : ∀ t, bytesSent inc.proto t = 0
  stamps_off : row.agreed.stamps = .Off

/-- Named: `SynSentFacts` and the SACK scoreboard of every quiet SYN-SENT row
whose SYN was sent, against its record's last log, from the records of the
witness. -/
def SynSentFactsOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key cookieKey deviceMtu base l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu base cs l →
    TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws base cs →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    SynSentFacts row inc ∧ TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc

/-- The congestion values the burst records: the new row's. -/
def congOf {Bf Rn : Type} (row : conn.Conn Bf Rn) : CongestionVars :=
  { cwnd := row.congestion.cwnd.val, ssthresh := row.congestion.ssthresh.val,
    smss := row.congestion.mss.val }

/-! ## The native RTT sample of the `<SYN,ACK>` -/

/-- The native RTT sample a bare `<SYN,ACK>` takes on the SYN-SENT row `c`
(`syn_acked`'s `sample_from_ack` after `agree`, RFC 7323 section 4.1): when
the `<SYN,ACK>` agrees Timestamps, the current TSval `tv` less its TSecr, if
that age is below 2^31 (`ackRttSample`'s Timestamps branch); none
otherwise. -/
def synAckSample {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) (tv : U32) :
    Option UInt32 :=
  if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg && !c.incarnation.karn.active then
    match seg.stamps with
    | some (_, echo) =>
      if (core.num.U32.wrapping_sub tv echo).val < 2147483648 then
        some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val)
      else none
    | none => none
  else none

/-- The decision `x` with the RTT sample `samp`. -/
def withSample (x : Rx) (samp : Option UInt32) : Rx :=
  { x with d := { x.d with rttSampleTicks := samp } }

/-- Timestamps are in force after the `<SYN,ACK>` exactly when it agrees them:
our SYNs carry TSopt as the row offers it, and the `<SYN,ACK>` is the peer's
SYN (RFC 7323 section 3.2). -/
theorem synAck_tsOkNow {B E : Type} {c : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {shift : U8} {seg : arrive.Seg} {p : List Event} {x : Rx}
    (hnp : NoProc p) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hne : ourSyns p ≠ [])
    (hours : ∀ o ∈ ourSyns p, (!o.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer c)
    (hstamps : seg.stamps.isSome = !x.seg.tsValues.isEmpty) :
    tsOkNow (synAckSpecAgreed c mss ws shift seg) (p ++ [.received x]) =
      TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg := by
  have hpeer : (peerSyn (p ++ [.received x])).isSome = true := by
    rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyn_snoc_syn hnp hact hsyn]
    rfl
  have hours' : ourSyns (p ++ [.received x]) = ourSyns p :=
    TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx p x
  have hpeers := TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn
  have hany : (ourSyns p).any (fun o => !o.tsValues.isEmpty) =
      TcpLayerUser.connSynTimestampOffer c := by
    cases hc : TcpLayerUser.connSynTimestampOffer c
    · rw [List.any_eq_false]
      intro o ho hfo
      rw [hours o ho, hc] at hfo
      cases hfo
    · obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hne
      exact List.any_eq_true.mpr ⟨o, ho, (hours o ho).trans hc⟩
  have hne' : (ourSyns p).isEmpty = false := by
    cases h : ourSyns p with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  unfold tsOkNow handshakeSeen
  rw [hpeer, hours', hpeers, hany, hne']
  simp only [synAckSpecAgreed, TcpLayerTopHandshakeSynSentEstFacts.stampedBy, List.any_cons,
    List.any_nil, Bool.or_false, ← hstamps]
  cases TcpLayerUser.connSynTimestampOffer c <;> cases seg.stamps.isSome <;> rfl

/-- The native sample meets the RTTM rule (RFC 7323 section 4.1): it is the
timestamp clock the configuration gives the connection less the TSecr of the
`<SYN,ACK>`'s first TSopt, the one whose TSval the decision uses, on an ACK
that advances SND.UNA with Timestamps in force. -/
theorem synAck_rttmOk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {x : Rx} {seg : arrive.Seg} {tv : U32}
    (hsamp : x.d.rttSampleTicks = synAckSample c seg tv)
    (htv : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (offset : TcpLayerUser.connSynTimestampOffer c = true → c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296)
    (htime : x.t = c.now.val) (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true) (hrst : x.seg.header.flags.rst = false)
    (hts : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg = true →
      tsOkNow a (p ++ [.received x]) = true)
    (hadv : lt32 (sndState a p).una (sndState a (p ++ [.received x])).una = true)
    (htsHead : x.seg.tsValues.head? =
      seg.stamps.map (fun q => (UInt32.ofNat q.1.val, UInt32.ofNat q.2.val)))
    (htsv : x.d.tsVal = seg.stamps.map (fun q => UInt32.ofNat q.1.val)) :
    RttmOk net (tcpLocalConfigOf rb deviceMtu key) a p x := by
  unfold RttmOk
  rw [hsamp]
  unfold synAckSample
  cases hk : c.incarnation.karn.active
  · cases hon : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg
    · simp only [hk, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [hk, Bool.not_false, Bool.and_true, hon, ↓reduceIte]
      cases hst : seg.stamps with
      | none => exact True.intro
      | some q =>
        obtain ⟨v, echo⟩ := q
        dsimp only
        by_cases hlt : (core.num.U32.wrapping_sub tv echo).val < 2147483648
        · simp only [hlt, ↓reduceIte]
          have head : x.seg.tsValues.head? = some (UInt32.ofNat v.val, UInt32.ofNat echo.val) := by
            rw [htsHead, hst]
            rfl
          have clock := TcpLayerTopDataGeneralGoHost.tx_tsval_config_clock (deviceMtu := deviceMtu) rb key net
            x.seg.header.dstPort x.seg.header.srcPort (offset (by
              simp only [TcpLayerTopHandshakeSynSentEstFacts.stampedBy, Bool.and_eq_true] at hon
              exact hon.1)) htv
          have measured : UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val =
              UInt32.ofNat tv.val - UInt32.ofNat echo.val := by
            apply UInt32.toNat_inj.mp
            have period : UScalar.size UScalarTy.U32 = 4294967296 := by
              rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
              rfl
            have tvBound : tv.val < 4294967296 := tv.hBounds
            have echoBound : echo.val < 4294967296 := echo.hBounds
            have ticksBound : (core.num.U32.wrapping_sub tv echo).val < 4294967296 :=
              (core.num.U32.wrapping_sub tv echo).hBounds
            rw [UInt32.toNat_ofNat_of_lt' ticksBound, UInt32.toNat_sub,
              UInt32.toNat_ofNat_of_lt' tvBound, UInt32.toNat_ofNat_of_lt' echoBound,
              core.num.U32.wrapping_sub_val_eq, period]
            omega
          refine ⟨hact, hack, hrst, hts hon, hadv, _, List.mem_of_head? head, ?_, ?_⟩
          · rw [htsv, hst]
            rfl
          · rw [measured, clock, htime]
        · simp only [hlt, ↓reduceIte]
  · simp only [hk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `TcpLayerTopHandshakeSynSentEstRecv.recvOk_synAck` with the RTTM rule for
the decision's sample in place of no sample. -/
theorem recvOk_synAck_rttm (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hnp : NoProc p) (hph : phase a p = .synSent)
    (hiss : (sndState a p).iss = some (sndState a p).una)
    (hnxt : (sndState a p).nxt = (sndState a p).una + 1)
    (hak : x.seg.header.ack = (sndState a p).una + 1)
    (hact : x.d.action = .process) (hver : x.d.verdict = .accept)
    (hinv : x.d.invalidate = false) (hq : x.d.queued = [])
    (hrttm : RttmOk net cfg a p x) (hre : x.d.rstEcho = none)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = true)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hack : x.seg.header.flags.ack = true)
    (hrec : Received net x.bytes (.accept x.seg))
    (hadmit : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hts : OptionChoice (x.seg.tsValues.map Prod.fst) x.d.tsVal)
    (hnoUnsent : cfg.checkSynSentTsEcho = true → synSentUnsentEcho cfg p x = false) :
    RecvOk net cfg a p x := by
  have hps := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp
  have hsy := TcpLayerTopHandshakeSynSentRecv.synced_false_of_peerSyn_none (a := a) hps
  have hpb : (x.d.action == .process) = true := by rw [hact]; rfl
  have hhs : isHandshakeSyn p x = true := by
    unfold isHandshakeSyn
    rw [hpb, TcpLayerTopHandshakeSynSentEstRecv.peerSyns_nil_of_noProc hnp]
    simp [hrst, Segment.isInitialSyn, Segment.isSynAck, hsyn, hack]
  have hgood : ¬ (x.seg.header.flags.ack = true ∧
      (le32 x.seg.header.ack ((sndState a p).iss.getD 0) = true ∨
        lt32 (sndState a p).nxt x.seg.header.ack = true)) := by
    rw [hak, hiss, hnxt]
    simp [TcpLayerTopHandshakeSynSentEstRecv.le32_succ_self_false,
      TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  unfold RecvOk
  dsimp only
  refine ⟨hrec, by simp [hrst, hre], by simp [hhs, hts], Or.inl ?_, ?_, ?_, hrttm,
    ?_, (fun h => by rw [hce] at h; cases h), (fun _ => by simp [hiw, Segment.isSyn, hsyn]),
    (fun h => by rw [hsy] at h; cases h)⟩
  · unfold rxEffect
    simp [hps, Segment.isSyn, hsyn, hpb, hver]
  · unfold InvalidateOk
    rw [TcpLayerTopHandshakeSynSentDropRow.tsState_none_of_peerSyn_none a p hps]
    exact hinv
  · unfold ReceiveQueueOk
    split <;> simp [hq]
  · rw [hadmit]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ActionOk
    rw [hph]
    dsimp only
    have hnotUnsent : ¬ (cfg.checkSynSentTsEcho = true ∧ x.seg.header.flags.ack = true ∧
        synSentUnsentEcho cfg p x = true) :=
      synSentUnsentEcho_guard_false hnoUnsent
    rw [ite_eq_right (by simp [hrst]), ite_eq_right hgood, ite_eq_right hnotUnsent,
      ite_eq_right (by simp [hrst]), ite_eq_left hsyn]
    exact Or.inl hact

variable {M Bf Rn Rw Ow : Type}

/-- The facts of the SYN-SENT row the arrival reads, against its record's last
log, at every witness with its records: `SynSentFacts`, the SACK scoreboard
and the further row facts `R`. -/
def SynSentFactsAt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (R : conn.Conn Bf Rn → Inc Msg → Prop) : Prop :=
  ∀ {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key cookieKey deviceMtu base l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu base cs l →
    TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws base cs →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    SynSentFacts row inc ∧ TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc ∧ R row inc

/-- The reactions of a `<SYN,ACK>` on the SYN-SENT row `c` (the slot's row at
the call's clock) whose native run leaves `after` (or, with text, `after`
before the text is taken): an RTT value `rtt` for the burst, the native
estimator after the ACK's sample against it (RFC 6298 section 2, with
`begin_data`'s estimator when there is no sample), the endpoint rules' RTT
inputs (`endpointTraceUntimed_and_noPending_est_rx`: the sample is the time
since a segment sent once that the ACK covers, or a Timestamps echo; with no
sample no such segment unless Karn's algorithm or a stale echo rules a sample
out, `RttSamplingPossible`), and the SMSS cap of the burst's congestion
values. Timestamps are read over the log through the `<SYN,ACK>`, which
agrees them (RFC 7323 section 3.2). Given the row facts `R`, the native row
`after` (`SynAckRowFacts`), the RTT estimator's validity, the row's packet table,
the clock below the last instant, the decision carrying
the native RTT sample (`synAckSample`, RFC 7323 section 4.1), the row's
timestamp offset the configuration gives the connection (`RowsInv`'s
`ts_offset_sync`), and the log's ports through the arrival. -/
def SynAckBareReact (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (_cookieKey : Option TcpCookieKey)
    (R : conn.Conn Bf Rn → Inc Msg → Prop) : Prop :=
  ∀ {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64}
    {cgN : congestion.Congestion} {rttN dataRtt : fictionet_core.rtt.Tcp} {kact : Bool}
    {tv : U32} {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool},
    R c inc →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc → c.state = .SynSent →
    c.send.iss.val < c.send.max.val → c.send.max.val ≤ c.send.iss.val + 1 →
    c.send.una = c.send.iss → SynSentFacts c inc → NoProc inc.proto →
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened staleOffer handedOff cookie →
    network inc.pair = some net →
    returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none →
    ((seg.flags &&& arrive.ACK) != 0#u8) = true →
    seq.lift_seq c.send.una seg.ack = ok ack →
    ((ack <= c.send.iss) || (ack > c.send.max)) = false →
    SynAckRowFacts mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c mss ws sack seg shift ack irs nxt ours smss cgN
      rttN kact after →
    (RttProofs.config c.incarnation.rtt_config).Valid →
    (RttProofs.tcp c.incarnation.rtt).Bounded →
    RowFlightWf (runsLaw laws) c → c.send.max.val ≤ seq.LIMIT.val → c.now.val < seq.FAR.val →
    fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt →
    a' = synAckSpecAgreed c mss ws shift seg →
    x.d.action = .process → x.seg.header.flags.ack = true → x.seg.isSyn = true →
    x.arrival.returnRoute = none →
    x.seg.header.ack = UInt32.ofNat ack.val → x.t = c.now.val →
    x.seg.tsValues.head? = seg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    x.d.rttSampleTicks = synAckSample c seg tv →
    tsOkNow a' (inc.proto ++ [.received x]) = TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg →
    (∀ e ∈ entries inc.log, e.time ≤ x.t) →
    (TcpLayerUser.connSynTimestampOffer c = true → c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296) →
    ConnectionPortsOk (inc.proto ++ [.received x]) →
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) ∧
      (rtt = none → TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg = false →
        c.incarnation.karn.active = false) ∧
      after.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net a'
        ((entries inc.log ++ [.received x m]) ++
          (match rtt with | none => [] | some r => [.rtt x.t r]))

/-- Named: `SynAckBareReact` from the row records (`RowRecords`), for every
memory. Proved by `TcpLayerTopHandshakeSynSentEstReact.synAckReactOk`. -/
def SynAckReactOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize},
    SynAckBareReact deviceMtu mem laws config key cookieKey
      (fun r inc => TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) r inc)

/-! ## The arrival -/

/-- The native bare `<SYN,ACK>` branch of `arrive.Conn.arrive_syn_sent`: ACK
set and acceptable (`SND.UNA < SEG.ACK =< SND.NXT`), no RST, a SYN, a
nonzero effective send MSS, and no URG, text or FIN (RFC 9293 section
3.10.7.3). -/
def SynSentSynAckBareGuard (mem : memory.Memory M Bf Rn Rw Ow) (time : Nat)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8) :
    Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time
        (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) = false) ∧
  (∃ v : U64, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok v ∧ v ≠ 0#u64) ∧
  (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
    TcpLayerTopHandshakeSynSentEstText.Textual sg = false)


end TcpLayerTopHandshakeSynSentEstArrive
