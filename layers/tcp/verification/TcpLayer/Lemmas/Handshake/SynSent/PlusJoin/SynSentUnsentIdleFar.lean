import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey}

/-! ## Section 1: Unsent `SYN-SENT` row & log facts and `controlOnly` bridges -/

theorem send_buf_len_le_u64_sub_limit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM} {row : conn.Conn Bf Rn}
    (hRing : RingWf lwB row.send_buffer) :
    row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val := by
  have hle : row.send_buffer.len.val ≤ Usize.max / 2 := Nat.le_trans hRing.2.1 hRing.1
  have husize : Usize.max ≤ U64.max := by
    rw [Usize.max_def, U64.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, U64.numBits, h]
  have hu64 : U64.max = 2 ^ 64 - 1 := by
    rw [U64.max_def]; simp [U64.numBits, UScalarTy.numBits]
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  omega

variable {M Bf Rn Rw Ow : Type}

theorem unsent_synSent_send_eqs
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key cookieKey s cs l)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent) (unsent : row.send.max.val ≤ row.send.iss.val) :
    row.send.max = row.send.iss ∧ row.send.una = row.send.iss ∧
      row.send.next = row.send.iss ∧ row.send.una = row.send.max := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have issUna := ((rows.slot_wf slot row selected).connected four).iss_le_una
  have unaNext := ((rows.slot_wf slot row selected).connected four).una_le_next
  have nextMax := ((rows.slot_wf slot row selected).connected four).next_le_max
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega),
    UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

theorem unsent_synSent_log_facts {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (state : row.state = .SynSent) (maxIss : row.send.max = row.send.iss) :
    ourSyns inc.proto = [] ∧ peerSyn inc.proto = none ∧
      phase inc.agreed inc.proto = .start ∧ listens inc.log = false ∧
      activeOpen inc.log = true ∧ activeOpening (entries inc.log) = true := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have noSyns : ourSyns inc.proto = [] :=
    (matched.unsent_syn_no_syns four (congrArg UScalar.val maxIss)).1
  have noPeer : peerSyn inc.proto = none :=
    TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have phaseStart : phase inc.agreed inc.proto = .start := by
    have hp := matched.phase_eq
    unfold rowPhase at hp
    rw [state] at hp
    have hnot : ¬ row.send.iss.val < row.send.max.val := by rw [maxIss]; exact Nat.lt_irrefl _
    simpa only [hnot, ↓reduceIte] using hp
  have listensFalse : listens inc.log = false := (matched.live_sync four).2 state
  have openCall : (entries inc.log).any Entry.openCall = true := by
    have hcl := (matched.live_sync four).1
    unfold connectionLive at hcl
    have hpE : phase inc.agreed (proj (entries inc.log)) = .start := phaseStart
    rw [hpE] at hcl
    simp only [bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hcl
    exact hcl.1
  have actOpen : activeOpen inc.log = true :=
    TcpLayerTopHandshakeSynSentFolded.activeOpen_of_openCall_not_listens openCall listensFalse
  have actOpening : activeOpening (entries inc.log) = true := by
    unfold activeOpening
    change activeOpen inc.log && !ended inc.proto &&
      (peerSyn inc.proto).isNone && (ourSyns inc.proto).isEmpty = true
    simp [actOpen, matched.not_ended, noPeer, noSyns]
  exact ⟨noSyns, noPeer, phaseStart, listensFalse, actOpen, actOpening⟩

theorem unsent_ts_offer_eq_setting {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (activeCur : row.send_cold.active_ts_offer = .Current) :
    TcpLayerUser.connSynTimestampOffer row =
      tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    TcpLayerUser.connSynTimestampOffer row =
      timestampOfferNow inc.agreed (entries inc.log) := by
  have heq : TcpLayerUser.connSynTimestampOffer row =
      tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened := by
    unfold TcpLayerUser.connSynTimestampOffer
    have hcur : row.incarnation.send_cold.active_ts_offer = .Current := activeCur
    rw [hcur]
    exact matched.settings_reads.1
  exact ⟨heq, heq⟩

theorem zeroMss_mss_head_and_noSendRoom {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (spec : Segment)
    (hpath : 12 < row.send_cold.path_mss.val)
    (hown : 12 < row.incarnation.agreed.receive_mss.val)
    (optionsRep : TcpSegmentRfc.Rep decoded.options spec.options)
    (zero : arrive.Conn.send_mss_for bR bM eR eM row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64) :
    (∃ m, spec.mssValues.head? = some m ∧
      m + 20 ≤ synHdrSize (tsUsedWith (TcpLayerUser.connSynTimestampOffer row) spec)) ∧
    noSendRoom (tsUsedWith (TcpLayerUser.connSynTimestampOffer row) spec) spec = true := by
  have hval := TcpLayerTier1.send_mss_for_val bR bM eR eM row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) 0#u64 zero
  change (0 : Nat) = _ at hval
  have hpath' : 12 < row.incarnation.send_cold.path_mss.val := hpath
  have hts_eq : core.option.Option.is_some decoded.options.timestamps = !spec.tsValues.isEmpty := by
    have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = spec.tsValues.head? :=
      optionsRep.ts
    cases hd : decoded.options.timestamps <;> cases hv : spec.tsValues
    · rfl
    · rw [hd, hv] at hts; cases hts
    · rw [hd, hv] at hts; cases hts
    · rfl
  cases hmss : decoded.options.mss with
  | none =>
    exfalso
    rw [hmss] at hval
    have hpeer : 12 < TcpLayerTier1.peerSendMss row.incarnation.ends.network none := by
      cases row.incarnation.ends.network <;>
        simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
    have hopts : (if TcpLayerUser.connSynTimestampOffer row &&
        core.option.Option.is_some decoded.options.timestamps then 12 else 0) ≤ 12 := by
      split <;> omega
    omega
  | some m =>
    rw [hmss] at hval
    have hp : TcpLayerTier1.peerSendMss row.incarnation.ends.network (some m) = m.val := rfl
    rw [hp] at hval
    have hopts : (if TcpLayerUser.connSynTimestampOffer row &&
        core.option.Option.is_some decoded.options.timestamps then 12 else 0) ≤ 12 := by
      split <;> omega
    have hm_le : m.val ≤ (if TcpLayerUser.connSynTimestampOffer row &&
        core.option.Option.is_some decoded.options.timestamps then 12 else 0) := by
      omega
    have hhead : spec.mssValues.head? = some m.val := by
      have hm0 := optionsRep.mss
      rw [hmss] at hm0
      exact hm0.symm
    have hhdr : m.val + 20 ≤ synHdrSize (tsUsedWith (TcpLayerUser.connSynTimestampOffer row) spec) := by
      unfold synHdrSize tsUsedWith
      rw [← hts_eq]
      omega
    refine ⟨⟨m.val, hhead, hhdr⟩, ?_⟩
    unfold noSendRoom
    exact List.any_eq_true.mpr ⟨m.val, List.mem_of_mem_head? hhead, decide_eq_true hhdr⟩

private theorem mem_withPrefixAux_split (p q : List Event) (x : Event) :
    ∀ acc, (acc ++ p, x) ∈ withPrefixAux acc (p ++ x :: q) := by
  induction p with
  | nil => intro acc; simp [withPrefixAux]
  | cons a rest ih =>
    intro acc
    simp only [List.cons_append, withPrefixAux]
    exact List.mem_cons_of_mem _ (by simpa [List.append_assoc] using ih (acc ++ [a]))

theorem fin_not_sent_of_unsent_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hState : row.state = .SynSent)
    (hMaxIss : row.send.max = row.send.iss) :
    ∀ at', row.send.fin ≠ conn.Fin.Sent at' := by
  intro at' hfin
  have four : HasFourTuple row.state := by rw [hState]; trivial
  have hof := (hm.fin_sent_iff four).1 at' hfin
  have hph := hm.phase_eq
  simp only [rowPhase, hState, hMaxIss, Nat.lt_irrefl, ↓reduceIte] at hph
  have hpsNone : (peerSyn inc.proto).isSome = false := by
    unfold phase at hph
    cases hps : (peerSyn inc.proto).isSome
    · rfl
    · exfalso
      cases hest : established inc.agreed inc.proto <;> simp [hps, hest, hof] at hph
  have hNoSyns : ourSyns inc.proto = [] :=
    (hm.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss)).1
  unfold ourFinSeq at hof
  obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
  have htxMem : tx ∈ txs inc.proto := List.mem_of_find?_eq_some hfind
  have htxPred := List.find?_some hfind
  have hRstF : tx.seg.header.flags.rst = false := by
    cases hr : tx.seg.header.flags.rst <;> simp_all
  have hSynF : tx.seg.header.flags.syn = false := by
    cases hsy : tx.seg.header.flags.syn with
    | false => rfl
    | true =>
      exfalso
      have hmem : tx.seg ∈ ourSyns inc.proto := by
        unfold ourSyns
        rw [List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨tx, htxMem, rfl⟩, hsy⟩
      rw [hNoSyns] at hmem; cases hmem
  have hEvMem : Event.sent tx ∈ inc.proto := by
    unfold txs at htxMem
    obtain ⟨ev, hev, hEq⟩ := List.mem_filterMap.mp htxMem
    cases ev with
    | sent t => cases hEq; exact hev
    | _ => cases hEq
  obtain ⟨p, q, hSplit⟩ := List.append_of_mem hEvMem
  have hPreMem : (p, Event.sent tx) ∈ withPrefix inc.proto := by
    rw [hSplit]; unfold withPrefix
    simpa using mem_withPrefixAux_split p q (.sent tx) []
  have hSendOk := (hEvOk (p, .sent tx) hPreMem).2.2.2.2.2.2
  have hSynced : synced inc.agreed p = true :=
    (hSendOk.2.1.2.2.2.2.2.2.1 hSynF hRstF).1
  have hpsP : (peerSyn p).isSome = true := by
    unfold synced phase established at hSynced
    cases hp : (peerSyn p).isSome
    · cases he : (ourSyns p).isEmpty <;> simp [hp, he] at hSynced
    · rfl
  obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hpsP
  unfold peerSyn at hrx
  have hrxMem : rx ∈ rxs p := List.mem_of_find?_eq_some hrx
  have hrxPred := List.find?_some hrx
  have hrxMemAll : rx ∈ rxs inc.proto := by
    rw [hSplit]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hrxMem
  have hpsSome : (peerSyn inc.proto).isSome = true := by
    unfold peerSyn; rw [Option.isSome_iff_ne_none]; intro hnone
    exact absurd hrxPred (by simpa using List.find?_eq_none.mp hnone rx hrxMemAll)
  rw [hpsNone] at hpsSome; cases hpsSome

theorem no_reset_of_process
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (i : Usize)
    (row : conn.Conn Bf Rn) (sg : arrive.Seg)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (hst : row.state = .SynSent) (huna : row.send.una.val < 2 ^ 62)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (acceptable : ((sg.flags &&& arrive.ACK) != 0#u8) = true →
      ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
        (((ack <= row.send.iss) || (ack > row.send.max)) ||
          TcpEffect.echoesUnsent row sg.stamps) = false) :
    Tcp.row_would_owe_reset mem s i sg = ok false := by
  obtain ⟨ack, lifted, native⟩ :=
    TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem s i row sg read hst huna
  rw [native]
  by_cases ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte, acceptable ackSet ack lifted]
  · simp only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte]

theorem reached_false {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR)) :
    seq.reached row.timers.wake clock = ok false := by
  rw [TcpLayerTier1.reached_eq_le_lt]
  apply congrArg ok
  apply Bool.eq_false_iff.mpr
  intro due
  exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)

theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (ok_inj readB)

/-- `take_general` on `base` for an unsent `SYN-SENT` bare `<SYN>` leaving effective
send MSS `0` with room in the reset ring, writing `{ rowSeat with now := clock, owes := true }`. -/
theorem take_general_synSent_unsent_zeroMss_bare
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row rowSeat : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hstSeat : rowSeat.state = .SynSent)
    (hhopSeat : rowSeat.hop_limit = row.hop_limit)
    (hrepSeat : rowSeat.reports = row.reports)
    (hretSeat : rowSeat.retrans = row.retrans)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (textBound : sg.text.val < 4294967296)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (harrEq : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) clock =
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift)
    (zeroSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64)
    (capPos : 0 < ((owedLaw laws).view s.owed).length)
    (capBound : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (startBound : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (stampsOffSeat : rowSeat.agreed.stamps = .Off)
    (noKey : s.cookies = none := by cookie_none) :
    ∃ after rowsFinal ends present ecr tos item reply,
      Tcp.take_general mem s net bytes sy ce now = ok (.Row i, after) ∧
      after = { s with
        clock := clock
        rows := rowsFinal
        owed := after.owed
        owed_len := after.owed_len
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed } ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsFinal =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal i =
        ok (some { rowSeat with now := clock, owes := true }) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      TcpLayerTopHandshakeSynSentProcessStep.QueuedReset laws s after item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock, owes := true }
        0#u64 0#u64 arrive.RST = ok tos ∧
      arrive.reset_for sg = ok (.ResetAck reply) ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = rowSeat.hop_limit ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧ item.syn_mss = 0#u16 ∧
      item.seq = 0#u32 ∧ item.ack = reply ∧ item.flags = (arrive.RST ||| arrive.ACK) := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  let replyRow : conn.Conn Bf Rn := { rowSeat with now := clock, owes := true }
  obtain ⟨reply, replyRun⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.reset_for_noAck_exists sg noAck noRst textBound
  have rowWith := harrEq
  rw [TcpLayerTopHandshakeSynSentProcessStep.arrive_syn_sent_zeroMss_bare_spec _ _ _ _
    { rowSeat with now := clock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift noAck noRst synSet
    zeroSeat, replyRun, bind_ok] at rowWith
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_front_of_lookup
      (wouldReset := false) mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
      hnow oldClock hwake htw
      (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read
          hst huna noRst
          (fun ackSet => absurd ackSet (by rw [noAck]; exact Bool.false_ne_true)))
      (fun _ _ full => False.elim
        (Nat.ne_of_lt room (by simpa only [Slice.len_val] using congrArg UScalar.val full)))
  have live : replyRow.state ≠ .Closed ∧ replyRow.state ≠ .Listen := by
    change rowSeat.state ≠ .Closed ∧ rowSeat.state ≠ .Listen
    rw [hstSeat]; simp
  obtain ⟨tos, tosRead⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    replyRow 0#u64 0#u64 arrive.RST
  let s3 : Tcp M Bf Rn Rw Ow := { s with
    clock := clock
    rows := back (some replyRow)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have nonempty : arrive.Reply.ResetAck reply ≠ .None := by intro eq; cases eq
  obtain ⟨after, owe, _, _, _, _, _, _, _, _, _, _, cap, _, added⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws s3 capPos capBound startBound room
      ends (.ResetAck reply) tos rowSeat.hop_limit present 0#u32 ecr
  obtain ⟨len, older, item, itemRead, itemFields⟩ := added nonempty
  obtain ⟨framed, framedOwe, frame, _⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec
    mem laws s3 ends (.ResetAck reply) tos rowSeat.hop_limit present 0#u32 ecr
    capPos capBound (Nat.le_of_lt room) startBound
  have sameHost := TcpLayerArrive.ok_inj (framedOwe.symm.trans owe)
  subst framed
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      replyRow tos rowSeat.hop_limit :=
    ⟨fun inactive => by
      rcases inactive with closed | listen
      · exact False.elim (live.1 closed)
      · exact False.elim (live.2 listen),
      fun _ => ⟨tosRead, rfl⟩⟩
  have notFull : ¬ (s.owed_len = Slice.len ((owedLaw laws).view s.owed) ∧ false = true) := by
    rintro ⟨_, impossible⟩; cases impossible
  have resetZero : TcpLayerTopCloseSpec.resetTimestampValue replyRow = 0#u32 := by
    have stS : replyRow.incarnation.state = .SynSent := hstSeat
    have smS : replyRow.incarnation.agreed.stamps = .Off := stampsOffSeat
    unfold TcpLayerTopCloseSpec.resetTimestampValue TcpLayerTopCloseSpec.negotiatedResetTimestampValue
    rw [stS, smS]
  have repP : replyRow.reports.pending = row.reports.pending := by
    change rowSeat.reports.pending = _; rw [hrepSeat]
  have advP : replyRow.retrans.negative_advice_owed = row.retrans.negative_advice_owed := by
    change rowSeat.retrans.negative_advice_owed = _; rw [hretSeat]
  have took := (take.2 notFull
    (.ResetAck reply) replyRow tos rowSeat.hop_limit rowWith marks).2 after nonempty (by
      rw [resetZero]
      simpa only [s3, repP, advP, ← Bool.or_assoc, Bool.or_self] using owe)
  obtain ⟨finalCount, finalRows⟩ := laws.rows.2.1 rowsTick i stepped back rowMut replyRow
  have _ := hhopSeat
  refine ⟨after, back (some replyRow), ends, present, ecr, tos, item, reply, took, frame,
    finalCount.trans count, by rw [finalRows, ite_eq_left rfl], ?_, ⟨cap, len, older, itemRead⟩,
    endRead, stamp, tosRead, replyRun, itemFields⟩
  intro j ne
  rw [finalRows, ite_eq_right ne]
  exact other j ne

/-! ## Section 4: Unsent positive-MSS bare `<SYN>` (`SYN-SENT → SYN-RECEIVED`) -/

theorem crossing_agreedOk_unsent {B E : Type} {p : List Event} {x : Rx}
    (v : IpVersion) (r : Nat) (after : conn.Conn B E) (mss : Option U16)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc p)
    (hnoSyns : ourSyns p = [])
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hmss : OptionChoice x.seg.mssValues (mss.map (·.val))) :
    AgreedOk v r (p ++ [.received x])
      (TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed mss v after) := by
  refine ⟨?_, ?_⟩
  · intro ps hps
    rw [TcpLayerTopHandshakeSynSentCrossingFields.peerSyn_snoc_crossing hnp hsyn hact] at hps
    obtain rfl := Option.some.inj hps
    have h0 := TcpLayerTopHandshakeListenSynTrace.sendMss_of_decode v x.seg mss hsyn hmss
    unfold TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed
    revert h0 hmss
    cases mss <;> intro _ h0 <;> exact h0
  · intro hhs
    unfold handshakeSeen at hhs
    rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns] at hhs
    simp at hhs

theorem crossingInc_agreed (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).agreed = a' := rfl

theorem crossingInc_start (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).start = inc.start := rfl

theorem receiveState_crossing_unsent (a' : Agreed) {p : List Event} {x : Rx}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc p)
    (hnoSyns : ourSyns p = [])
    (_hfin : ourFinSeq p = none)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hsyn : x.seg.header.flags.syn = true) (hlen : x.seg.data.length < 65536) :
    receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  have h0 : receiveState a' p = none :=
    TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' p hnp
  have hest : established a' (p ++ [.received x]) = false := by
    have hsa := sndState_synAcked_false_of_ourSyns_nil a' (p ++ [.received x])
      (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns])
    simp [established, hsa]
  have hlt_f : ∀ (len : Nat), len < 65536 →
      lt32 (x.seg.header.seq + UInt32.ofNat (len + 1)) (x.seg.header.seq + 1) = false := by
    intro len hlt
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    have hdiff : (x.seg.header.seq + 1) - (x.seg.header.seq + UInt32.ofNat (len + 1)) =
        0 - UInt32.ofNat len := by
      apply UInt32.toNat.inj
      simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat]
      have _ := x.seg.header.seq.toNat_lt
      have _ : UInt32.size = 4294967296 := rfl
      have hl1 : (UInt32.ofNat (len + 1)).toNat = len + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
      have hl0 : (UInt32.ofNat len).toNat = len := UInt32.toNat_ofNat_of_lt' (by omega)
      rw [hl1, hl0]
      omega
    rw [hdiff]
    cases len with
    | zero => decide
    | succ k =>
      have hsub : ((0 : UInt32) - UInt32.ofNat (k + 1)).toNat = 4294967296 - (k + 1) := by
        rw [UInt32.toNat_sub]
        have _ : UInt32.size = 4294967296 := rfl
        have h0u : (0 : UInt32).toNat = 0 := rfl
        have hk : (UInt32.ofNat (k + 1)).toNat = k + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
        rw [h0u, hk]; omega
      rw [hsub]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
  have hps0 := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp
  have hfin_done :
      (if x.seg.header.flags.fin &&
          (receivePositions a' p x).contains (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))
       then some (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))
       else none).any (fun f => lt32 f (x.seg.header.seq + 1)) = false := by
    cases hf : x.seg.header.flags.fin with
    | false => simp
    | true =>
      have hseglen : x.seg.segLen - 1 = x.seg.data.length + 1 := by
        unfold Segment.segLen; simp [hsyn, hf]
      split
      · simp only [Option.any_some, hseglen]
        exact hlt_f x.seg.data.length hlen
      · rfl
  unfold receiveState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change receiveStep a' (receiveState a' p) (p, .received x) = _
  rw [h0]
  simp only [receiveStep, receiveArrival, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, hest, hps0, Option.isSome_none, Bool.false_and, Bool.or_false,
    Option.map_some, hq]
  rw [hfin_done]
  simp

theorem crossing_ecn_sync_unsent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hst : row.state = .SynSent)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hnoSyns : ourSyns inc.proto = [])
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hsyn : x.seg.isSyn = true)
    (hce : x.d.ceHonored = false)
    (hece : row.ecn.ece_owed = false) (_hhold : row.ecn.timer_hold = false)
    (hece' : row'.ecn.ece_owed = row.ecn.ece_owed) (hcwr' : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hru : row'.ecn.reduced_until = row.ecn.reduced_until)
    (_hth : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hecnA : row.agreed.ecn = .On → row'.agreed.ecn = .On)
    (hecnS : row.ecn.enabled = .On → x.seg.isEcnSetupSyn = true → row'.agreed.ecn = .On)
    (huna : row'.send.una = row.send.una) (hmx : row'.send.max = row.send.max)
    (hfin : row'.send.fin = row.send.fin) (hiss : row'.send.iss = row.send.iss) :
    TcpLayerTopFrame.Fld.ecn_sync.holds lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnp' : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj (entries inc.log)) := hnp
  have hp : proj (entries inc.log) = inc.proto := rfl
  have hold := TcpLayerTopFrame.rowMatchesInc_field hm .ecn_sync
  have hsyns := TcpLayerTopFrame.rowMatchesInc_field hm .syn_sent_syns
  simp only [TcpLayerTopFrame.Fld.holds] at hold hsyns
  obtain ⟨o1, -, -, o4, o5, o6, o7, -, o9, o10⟩ := hold hft
  have hoff : ackedStreamOffset a' (inc.proto ++ [.received x]) =
      ackedStreamOffset inc.agreed inc.proto := by
    rw [TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil a' _
        (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns]),
      TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed _ hnoSyns]
  have hon : ∀ t ∈ txs inc.proto, t.seg.isEcnSetup = true → x.seg.isEcnSetup = true →
      row'.agreed.ecn = .On := by
    intro t ht hte hxe
    have hsynT : t.seg.isSyn = true :=
      TcpLayerTopHandshakeSynSentEstFields.isSyn_of_isEcnSetup hte
    have hmemS : t.seg ∈ ourSyns inc.proto := by
      unfold ourSyns
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hsynT⟩
    have hen := (hsyns hst t.seg hmemS).2.2.1
    rw [hte] at hen
    have hen' : row.ecn.enabled = .On := by
      revert hen; cases row.ecn.enabled <;> simp
    refine hecnS hen' ?_
    have hsa : x.seg.isEcnSetupSynAck = false := by
      simp [Segment.isEcnSetupSynAck, Segment.isSynAck, hackf]
    unfold Segment.isEcnSetup at hxe
    rw [hsa, Bool.or_false] at hxe
    exact hxe
  have hect : ectEver (inc.proto ++ [.received x]) = ectEver inc.proto := by
    unfold ectEver; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hcwr : cwrPending a' (inc.proto ++ [.received x]) = cwrPending inc.agreed inc.proto := by
    have h1 : cwrPending a' (inc.proto ++ [.received x]) = cwrPending a' inc.proto := by
      unfold cwrPending
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]; rfl
    rw [h1, TcpLayerTopHandshakeSynSentAgreedEventCommon.cwrPending_agreed inc.agreed a' hnp]
  have he0 : eceOn inc.proto = false := by
    cases hh : eceOn inc.proto
    · rfl
    · have := o4.mp hh; rw [hece] at this; cases this
  have he1 : eceOn (inc.proto ++ [.received x]) = false := by
    unfold eceOn at he0 ⊢
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.foldl_append, he0]
    simp [hce]
  have hred : reducedThisWindow a' (entries inc.log ++ [.received x m]) =
      reducedThisWindow inc.agreed (entries inc.log) := by
    unfold reducedThisWindow
    rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
        (fun _ hh => by cases hh) (fun _ hh => by cases hh) (fun _ _ hh => by cases hh)
        (fun _ _ hh => by cases hh) (fun _ _ hh => by cases hh),
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp',
      TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hp, hoff,
      TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
  simp only [TcpLayerTopFrame.Fld.holds,
    crossingInc_agreed,
    TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
    TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
  intro _
  refine ⟨fun he => ?_, fun he => ?_, fun he _ => ?_, ?_, fun hp' => ?_, fun hco he => ?_,
    fun hr => ?_, fun _ => ?_, ?_⟩
  · rw [hect] at he; exact hecnA (o1 he)
  · simp only [ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1.1.1
    exact hon t ht hte he.1.1.2
  · simp only [ecnRequired, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1
    have hxe : x.seg.isEcnSetup = true := by
      have h2 := he.2
      unfold Segment.isNonEcnSetup at h2
      rw [hsyn] at h2; simpa using h2
    exact hon t ht hte hxe
  · simp only [he1, hece', hece]
  · rw [hcwr] at hp'; rw [hcwr']; exact o5 hp'
  · rw [hect] at he; rw [hcwr]; rw [hcwr'] at hco; exact o6 hco he
  · rw [huna, TcpLayerTier1.eceDataEnd_congr hfin hmx, hru] at hr; rw [hred]; exact o7 hr
  · intro i _ _ hi hp0 _ hmay _ _ _ _ _
    exfalso
    by_cases hlt : i < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hi
      exact TcpLayerTopHandshakeSynSentAgreedCongFns.notProc_of_getElem hnp' hi hp0
    · have hle : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hle] at hi
      have hi0 : i - (entries inc.log).length = 0 := by
        cases hd : i - (entries inc.log).length with
        | zero => rfl
        | succ _ => rw [hd] at hi; simp at hi
      have hieq : i = (entries inc.log).length := by omega
      subst hieq
      rw [List.take_left' rfl,
        TcpLayerTopHandshakeSynSentCrossingSync.ecnMayMark_noProc hnp'] at hmay
      cases hmay
  · refine TcpLayerTopInv.reductionWindow_keep ⟨o9, o10⟩ ?_ ?_ hoff
      (by rw [huna]) (TcpLayerTier1.ecnReductionCeiling_congr hiss hmx) (by rw [hru]) (TcpLayerTier1.eceDataEnd_val_congr hfin hmx)
      (fun _ => Or.inr hst) (by rw [hiss])
    · rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
          (fun _ hh => by cases hh) (fun _ hh => by cases hh) (fun _ _ hh => by cases hh)
          (fun _ _ hh => by cases hh) (fun _ _ hh => by cases hh),
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp']
    · rw [TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']

/-- `heard` keeps the ISS choice: it writes only the keep-alive and idle fields
(`idle_on`, `arm_idle`). -/
theorem heard_isn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard bR bM eR eM c now = ok c') : c'.isn = c.isn := by
  have hex : ∃ d, alive.Conn.heard bR bM eR eM c now = ok d ∧ d.isn = c.isn := by
    cases hidle : c.incarnation.idle with
    | Off =>
      exact ⟨{ c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } },
        TcpLayerHeard.heard_off_eq bR bM eR eM c now hidle, rfl⟩
    | On =>
      rw [TcpLayerHeard.heard_on_eq bR bM eR eM c now hidle]
      obtain ⟨_, _, _, _, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
        { c with
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            incarnation.probes_unanswered := 0#u8,
            incarnation.last_heard := now,
            incarnation.keep_alive_from := now, incarnation.last_keep_alive := seq.FAR }
      exact ⟨_, harm, rfl⟩
  obtain ⟨d, hd, hisn⟩ := hex
  rw [h] at hd
  obtain rfl := ok_inj hd
  exact hisn

/-! ## Section 6: Due-timer unsent `SYN-SENT` and top-level `connected_synSent_plus` -/

theorem synSent_unsent_idle_far
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey s cs l)
    (nb : NotBeforeInv mem laws s cs l)
    (atRow : SlotSome mem s slot row)
    (state : row.state = .SynSent) (empty : row.send.una = row.send.max) :
    row.user_timeout_at = seq.FAR ∧ row.timers.idle = seq.FAR := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows atRow four
  have incMem : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? last
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMem
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have noProc := TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
    trace.events_ok noPeer
  have probes : row.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed (proj (entries inc.log)) :=
    (matched.alive_sync four).1
  rw [TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_noProc_zero inc.agreed noProc] at probes
  have hut : row.user_timeout_at = seq.FAR := by
    by_contra timeout
    rcases (nb.user_timeout_valid slot row atRow timeout).2.2 with sends | unanswered
    · rw [empty] at sends; exact (Nat.lt_irrefl _) sends
    · omega
  obtain ⟨idle, _, off, on, -⟩ := nb.idle_deadlines_exact slot row atRow
  have hka : row.keep_alive_at.val = seq.FAR.val := by
    cases status : row.idle
    · rw [(off status).1]
    · rw [(on status).1]; simp [keepAliveDeadline, state]
  refine ⟨hut, UScalar.eq_of_val_eq ?_⟩
  rw [idle, hka, hut, Nat.min_self]

theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

end TcpLayerTopHandshakeSynSentPlusJoin
