import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingProbeAt
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Accept.CrossingSynSentExtraOfFresh
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopFrame
open TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingCompose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # SYN-SENT crossing `<SYN>`: the row clauses of the SYN-RECEIVED row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without RST and
without ACK, on a SYN-SENT connection whose SYN was sent, sets RCV.NXT =
SEG.SEQ + 1 and IRS = SEG.SEQ and enters SYN-RECEIVED (simultaneous open,
section 3.5 figure 7).

`crossingRowOk_of`: `CrossingRowOk` (`TcpLayerTopHandshakeSynSentCrossingArrive`)
from two named inputs:

* `SynSentFactsOk` (`TcpLayerTopHandshakeSynSentEstArrive`): what OPEN zeroes
  and SYN-SENT never sets, on the SYN-SENT row;
* `CrossingSynSentExtra`: four more such facts, Timestamps and ECN not agreed,
  no zero-window probe running, and the open active.

The match of the new row is `crossing_rowMatchesInc` with the native frame
(`crossing_hrow`), the kept log reads (`crossing_fieldKept`) and the fields
the case proves (`crossing_hrest`, its five sync fields from
`TcpLayerTopHandshakeSynSentCrossingSync`); the other clauses of `ProcRowOk`
are `TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_procRowOk` on that
match.

* `crossing_more_native`: the agreement facts of the native row the fields
  read (our MSS, scaling, the effective send MSS, Timestamps, ECN), and the
  receive parts `heard` and `agree` keep.
* `rcvUpOffset_crossing`: no receive urgent pointer before establishment.
-/

/-! ## The native row -/

/-- `RowReads.iss_guard` across the crossing SYN (SYN-SENT -> SYN-RECEIVED, `agree`). The hold
and the marker are kept (`ecnState`), as are SND.UNA, the ISS and the data end; the SYN-SENT row
holds no hold (`SynSentFresh.hold_clear`). `win`: a crossing window of at most one SMSS comes
from a SYN-SENT window of at most one SMSS (`agree` opens at `initialWindow v`, above one SMSS
for `v ≠ 0`, unless the SYN was resent, and then the SYN-SENT row was at one SMSS by
`RowReads.syn_sent_timeout`), whose guard gives the marker. -/
theorem issGuard_of_crossing {B E : Type} {row after : conn.Conn B E}
    (old : TcpLayerTopRowReads.IssGuard row) (clear : row.ecn.timer_hold = false)
    (hold : after.ecn.timer_hold = row.ecn.timer_hold)
    (red : after.ecn.reduced_until = row.ecn.reduced_until)
    (st : row.state = .SynSent)
    (una : after.send.una = row.send.una) (iss : after.send.iss = row.send.iss)
    (dataEnd : TcpLayerTier1.eceDataEnd after.send = TcpLayerTier1.eceDataEnd row.send)
    (win : row.send.una = row.send.iss → after.congestion.cwnd.val ≤ after.congestion.mss.val →
      row.congestion.cwnd.val ≤ row.congestion.mss.val)
    (max : after.send.max = row.send.max) :
    TcpLayerTopRowReads.IssGuard after := by
  intro _ hu
  rw [una, iss] at hu
  obtain ⟨_, h2, h3⟩ := old (Or.inl st) hu
  refine ⟨by rw [hold]; exact clear, fun hc => ?_, fun hm hc => ?_⟩
  · rw [dataEnd, red]
    exact h2 (win hu hc)
  · rw [red, iss]
    exact h3 (by rw [← max, ← iss]; exact hm) (win hu hc)

/-- The crossing window: at most one SMSS only after a SYN RTO, from a SYN-SENT window of
at most one SMSS (`RowReads.syn_sent_timeout`); otherwise `initialWindow v` with `v ≠ 0`,
above one SMSS. -/
theorem crossing_win {B E : Type} {row after : conn.Conn B E}
    (old : TcpLayerTopRowReads.SynSentTimeoutCwnd row) (st : row.state = .SynSent)
    (hu : row.send.una = row.send.iss)
    (mssPos : 0 < after.congestion.mss.val)
    (iw : row.congestion.recovery ≠ .Timeout →
      after.congestion.cwnd.val = initialWindow after.congestion.mss.val) :
    after.congestion.cwnd.val ≤ after.congestion.mss.val →
      row.congestion.cwnd.val ≤ row.congestion.mss.val := by
  intro hc
  by_cases hto : row.congestion.recovery = .Timeout
  · exact old st hto hu
  · rw [iw hto] at hc
    have := TcpLayerTopRowReads.lt_initialWindow mssPos
    omega

/-- **SACK agreed on the crossing row means repair by the scoreboard.** `agree` takes both
from the peer's SACK-permitted option (`agree_sack_repair_sync`); the crossing's ECN setup
changes only the ECN agreement. -/
theorem crossing_sack_repair {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.agreed.sack = .On → after.congestion.repair = .Sack := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      c mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift run)
  obtain ⟨_, _, _, harr⟩ := harr
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at harr
  rw [run] at harr
  obtain rfl := (Prod.mk.inj (ok_inj harr)).2
  have repair := TcpLayerTopHandshakeConnOps.agree_sack_repair_sync bR bM eR eM hshift hagree
  show (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
      ({ c2.agreed with ecn := .On } : conn.Agreed) else c2.agreed).sack = .On →
    c2.congestion.repair = .Sack
  split <;> exact repair

#print axioms crossing_sack_repair

/-- **The crossing row's send shift**: scaling is on only with the crossing `<SYN>`'s Window
Scale option, and the send shift is that option clamped to 14 (`agree`, RFC 7323
sections 2.2, 2.3). -/
theorem crossing_shift_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    after.incarnation.agreed.scaling = .On →
      ∃ sh : U8, ws = some sh ∧ after.incarnation.agreed.send_shift.val = min sh.val 14 := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift harr)
  obtain ⟨_, _, _, harr'⟩ := harr'
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at harr'
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  obtain ⟨c1', hh, h1st, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hh
  obtain rfl := ok_inj hh
  obtain ⟨ours, smss, cg, mask', -, -, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _ mss ws seg.stamps sack_perm
      shift _ _ (by show c1.incarnation.state = _; rw [h1st]; exact hst) rfl hagree
  have hagr : ∀ (p : Prop) [Decidable p] (a : conn.Agreed),
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).scaling = a.scaling ∧
      (if p then ({ a with ecn := .On } : conn.Agreed) else a).send_shift = a.send_shift := by
    intro p _ a
    by_cases hp : p <;> simp [hp]
  obtain ⟨asc, ass⟩ := hagr
    (TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true) c2.incarnation.agreed
  intro hon
  change (if _ then _ else _ : conn.Agreed).scaling = _ at hon
  rw [asc, hc2] at hon
  show ∃ sh : U8, ws = some sh ∧
    (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 seg.flags = true then
      ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).send_shift.val =
      min sh.val 14
  rw [ass, hc2]
  cases hw : ws with
  | none => simp [hw, TcpLayerTopHandshakeSynSentEstFacts.agreeWs] at hon
  | some sh =>
    refine ⟨sh, rfl, ?_⟩
    show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs (some sh) shift).1.val = _
    unfold TcpLayerTopHandshakeSynSentEstFacts.agreeWs
    dsimp only
    split
    · rename_i hgt
      have : (14 : Nat) < sh.val := hgt
      have h14 : (14#u8 : U8).val = 14 := rfl
      rw [h14]; omega
    · rename_i hle
      have : ¬ (14 : Nat) < sh.val := hle
      omega

/-! ## The log -/

/-- No receive urgent pointer is taken before establishment (RFC 9293 section
3.10.7.4, sixth check: URG is read in ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2). -/
theorem rcvUpOffset_crossing {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hest : established a' (p ++ [.received x]) = false) (hfin : ourFinSeq p = none) :
    rcvUpOffset a' (p ++ [.received x]) = none := by
  have hph : phase a' (p ++ [.received x]) ≠ .synchronized :=
    phase_ne_synchronized_of_no_fin hest (by simpa [ourFinSeq, txs, List.filterMap_append,
      Event.tx?] using hfin)
  unfold rcvUpOffset
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc] at hpe
  rcases List.mem_append.mp hpe with hpe | hpe
  · obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hb : (r.d.action == .process) = false :=
        beq_false_of_ne (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      simp [hb]
    | _ => rfl
  · simp only [List.mem_singleton] at hpe
    subst hpe
    simp [hph]

#print axioms rcvUpOffset_crossing

theorem wire_bit (f b : U8) (k : Nat) (hb : b.val = 2 ^ k) :
    f.val.testBit k = ((f &&& b) != 0#u8) :=
  ok_inj ((TcpLayerHas.has_bit f b k hb).symm.trans
    (TcpLayerHas.has_eq f b))

theorem peerSendMss_default {n : fictionet_proto_tcp.segment.Network}
    {r : fictionet_proto_tcp.segment.Network} (h : NetMatches n r) :
    TcpLayerTier1.peerSendMss r none =
      defaultSendMss (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf n)).version := by
  cases n <;> cases r <;> unfold NetMatches at h <;>
    first
      | exact False.elim h
      | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]; rfl)

/-! ## Named inputs -/

/-- Named: four more facts of a SYN-SENT row whose SYN was sent (what OPEN
zeroes and SYN-SENT never sets, `crates/layers/tcp/src/user.rs` `start_sending`):
Timestamps and ECN not agreed, no zero-window probe running (a SYN is never
a probe), and the row opened actively (only `open_active` enters SYN-SENT). -/
def CrossingSynSentExtra (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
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
    row.agreed.stamps = .Off ∧ row.agreed.ecn = .Off ∧ row.retrans.probe_since = seq.FAR ∧
      row.opened = .Active

theorem crossing_syn_timestamp_offer {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    TcpLayerUser.connSynTimestampOffer after = TcpLayerUser.connSynTimestampOffer row := by
  obtain ⟨heard, agreed, _, _, _, _, _, -, -, -, -, heardOk, agreeOk, -, out⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst synSet room positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift run)
  obtain ⟨_, _, _, out⟩ := out
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at out
  rw [run] at out
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj out)
  obtain ⟨settings, cold, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRowOk.agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ agreeOk
  have agreedOffer : TcpLayerUser.connSynTimestampOffer agreed =
      TcpLayerUser.connSynTimestampOffer heard := by
    unfold TcpLayerUser.connSynTimestampOffer
    simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps]
    rw [cold, settings]
  have heardOffer : TcpLayerUser.connSynTimestampOffer heard =
      TcpLayerUser.connSynTimestampOffer row := by
    obtain ⟨heard', heardOk', off, on⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { row with now := clock, owes := true } clock
    rw [heardOk] at heardOk'
    obtain rfl := TcpLayerArrive.ok_inj heardOk'
    cases idle : row.incarnation.idle with
    | Off => rw [off idle]; rfl
    | On =>
      obtain ⟨_, eq, -⟩ := on idle
      rw [eq]; rfl
  exact agreedOffer.trans heardOffer

#print axioms crossing_syn_timestamp_offer

theorem crossing_awaited_fresh_receipt {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore} {nativeStamps : Option (U32 × U32)}
    (matched : RowMatchesInc deviceMtu lwB lwE log nm row inc) (state : row.state = .SynSent)
    (noProc : NoProc inc.proto) (nonempty : ourSyns inc.proto ≠ [])
    (processed : x.d.action = .process) (syn : x.seg.isSyn = true)
    (offset : after.last_ack_sent = after.recv.next)
    (next : after.recv.next.val = after.recv.irs.val + 1)
    (empty : ∀ t, bytesSent inc.proto t = 0)
    (small : after.send_cold.ts_bytes.val = 0)
    (clock : after.send_cold.ts_bytes_at.val ≤ after.now.val)
    (offer : TcpLayerUser.connSynTimestampOffer after = TcpLayerUser.connSynTimestampOffer row)
    (stamps : after.agreed.stamps =
      if TcpLayerUser.connSynTimestampOffer row && nativeStamps.isSome then .On else .Off)
    (stamp : x.d.tsVal = nativeStamps.map (fun ts => UInt32.ofNat ts.1.val))
    (off : after.agreed.stamps = .Off) (offerOn : TcpLayerUser.connSynTimestampOffer after = true) :
    after.last_ack_sent = after.recv.next ∧ after.recv.next.val = after.recv.irs.val + 1 ∧
    (∀ t, bytesSent (crossingInc inc a x more).proto t = 0) ∧
    after.send_cold.ts_bytes.val = 0 ∧ after.send_cold.ts_bytes_at.val ≤ after.now.val ∧
    tsState (crossingInc inc a x more).agreed (crossingInc inc a x more).proto = none ∧
    (ourSyns (crossingInc inc a x more).proto).any (fun s => !s.tsValues.isEmpty) = true := by
  have enabled : TcpLayerUser.connSynTimestampOffer row = true := offer.symm.trans offerOn
  have missing : nativeStamps = none := by
    rw [stamps, enabled] at off
    cases nativeStamps with
    | none => rfl
    | some ts => simp at off
  refine ⟨offset, next, ?_, small, clock, ?_, ?_⟩
  · intro t
    rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]
    exact empty t
  · rw [crossingInc_proto, TcpLayerTopHandshakeSynSentEstFields.tsState_synAck noProc processed syn]
    simp [tsInitFrom, stamp, missing]
  · rw [crossingInc_proto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.any_eq_true.mpr ⟨s, hs, (matched.syn_sent_syns state s hs).2.1.trans enabled⟩

#print axioms crossing_awaited_fresh_receipt

theorem effProbeAny_crossing (a : Agreed) {p : List Event} {x : Rx}
    (hnp : NoProc p) :
    TcpLayerTopRowReads.effProbeAny a p = false ∧
      TcpLayerTopRowReads.effProbeAny a (p ++ [.received x]) = false := by
  have before : ∀ pe ∈ withPrefix p, (match pe.2 with
      | .sent t => isEffProbe a pe.1 t.seg
      | _ => false) = false := by
    rintro ⟨q, e⟩ mem
    have hnq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_fst_of_mem_withPrefix hnp mem
    cases e <;> simp [isEffProbe, adoptedZero, effectiveWindow,
      (TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc a q hnq).1]
  have h : TcpLayerTopRowReads.effProbeAny a p = false := by
    unfold TcpLayerTopRowReads.effProbeAny
    exact List.any_eq_false.mpr (fun pe hm hit => Bool.noConfusion ((before pe hm).symm.trans hit))
  refine ⟨h, ?_⟩
  unfold TcpLayerTopRowReads.effProbeAny at h ⊢
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append, h]
  rfl

/-- With no segment processed, the timer-resent observer reads nothing the
agreed options set. -/
theorem timerResentPosition_noProc (a a' : Agreed) (tr : List (Entry Msg))
    (h : NoProc (proj tr)) (y : UInt32) :
    timerResentPosition a tr y = timerResentPosition a' tr y := by
  unfold timerResentPosition
  apply List.foldl_rel (r := Eq) rfl
  intro pe hpe c c' hc
  subst hc
  obtain ⟨pre, e⟩ := pe
  have hnp : NoProc (proj pre) := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes h hpe
  cases e <;> first
    | rfl
    | simp only [zeroWindowRegime,
        TcpLayerTopHandshakeSynSentAgreedRttFns.earliestOutstanding_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.adoptedZero_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a a' _ hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.retransmits_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.acksNew_noProc a a' hnp,
        TcpLayerTopHandshakeSynSentAgreedRttFns.sndState_snoc_noProc a a' hnp]

/-- **The timer-resent record across a crossing `<SYN>`.** The log has processed
no segment, so the new agreed options change no reading of it; the SYN carries
no ACK, so it moves no outstanding position and keeps the timeout bit; the row
keeps its send variables and frontier, and a timeout recovery of our SYN stays
in force (`arrive_syn_sent`). -/
theorem resentSync_crossing {B E : Type} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    (h : TcpLayerTopRowRecovery.ResentSync row inc) (four : HasFourTuple row.state)
    (noProc : NoProc inc.proto)
    (iss : after.send.iss = row.send.iss) (una : after.send.una = row.send.una)
    (smax : after.send.max = row.send.max)
    (resentEnd : after.send_cold.timer_resent = row.send_cold.timer_resent)
    (recovery : after.congestion.recovery = .Timeout ↔ row.congestion.recovery = .Timeout)
    (hout : ∀ y, outstanding (sndState a (inc.proto ++ [.received x])) y =
      outstanding (sndState inc.agreed inc.proto) y)
    (noAck : acksNew a inc.proto x = false) :
    TcpLayerTopRowRecovery.ResentSync after (crossingInc inc a x more) := by
  let prior : Inc Msg := { inc with agreed := a }
  have priorLog : entries prior.log = entries inc.log := rfl
  have priorAgreed : prior.agreed = a := rfl
  have sendState : sndState a inc.proto = sndState inc.agreed inc.proto :=
    TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a inc.agreed inc.proto noProc
  have sameOutstanding (y : UInt32) :
      outstanding (sndState a inc.proto) y = outstanding (sndState inc.agreed inc.proto) y :=
    congrArg (fun state => outstanding state y) sendState
  have nextOutstanding (y : UInt32) :
      outstanding (sndState a (inc.proto ++ [.received x])) y =
        outstanding (sndState a inc.proto) y :=
    (hout y).trans (sameOutstanding y).symm
  have hprior : TcpLayerTopRowRecovery.ResentSync row prior :=
    h.of_same id rfl rfl rfl rfl rfl
      (fun y => timerResentPosition_noProc a inc.agreed (entries inc.log) noProc y)
      sameOutstanding
  refine hprior.received_same (inc' := crossingInc inc a x more) (x := x) (m := more)
    (es := []) (fun _ => four) iss una smax resentEnd recovery rfl ?_ ?_ ?_ ?_ ?_
  · rw [crossingInc_entries, List.append_nil, priorLog]
  · intro y
    rw [List.append_nil]
  · rw [List.append_nil]
  · intro y
    rw [priorAgreed, priorLog]
    exact nextOutstanding y
  · rw [priorAgreed, priorLog]
    exact noAck

/-- The crossing SYN acknowledges nothing and retains the flight and its timer history,
including any origin set before the first physical handoff. -/
theorem crossing_retry_log {B E : Type} {row : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    (send : TcpLayerTopHandshakeSynSentEstFields.SynSentSnd row inc)
    (noProc : NoProc inc.proto)
    (action : x.d.action = .process) (noAck : x.seg.header.flags.ack = false)
    (initial : x.seg.isInitialSyn = true) :
    let y := UInt32.ofNat row.send.iss.val
    let after := crossingInc inc a x more
    earliestRtoPosition after.agreed (entries after.log) = some y ∧
    ordinaryRtoStallSince after.agreed (entries after.log) y =
      ordinaryRtoStallSince inc.agreed (entries inc.log) y ∧
    retransmissionTimeouts after.agreed (entries after.log) y =
      retransmissionTimeouts inc.agreed (entries inc.log) y ∧
    rtoRecoveryPoint after.agreed (entries after.log) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
  let tr := entries inc.log
  let y := UInt32.ofNat row.send.iss.val
  change NoProc (proj tr) at noProc
  have prior := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ noProc
  change sndState inc.agreed inc.proto = sndState a inc.proto at prior
  have subsequent := TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc
    (a' := a) send noProc action noAck initial
  have apart : UInt32.ofNat row.send.iss.val ≠ UInt32.ofNat row.send.iss.val + 1 := by
    intro eq
    have values := congrArg UInt32.toNat eq
    simp only [UInt32.toNat_add, UInt32.toNat_one, Nat.reducePow] at values
    have small := (UInt32.toNat_lt (UInt32.ofNat row.send.iss.val))
    omega
  have protoAfter : proj (tr ++ [.received x more]) = inc.proto ++ [.received x] := by
    rw [TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
    rfl
  have earliestBefore : earliestOutstanding a (proj tr) = some y := by
    change earliestOutstanding a inc.proto = some y
    simp [earliestOutstanding, ← prior, send.iss, send.una, send.nxt, apart, y]
  have earliestAfter : earliestOutstanding a (proj (tr ++ [.received x more])) = some y := by
    rw [protoAfter]
    simp [earliestOutstanding, subsequent, send.iss, send.una, send.nxt, apart, y]
  have deferred : deferredRtoOrigin a (tr ++ [.received x more]) = deferredRtoOrigin a tr := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [earliestBefore, earliestAfter, noAck]
  have position : earliestRtoPosition a (tr ++ [.received x more]) = some y := by
    simp [earliestRtoPosition, earliestAfter]
  have una : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una := by
    change (sndState a (inc.proto ++ [.received x])).una = (sndState a inc.proto).una
    rw [subsequent, ← prior]
  have outstandingAfter : outstanding (sndState a (proj tr ++ [.received x])) y = true :=
    TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding (protoAfter ▸ earliestAfter)
  have noNew := TcpLayerTopHandshakeSynSentCrossingStep.acksNew_of_no_ack a (proj tr) noAck
  simp only [crossingInc_entries, TcpLayerTopHandshakeSynSentCrossingFields.crossingInc_agreed]
  refine ⟨position, ?_, ?_, ?_⟩
  · unfold ordinaryRtoStallSince
    rw [deferred, TcpLayerTopHandshakeSynSentCrossingSync.stalledSince_snoc_crossing
      a tr x more y noAck una outstandingAfter,
      ← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a noProc,
      ← TcpLayerTopHandshakeSynSentAgreedUserTimers.stalledSince_noProc inc.agreed a noProc]
  · change retransmissionTimeouts a (tr ++ [.received x more]) y =
      retransmissionTimeouts inc.agreed tr y
    simpa [retransmissionTimeouts_snoc_received, position, noAck] using
      (TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc
        inc.agreed a noProc y).symm
  · rw [TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, noNew,
      TcpLayerTopHandshakeSynSentAgreedCongFns.rtoRecoveryPoint_eqA a inc.agreed noProc]
    cases rtoRecoveryPoint inc.agreed tr <;> rfl

#print axioms crossing_retry_log

/-- The crossing SYN keeps the last native text-send clock. -/
theorem crossing_last_send_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (bytes : Slice U8)
    (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (state : row.state = .SynSent) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    after.incarnation.last_send = row.incarnation.last_send := by
  obtain ⟨heard, agreed, _, _, _, _, _, _, _, _, _, heardRun, agreeRun, _, result⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst syn room positive shiftBound run)
  obtain ⟨_, _, _, result⟩ := result
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at result
  rw [run] at result
  have afterShape := (Prod.mk.inj (ok_inj result)).2
  have heardState := (TcpLayerArrive.heard_frame bR bM eR eM _ _ _ heardRun).2.1.trans state
  obtain ⟨_, _, _, _, _, _, _, agreeShape, _⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM
      _ mss ws seg.stamps sack shift agreed _ (by exact heardState) rfl agreeRun
  obtain ⟨c, heardResult, idleOff, idleOn⟩ :=
    TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
      { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [heardRun] at heardResult
  obtain rfl := ok_inj heardResult
  calc
    after.incarnation.last_send = heard.incarnation.last_send := by rw [afterShape, agreeShape]
    _ = row.incarnation.last_send := by
      cases idle : row.incarnation.idle with
      | Off => rw [idleOff idle]
      | On => obtain ⟨_, shape, _⟩ := idleOn idle; rw [shape]

#print axioms crossing_last_send_native

/-- Reinterpreting a pre-handshake history under the negotiated agreement and
appending its crossing SYN leaves the NewReno recovery end in the log. -/
theorem crossing_newreno_log {inc : Inc Msg} {a : Agreed} {x : Rx} {more : RecvMore}
    (noProc : NoProc inc.proto) (noAck : x.seg.header.flags.ack = false) :
    newRenoRecoveryEnd a (entries (crossingInc inc a x more).log) =
      newRenoRecoveryEnd inc.agreed (entries inc.log) := by
  let tr := entries inc.log
  change NoProc (proj tr) at noProc
  have deferred : ∀ q : List (Entry Msg), NoProc (proj q) →
      deferredRtoOrigin a q = deferredRtoOrigin inc.agreed q := by
    intro q hq
    unfold deferredRtoOrigin
    apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
    intro previous pe' hm
    obtain ⟨q', e⟩ := pe'
    obtain ⟨b, c⟩ := TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_mem_prefixes hq hm
    cases e <;> simp only [TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA a inc.agreed b,
      TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA a inc.agreed c,
      TcpLayerTopHandshakeSynSentAgreedBase.zeroWindowRegime_agreed_noProc a inc.agreed b,
      TcpLayerTopHandshakeSynSentAgreedBase.zeroWindowRegime_agreed_noProc a inc.agreed c]
  have agreed : newRenoRecoveryEnd a tr = newRenoRecoveryEnd inc.agreed tr := by
    unfold newRenoRecoveryEnd
    apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
    intro acc pe member
    have before := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes noProc member
    simp only [deferred pe.1 before,
      TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a inc.agreed _ before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.acksNew_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.isDuplicateAck_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.dupAcks_eqA a inc.agreed before,
      TcpLayerTopHandshakeSynSentAgreedCongFns.sndState_snoc_eqA a inc.agreed before]
  have noNew := TcpLayerTopHandshakeSynSentCrossingStep.acksNew_of_no_ack a (proj tr) noAck
  have noDup : isDuplicateAck a (proj tr) x = false := by simp [isDuplicateAck, noAck]
  rw [crossingInc_entries]
  change newRenoRecoveryEnd a (tr ++ [.received x more]) = _
  rw [TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, noNew, noDup]
  simpa using agreed

#print axioms crossing_newreno_log

/-- Karn's clause survives the crossing SYN. If Timestamps
remain off, the active marker and its native flight are kept. -/
theorem crossing_karn_unsampled {B E : Type} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    (old : TcpLayerTopRowRecovery.KarnUnsampled row inc)
    (state : row.state = .SynSent) (noProc : NoProc inc.proto)
    (oldOff : row.agreed.stamps = .Off)
    (mark : after.agreed.stamps = .Off → after.karn = row.karn)
    (una : after.send.una = row.send.una) (maximum : after.send.max = row.send.max) :
    TcpLayerTopRowRecovery.KarnUnsampled after (crossingInc inc a x more) := by
  let prior : Inc Msg := { inc with agreed := a }
  have sameAgreed : TcpLayerTopRowRecovery.KarnUnsampled row prior := by
    intro four off i s n hi hck stream onceI len unsettled
    change sentOnce a (entries inc.log) i s at onceI
    change streamSend a (proj ((entries inc.log).take i)) s.seg = true at stream
    change ¬ TcpLayerTopRowRecovery.KarnEv a (entries inc.log) i at unsettled
    rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.sentOnce_noProc inc.agreed a noProc] at onceI
    rw [← TcpLayerTopHandshakeSynSentAgreedUserCommon.streamSend_noProc inc.agreed a
      (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take noProc i)] at stream
    refine old four off i s n hi hck stream onceI len fun settled => unsettled ?_
    rcases settled with sampled | ⟨k, e, later, length, entry, reason⟩
    · exact Or.inl sampled
    · refine Or.inr ⟨k, e, later, length, entry, ?_⟩
      cases e with
      | sent z more' =>
        obtain ⟨y', retransmitsAt⟩ := reason
        refine ⟨y', ?_⟩
        rw [TcpLayerTopHandshakeSynSentAgreedUserCommon.retransmits_noProc inc.agreed a
          (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take noProc k)] at retransmitsAt
        exact retransmitsAt
      | _ => exact reason
  by_cases off : after.agreed.stamps = .Off
  · exact TcpLayerTopRowRecovery.karnUnsampled_snoc (row' := after)
      (inc' := crossingInc inc a x more) (e := .received x more) sameAgreed
      (fun _ => by rw [state]; trivial) (off.trans oldOff.symm) (mark off) una maximum rfl
      (crossingInc_entries inc a x more) (fun _ _ impossible => by cases impossible)
  · exact TcpLayerTopRowRecovery.karnUnsampled_of_stamps off

#print axioms crossing_karn_unsampled

/-- Before any processed segment the agreed options do not change which positions the loss
episode resent. -/
theorem episodeRetransmitted_noProc (a a' : Agreed) {tr : List (Entry Msg)}
    (h : NoProc (proj tr)) (y : UInt32) :
    episodeRetransmitted a tr y = episodeRetransmitted a' tr y := by
  unfold episodeRetransmitted
  apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
  intro acc pe hpe
  have hq := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes h hpe
  rw [TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a a' hq]
  cases pe.2 <;> simp only [retransmits,
    TcpLayerTopHandshakeSynSentAgreedCongFns.streamSend_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a a' _ hq]

/-- `CrossingSynSentExtra` holds: the four facts are the `SynSentFresh` clause of the
row's records against its record's last log (`crossingSynSentExtra_of_fresh`). -/
theorem crossingSynSentExtra_of_records : (CrossingSynSentExtra cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key base l h cs at_ row init inc _ _ _ records slot state
    _ list _
  exact TcpLayerTopRowsInvPlusAccept.crossingSynSentExtra_of_fresh
    (((records.records at_ row slot).last inc (by rw [list]; simp)).2.1.syn_sent state)

#print axioms crossingSynSentExtra_of_records

end TcpLayerTopHandshakeSynSentCrossingCompose
