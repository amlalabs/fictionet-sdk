import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.SynSentDropStepRel
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSynSentDropRow (tsState_none_of_peerSyn_none peerSyn_none_of_synSent)
open TcpLayerTopHandshakeSynSentDropSpec (crossingSynAck_false_of_peerSyn_none peerSyn_snoc_np
  eceOn_snoc_rx)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentDropStep

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- The actual selected SYN-SENT writer drops a segment with none of SYN,
RST or ACK set. The row clock is already the effective host clock and no
row timer runs before this arrival. -/
theorem take_general_synSent_no_controls
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : row.now.val = max (callTime now) s.clock.val)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (hnrst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((sg.flags &&& arrive.SYN) != 0#u8) = false)
    (hnack : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noKey : s.cookies = none := by cookie_none) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := row.now
          rows := rows_final
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i =
        ok (some { row with owes := true }) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨eff, hclock, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have he : eff = row.now := UScalar.eq_of_val_eq (by rw [heff, hnow]; omega)
  subst eff
  obtain ⟨n, hcount, hi, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut row
  let s2 : Tcp M Bf Rn Rw Ow := { s with
    clock := row.now
    rows := back (some row)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := row.now } i row.now =
      ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := row.now } i row.now row back emut hwake htw
      (by rw [show row.incarnation.state = .SynSent from hst]; exact conn.State.noConfusion)
    simpa only [TcpLayerTopHandshakeSynRecvTake.now_step_idem row row.now (le_refl _)] using e
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row back2 emut2 { row with owes := true }
  obtain ⟨ack, hlift, hreset⟩ := TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
    mem s2 i row sg hrow2 hst huna
  have hrw : Tcp.row_would_owe_reset mem s2 i sg = ok false := by
    simpa only [hnrst, hnack, Bool.false_eq_true, ↓reduceIte] using hreset
  have hreach : seq.reached row.timers.wake row.now = ok false := by
    rw [TcpLayerTier1.reached_eq_le_lt]
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro h
    apply hwake
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have harr := TcpLayerTopHandshakeSynSentTake.arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce (TcpEffect.rowSynOffer row sg) row.now rfl hreach hst sent
  have hleaf := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_noSyn_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift ack hlift hnrst hnsyn
    (by intro ht; rw [hnack] at ht; cases ht)
    (by intro ht; rw [hnack] at ht; cases ht)
  rw [hleaf] at harr
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout := TcpLayerTopHandshakeTakeRow.take_general_synSent_spec mem laws s net bytes sy ce
    now row.now decoded sg i s2 row back2 ends false present ecr hclock hdec hseg hign hmarks hfind
    htick emut2 (by change row.state ≠ .TimeWait; rw [hst]; exact conn.State.noConfusion) hends (fun _ => hrw)
    (fun _ => no_opening_reset_of_flags mem s2 i sg decoded.options.mss (Or.inl hnsyn))
  obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with owes := true } 0#u64 0#u64 arrive.RST
  have hm : TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with owes := true } tos row.hop_limit := by
    constructor
    · intro hc
      rcases hc with hc | hc
      · change row.state = .Closed at hc
        rw [hst] at hc
        cases hc
      · change row.state = .Listen at hc
        rw [hst] at hc
        cases hc
    · intro _
      exact ⟨htos, rfl⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None { row with owes := true }
    tos row.hop_limit harr hm).1 rfl
  refine ⟨back2 (some { row with owes := true }), ?_, ecount2.trans ecount,
    by rw [eread2]; simp, fun j hj => by
      rw [eread2]; simp only [hj, ↓reduceIte]
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
      rw [eread]; simp only [hj, ↓reduceIte]⟩
  simpa only [s2, ← Bool.or_assoc, Bool.or_self] using htake

#print axioms take_general_synSent_no_controls

/-- Actual selected-row effects feed the existing SYN-SENT drop history. -/
theorem take_general_synSent_drop_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The decision `x`: dropped, with the fields of an unprocessed segment before the peer's SYN.
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hnow : row.now.val = max (callTime now) s.clock.val)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (hnrst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((sg.flags &&& arrive.SYN) != 0#u8) = false)
    (hnack : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    ∃ s', Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s') ∧
    TcpTopRel mem laws config key cookieKey s'  (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro r t nm ev
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hbounds := (hRows.slot_wf at_ row hslot).connected hft
  have hissa := hbounds.iss_le_una
  have hun := hbounds.una_le_next
  have hnm := hbounds.next_le_max
  have hmax := hbounds.max_lt_limit
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have huna : row.send.una.val < 2 ^ 62 := by rw [hlim] at hmax; omega
  obtain ⟨rows_final, htake, hcount, hrow, hother⟩ :=
    take_general_synSent_no_controls mem laws s net bytes sy ce now hdec hseg hign hfind hslot
      hst hsent hnow hwake htw huna hnrst hnsyn hnack
  have hrep : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hr : s.reports_owed with
    | false => rw [hrel.host_queue.reports_owed_sound hr at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have hadv : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases ha : s.advice_owed with
    | false => rw [hrel.host_queue.advice_owed_sound ha at_ row hslot]; rfl
    | true => exact Bool.or_true _
  rw [hrep, hadv] at htake
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := row.now, rows := rows_final }
  refine ⟨s', htake, ?_⟩
  exact synSent_drop_step_rel (n' := row.now)
    hrel hR hRows hNB hDue hslot hst hsent hcs_nm hmatch0
    hdrop hrec hecho hts hverd hinv hqd hrtt hactok hce hiw
    hxt hb hfits hretRoute hdispatch hchallenge hnow
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hother hrow (le_refl _) (le_refl _)

#print axioms take_general_synSent_drop_step_rel

/-- A CE-marked transport arrival uses the actual general selected-row path. -/
theorem arrive_transport_synSent_no_controls_ce
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The decision `x`: dropped, with the fields of an unprocessed segment before the peer's SYN.
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hnow : row.now.val = max (callTime now) s.clock.val)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (hnrst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((sg.flags &&& arrive.SYN) != 0#u8) = false)
    (hnack : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (hb_transport : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce_wire : ce_of net dg = ok true)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨s', htake, hrel', hat, htime⟩ := take_general_synSent_drop_step_rel
    hrel hR hRows hNB hDue hslot hst hsent hcs_nm hmatch0
    hdrop hrec hecho hts hverd hinv hqd hrtt hactok hce hiw
    hxt hb hfits hretRoute hdispatch hchallenge net bytes sy true hdec hseg hign hfind
    hnow hwake htw hnrst hnsyn hnack
  obtain ⟨src0, dst0, net0, bytes0, sy0, ce0, segIn,
    haddr0, hnet0, hbytes0, hsy0, hce0, -, -, -, -, -, below, _, htake_arr⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hnet0)
  rw [hbytes] at hbytes0
  obtain rfl := TcpLayerArrive.ok_inj hbytes0
  rw [hsy] at hsy0
  obtain rfl := TcpLayerArrive.ok_inj hsy0
  rw [hce_wire] at hce0
  obtain rfl := TcpLayerArrive.ok_inj hce0
  have ht : (if true then Tcp.take_with_ce mem s net bytes sy true now
      else Tcp.take mem s net bytes sy now) = ok (.Row at_, s') := by
    simpa only [TcpLayerTakeWithCe.take_with_ce_eq, ↓reduceIte] using htake
  have belowRx := below.symm.trans (by simpa only [hb_transport] using hb)
  have input := congrArg (fun event : CallsBelow Msg => match event with
    | .host (.segment _ _ item) => some item
    | _ => none) belowRx
  have unicast : segIn.facts.broadcastDestination = false := by
    rw [Option.some.inj input]
    exact (Bool.or_eq_false_iff.mp (show Lookup.discardsIngress x.arrival = false from hdispatch.1)).1
  have harr := htake_arr s s' now (.Row at_) unicast ht
  rw [← hb_transport] at harr
  let ev : CallsEv Msg := .host (.conn (slotRecordId at_ row)
    ⟨some inc.pair, none, .entry (.received x m)⟩)
  refine ⟨.Done, s', harr, trivial, Or.inl ⟨[ev], ?_, hat, htime, ?_, ?_⟩⟩
  · simpa only [answer, List.append_nil] using hrel'
  · intro he
    cases he
  · intro value he
    cases he

#print axioms arrive_transport_synSent_no_controls_ce

end TcpLayerTopHandshakeSynSentDropStep
