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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRelOfTcb
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentDropStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Actual selected-row close on a RST with an acceptable ACK. The reset
queues an aborted report and leaves the reply queue untouched. -/
theorem take_general_synSent_reset_ack
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (rstSet : ((sg.flags &&& arrive.RST) != 0#u8) = true)
    (acceptable : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsent { row with now := clock } sg.stamps) = false) :
    ∃ after rows_final,
      arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true } = ok after ∧
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := true
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨ack, lifted, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec stepped.send.una sg.ack huna)
  have inRangeBoth := acceptable ack lifted
  have inRange : ((ack <= row.send.iss) || (ack > row.send.max)) = false :=
    (Bool.or_eq_false_iff.mp inRangeBoth).1
  have echoOk : TcpEffect.echoesUnsent stepped sg.stamps = false :=
    (Bool.or_eq_false_iff.mp inRangeBoth).2
  have sent : row.send.iss.val < row.send.max.val := by
    have bounds := inRange
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at bounds
    change (¬ ack.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ack.val at bounds
    omega
  have acceptsReset : ((stepped.send.una < ack) && (ack <= stepped.send.max)) = true := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inRange
    change (¬ ack.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ack.val at inRange
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val
    rw [sameUna]
    omega
  have noPendingReply (ticked : Tcp M Bf Rn Rw Ow)
      (lookup : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i = ok (some stepped)) :
      Tcp.row_would_owe_reset mem ticked i sg = ok false := by
    obtain ⟨_, _, native⟩ := TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
      mem ticked i stepped sg lookup hst huna
    simp only [native, rstSet, ↓reduceIte]
  have reachable : seq.reached stepped.timers.wake clock = ok false := by
    rw [TcpLayerTier1.reached_eq_le_lt]
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro due
    exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)
  have notSynReceived : ({ stepped with owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    change row.state ≠ .SynReceived
    rw [hst]
    intro impossible
    cases impossible
  obtain ⟨after, reset, reports, idle⟩ : ∃ after,
      arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { stepped with owes := true } = ok after ∧
      after.reports.pending = true ∧ TcpEffect.waitedRow after = after := by
    obtain ⟨cold, native, _, _⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { stepped with owes := true } notSynReceived rfl
    exact ⟨_, native, rfl, TcpEffect.waitedRow_idle rfl (TcpEffect.finUnsent_none _ rfl)⟩
  have arrival := TcpLayerTopHandshakeSynSentTake.arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key (micros := s.micros) decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce (TcpEffect.rowSynOffer row sg) clock rfl reachable hst sent
  have native := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_rstAck_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
    stepped.agreed.receive_shift ack ackSet lifted inRange echoOk rstSet acceptsReset reset
  rw [native, TcpEffect.thenWaits_ok, idle] at arrival
  obtain ⟨rows', take, count, get, other⟩ := take_general_synSent_quiet_none
    mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw noPendingReply
    (fun ticked _ _ => no_opening_reset_of_flags mem ticked i sg decoded.options.mss (Or.inr rstSet)) arrival
  exact ⟨after, rows', reset, by simpa only [reports, Bool.true_or] using take, count, get, other⟩

#print axioms take_general_synSent_reset_ack

/-- Append the silent drop to the selected active-open record.
The row keeps its state and send and receive fields, and only its clock and owes flag change. -/
theorem synSent_drop_step_rel_of_tcb
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (openTcb : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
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
      else ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := n', owes := true }))
    (hnow' : n'.val = s'.clock.val)
    (hnow_ge : row.now.val ≤ n'.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne : x.d.action ≠ .process := by rw [hdrop]; decide
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hst hmatch0
  have hwf := hRows.slot_wf at_ row hslot
  rw [← waitedRow_syn (row := { row with now := n', owes := true })
    ((hRows.syn_una_iss_sync at_ row hslot hft).1 (.inl hst))] at hs'_at
  refine TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel_of_tcb (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev)
    (row' := { row with now := n', owes := true }) (hlast_ka := rfl)
    hrel hR hRows hNB hDue hslot hft (by rw [hst]; intro h0; cases h0) openTcb
    hcs_nm hmatch0 (Or.inr hdrop) (fun ack => nomatch hdrop.symm.trans ack) (crossingSynAck_false_of_peerSyn_none hps x)
    (fun rs hrs => by rw [hqd, hrs]; rfl) hxt hb hfits hretRoute hdispatch hchallenge
    (fun net hnet => TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np net _ inc.agreed inc.proto x
      hps hne (hrec net hnet) hecho hts hverd hinv hqd hrtt (hactok net hnet) hce hiw)
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt
    hs'_other hs'_at
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl
    hwf.challenge_le hnow' hnow_ge rfl (hRows.cold_mask_sound at_ row hslot)
    (fun _ => rfl) id (fun h0 => by rw [hdrop] at h0; cases h0)
    (fun h0 => by rw [hdrop] at h0; cases h0) ?_ ?_ ?_
  · intro _ tc htc
    rw [tsState_none_of_peerSyn_none inc.agreed _ (by rw [peerSyn_snoc_np hne]; exact hps)] at htc
    cases htc
  · rw [eceOn_snoc_rx hce hne]
    exact (hmatch0.ecn_sync hft).2.2.2.1
  · intro rb k
    rw [TcpLayerTopInv.invalidAckAt_snoc_agreed_of_peerSyn_none _ inc.agreed _ _ _ hps]
    exact hmatch0.invalid_ack_sync hft rb k

/-- A quiet drop after the local SYN has been sent. -/
theorem synSent_drop_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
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
      else ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := n', owes := true }))
    (hnow' : n'.val = s'.clock.val)
    (hnow_ge : row.now.val ≤ n'.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t :=
  synSent_drop_step_rel_of_tcb (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0
    (Or.inl (by rw [phase_synSent_of_row hmatch0 hst hsent]; intro impossible; cases impossible))
    hdrop hrec hecho hts hverd hinv hqd hrtt hactok hce hiw hxt hb hfits hretRoute hdispatch
    hchallenge hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hnow' hnow_ge

#print axioms synSent_drop_step_rel_of_tcb

end TcpLayerTopHandshakeSynSentDropStep
