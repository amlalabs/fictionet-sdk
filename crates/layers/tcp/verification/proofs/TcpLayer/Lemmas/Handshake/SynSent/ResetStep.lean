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
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: a reset with an acceptable ACK

RFC 9293 section 3.10.7.3, second check: in SYN-SENT, a reset whose ACK is
acceptable closes the connection ("the user should be advised ... enter
CLOSED state, delete TCB"). The Rust runs `arrive.Conn.reset` on the row with
its clock stepped and `owes` set (`arrive_syn_sent_rstAck_spec`).

`synSent_reset_step_rel`: such an arrival logs `.received x m` with action
`.reset` and the `.aborted` report, and `TcpTopRel`, `At` and `OnTime` hold
after it. It is the shared reset step
(`TcpLayerTopDataArriveRst.arrive_reset_step_rel`), with every row fact
discharged from `reset_sync_spec` and the invariant: a live row owes no reset
(`live_no_reset`), so the closed row owes nothing; the advice flag is the
row's; the rings are cleared.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynSentDropRow (peerSyn_none_of_synSent)
open TcpLayerTopHandshakeSynSentDropStep (phase_synSent_of_row)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentResetStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A reset with an acceptable ACK on a SYN-SENT row whose SYN was sent: the
Rust resets the row (clock stepped to `n'`, `owes` set) to `row'`; the log gains
`.received x m` (`x.d.action = .reset`, with the decision fields of a segment
that is not processed before the peer's SYN) and the `.aborted` report. -/
theorem synSent_reset_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {n' : U64}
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
    -- The Rust reset of the row.
    (hreset : arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n', owes := true } = ok row')
    -- The decision `x`: a reset, with the fields of an unprocessed segment before the peer's SYN.
    (hrst : x.d.action = .reset)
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
    (hs'_rep : s'.reports_owed = true)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hnow' : n'.val ≤ s'.clock.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t .aborted
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
    r.At t [ev1, ev2] ∧
    OnTime r l [ev1, ev2] t t := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne : x.d.action ≠ .process := by rw [hrst]; intro h0; cases h0
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hst hmatch0
  have hwf := hRows.slot_wf at_ row hslot
  have hns : ({ row with now := n', owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    show row.state ≠ .SynReceived; rw [hst]; intro h0; cases h0
  have hnr : row.reset = conn.Reset.None :=
    hRows.live_no_reset at_ row hslot (by rw [hst]; intro h0; cases h0)
  obtain ⟨cm, hres, hdef0, hsound⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := n', owes := true } hns (congrArg TcpLayerReset.closeReport hst)
  rw [hreset] at hres
  obtain rfl := Result.ok_injective hres
  refine TcpLayerTopDataArriveRst.arrive_reset_step_rel (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev)
    hrel hR hRows hNB hDue hslot hft (by rw [hst]; intro h0; cases h0)
    (by rw [phase_synSent_of_row hmatch0 hst hsent]; intro h0; cases h0)
    hcs_nm hmatch0 hrst hxt hb hfits hretRoute hdispatch hchallenge
    (fun net hnet => TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np net _ inc.agreed inc.proto x
      hps hne (hrec net hnet) hecho hts hverd hinv hqd hrtt (hactok net hnet) hce hiw)
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt
    hs'_other hs'_at
    rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row.reset = false; rw [hnr]; rfl) rfl
    (fun hadv => hrel.host_queue.advice_owed_sound hadv at_ row hslot)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (Or.inl ⟨rfl, rfl⟩)
    (by rw [phase_synSent_of_row hmatch0 hst hsent]; rfl) rfl rfl rfl
    hwf.recv_ring (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
    rfl rfl rfl rfl rfl rfl hdef0 hsound hnow'

end TcpLayerTopHandshakeSynSentResetStep
