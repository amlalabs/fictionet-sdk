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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRelOfCursor
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.HeardRecords
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.RowTimersKept
import TcpLayer.Lemmas.Timers.Waited

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj bind_ok_inv)

section HostStepPlusHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Carried non-processing arrival step (`nonProc`) on a `SYN-RECEIVED` row. ECN goes off (`off`)
when the arrival is the opening SYN again without it. -/
theorem synRecv_nonProcess_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (eff : U64) (off ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8) (invAt : U64)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : TcpLayerTopDataArriveRfcCore.IsNonProcessReply x.d.action)
    (ordinary : x.d.action = .replyAck → passiveSynRetry inc.agreed inc.proto x = false)
    (refusal : off = TcpLayerEcnRefused.refusesEcn inc.proto x)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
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
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn) (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed) (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some (TcpEffect.waitedRow (owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt))))
    (hchal_le : ch.count.val ≤ row.settings.challenge_limit.val)
    (hnow' : eff.val = s'.clock.val)
    (hle : row.now.val ≤ eff.val)
    (hdef' : (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound (owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt))
    (howes_mono : row.owes = true → ow = true)
    (hack_mono : row.ack_owed = true → ak = true)
    (flagSource : row.send.max ≠ row.send.iss → x.d.action = .replyAck ∨
      ((x.d.action = .dropSilent ∨ x.d.action = .replyRst) ∧ (ak = true → row.ack_owed = true)))
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred (owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt))
    (hreply_ack : x.d.action = .replyAck → ak = true)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < eff.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (unmarked : x.d.ceHonored = false) (hece : ece = (TcpEffect.ecnOffIf off row).ecn.ece_owed)
    (hextra : NonProcExtra deviceMtu { row with now := eff }
      (owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt) inc.agreed (entries inc.log) x m)
    (hlim' : (cm.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hinv_sync' : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
      | none => invAt = seq.FAR
      | some t => invAt.val = t)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm ev
  let row' := owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hphase : phase inc.agreed inc.proto = .synReceived := by
    rw [hmatch0.phase_eq]; simp [rowPhase, hsr]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hphase]; nofun
  have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hphase
  have hne : x.d.action ≠ .process := TcpLayerTopDataArriveRfcCore.isNonProcessReply_ne_process hact
  have hnoFlag (drop : x.d.action = .dropSilent) (sent : row.send.iss.val < row.send.max.val)
      (flag : ak = true) : row.ack_owed = true :=
    ((flagSource (fun eq => by rw [eq] at sent; exact Nat.lt_irrefl _ sent)).resolve_left
      (by rw [drop]; nofun)).2 flag
  have hpeers := TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess inc.proto x hne hnc
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have quiet := ((hRowsPlus.reads hslot hlast).awaited_quiet hsr).1
  have syn : row.send.una = row.send.iss := (hRows.syn_una_iss_sync at_ row hslot hft).1 (.inr hsr)
  rw [waitedRow_syn (row := row') syn] at hs'_at
  obtain ⟨hRel', hAt, hOT, cs', hcs', hR', hRows', hNB', hDue'⟩ :=
    TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel_of_cursor (nx := row.send.next) (hs'_ck := hs'_ck) (hs'_am := hs'_am)
      (hs'_dev := hs'_dev) (hdrop_ack := fun drop _ sent flag => hnoFlag drop sent flag) (persisted := .of_eq rfl)
      (wakes := (·.of_frame))
      (started := fun _ _ _ _ acked => absurd (congrArg UScalar.val syn).symm acked.ne)
      hrel hR hRows hNB hDue hslot hft (by rw [hsr]; nofun) (.inl hph_ne) hcs_nm hmatch0 hact
      (.inl ⟨rfl, fun answered => ⟨ordinary answered, hreply_ack answered⟩⟩) hnc hq hxt hb hfits
      hretRoute hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn
      hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.of_refusal refusal rfl hsr quiet hpeers)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => .inl rfl)
      ((TcpLayerRowTimers.RowTimers.of_inv hNB hslot).kept rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl hle hdef' howes_mono)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hchal_le hnow' hle hdef' hcold' howes_mono hack_mono hreply_owes hts_sync'
      (by rw [show row'.ecn.ece_owed = _ from hece]
          exact TcpLayerTopDataArriveRfcCore.eceOwed_unprocessed hmatch0 hsr hne unmarked off) hinv_sync'
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  have hent_inc' : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hsnd_eq : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := by
    rw [show inc'.proto = inc.proto ++ [.received x] from
      (congrArg proj hent_inc').trans (TcpLayerTopRowRecovery.proj_snoc_received _ _ _)]
    exact TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ hne
  have hRec' : RecordsInv deviceMtu laws s' cs' :=
    recordsInv_step hRowsPlus.2 hs'_cnt hs'_other (fun n hn0 => (hcs' n).trans (ite_eq_right hn0)) hslot hs'_at
      (fun old => by
        change LastRecords deviceMtu (runsLaw laws) row' (cs' nm)
        rw [show cs' nm = init ++ [inc'] from (hcs' nm).trans (ite_eq_left rfl)]
        rw [hcs_nm] at old
        exact old.of_snoc (row' := row') (inc' := inc') (fun hold =>
          rowRecords_synRecv_nonProc (row := TcpEffect.ecnOffIf off row) (inc' := inc') (x := x) (m := m) eff
            ak ow ch ece cm invAt (rowRecords_heard hold hsr rfl rfl) hsr hle hne
            (hact.elim (fun e => .inr (.inl e)) .inl) hnc (unrefused_of_on refusal)
            rfl hent_inc' hece hpeer ordinary hack_mono flagSource hextra hlim'
            (established_false_of_synReceived inc.agreed inc.proto (by
              rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr])))
          (OrphanDeadlineStep.of_state (by change row.state ≠ .FinWait2; rw [hsr]; exact conn.State.noConfusion))
          (fun r => r.of_received rfl rfl rfl rfl rfl id rfl hent_inc' hsnd_eq)
          (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive hent_inc')))
      (fun _ => .of_four (by change HasFourTuple row.state; rw [hsr]; trivial))
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩, hRel'.only_logged, hRel'.opened⟩, hAt, hOT⟩

end HostStepPlusHelpers

#print axioms synRecv_nonProcess_step_plus
end TcpLayerTopRowsInvPlusArriveSynRecv
