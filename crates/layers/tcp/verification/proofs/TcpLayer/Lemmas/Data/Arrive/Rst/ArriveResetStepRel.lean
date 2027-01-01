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
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepWith
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx
open TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataArriveRfcCore

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRst

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj le32_nat lt32_nat ofNat32)

variable {M Bf Rn Rw Ow : Type}

/-- The reset step with the record witness hidden behind `TcpTopRel`. -/
theorem arrive_reset_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rep : Report} {crep : conn.CloseReport}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ .TimeWait)
    (hph_ne : phase inc.agreed inc.proto ≠ .start)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrst : x.d.action = .reset)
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
    -- Row-field postconditions on `row'` from `arrive.Conn.reset`:
    (hstate : row'.state = .Closed)
    (hgen : row'.generation = row.generation)
    (howes : row'.owes = false)
    (hreset : row'.reset = row.reset)
    (hadv_row : s.advice_owed = false → row'.retrans.negative_advice_owed = false)
    (hretrans_lim : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (htimers : row'.timers = conn.Timers.NONE)
    (hut_at : row'.user_timeout_at = seq.FAR)
    (hka_at : row'.keep_alive_at = seq.FAR)
    (hka_owed : row'.keep_alive_owed = conn.KeepAlive.No)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hidle : row'.idle = row.idle)
    (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (hchal : row'.challenge = row.challenge)
    (hreopen_tw : row'.tw_at_far = false)
    (hcrep : (crep = .Aborted ∧ rep = .aborted) ∨ (crep = .Refused ∧ rep = .refused))
    (hrep_ph : rep = if phase inc.agreed inc.proto = .synReceived then .refused else .aborted)
    (hreports : row'.reports = { row.reports with close := crep, pending := true })
    (hrx_edge : row'.recv.edge = row.recv.edge)
    (hrx_next : row'.recv.next = row.recv.next)
    (hrx_wf : RingSized row'.recv_buffer)
    (htx_wf : RingSized row'.send_buffer)
    (hrx_st : row'.recv_buffer.storage = row.recv_buffer.storage)
    (htx_st : row'.send_buffer.storage = row.send_buffer.storage)
    (hearly_rows : row'.early.rows = row.early.rows)
    (hsacked_rows : row'.sacked.rows = row.sacked.rows)
    (hearly_len : row'.early.len = 0#usize)
    (hsacked_len : row'.sacked.len = 0#usize)
    (hdef0 : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold' : ColdMaskSound row')
    (hnow' : row'.now.val ≤ s'.clock.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hnext_rtt : row'.next_rtt_config = row.next_rtt_config := by first | rfl | assumption)
    (hsettings : row'.settings = row.settings := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption)
    (htx_empty : row'.send_buffer.len = 0#usize := by first | rfl | assumption)
    (hflight : row'.flight = TcpEffect.flightCleared row.flight := by first | rfl | assumption)
    (hfin_none : row'.send.fin = conn.Fin.None := by first | rfl | assumption)
    (hiss_kept : row'.send.iss = row.send.iss := by first | rfl | assumption)
    (hmax_kept : row'.send.max = row.send.max := by first | rfl | assumption)
    (hinitial_kept : row'.send_cold.iw_sent = row.send_cold.iw_sent := by first | rfl | assumption)
    (hfirst : row'.retrans.first_handoff = .None := by first | rfl | assumption)
    (horphaned : row'.orphaned = row.orphaned := by first | rfl | assumption)
    (hrx_size : row'.recv_buffer.size = row.recv_buffer.size := by first | rfl | assumption)
    (htx_size : row'.send_buffer.size = row.send_buffer.size := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t rep
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
    r.At t [ev1, ev2] ∧
    OnTime r l [ev1, ev2] t t :=
  (arrive_reset_step_with (hs'_ck := hs'_ck) (hs'_dev := hs'_dev) hrel hR hRows hNB hDue hslot hft hnot_tw hph_ne hcs_nm hmatch0
    hrst hxt hb hfits hretRoute hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len
    hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hstate hgen howes
    hreset hadv_row hretrans_lim htimers hut_at hka_at hka_owed hrtt_cfg hut_ms hka_ms hidle
    hack_delay hchal hreopen_tw hcrep hrep_ph hreports hrx_edge hrx_next hrx_wf htx_wf hrx_st
    htx_st hearly_rows hsacked_rows hearly_len hsacked_len hdef0 hcold' hnow' hs'_gen hnext_rtt hsettings (hflight := hflight)).1

#print axioms arrive_reset_step_rel

end TcpLayerTopDataArriveRst
