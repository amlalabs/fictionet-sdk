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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.SynRecv.Close.ArrivePassiveResetReportRel
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextCases

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopHandshakeSynRecvEndNextListenSlot TcpLayerTopHandshakeSynRecvEndNextRel
open TcpLayerTopHandshakeSynRecvEndNextArrive TcpLayerTopHandshakeSynRecvToListen TcpLayerTopDataRelOnTime

variable {M Bf Rn Rw Ow : Type}

/-- A passive SYN-RECEIVED row's `toListen` arrival returns it to LISTEN with the
cold mask `listen_again` leaves. -/
theorem arrive_toListen_listen_step_rel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some (listenRow { row with now := n' } rs)))
    (hrs : rs.from_tw = false)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key cookieKey s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey s cs s' (l ++ [ev]) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (arrive_toListen_listen_step_rel_cm (hs'_ck := hs'_ck) rs hrel hR hRows hNB hDue hslot hst hop hcs_nm hm hact hxt hb
    hfits hretRoute hdispatch hchallenge hrecv hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother
    n' hn hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (listenRow_deferred _ rs)
    (listenRow_cold { row with now := n' } rs hrs (hRows.cold_mask_sound at_ row hslot)) hat hrs)

#print axioms arrive_toListen_listen_step_rel

end TcpLayerTopHandshakeSynRecvEndNextCases
