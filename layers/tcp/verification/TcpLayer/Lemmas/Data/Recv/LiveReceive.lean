import TcpLayer.Effect.Conn.MatchesName
import RfcFormTcpReading
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # The live-row facts of `call_receive_records`

At a live row of the named generation that is not `Closed`, `call_receive_records`
has the step relation, the matched last record `last` of the row's name, the
clock and row facts of `Tcp.host_receive`, and the call's result. Its closing
refusal (`receive_closing`) and its `Received` branch (`receive_taken`) both
start from these facts.
-/

variable {M Bf Rn Rw Ow : Type}

/-- The facts `call_receive_records` holds at a live, non-`Closed` row `row` of
the named generation, after `Tcp.host_receive` answered `ans` and the caller read
`out'` in place. -/
structure LiveReceive (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize) (data : Slice U8)
    (cs : Nat → List (Inc Msg)) (now1 : U64) (s2 : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (last : Inc Msg)
    (ans : fictionet_interface_streams.tcp.TcpHostAnswer) (out' : List U8) : Prop where
  hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h
  hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey)
  hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l
  hnb : NotBeforeInv deviceMtu mem laws s cs l
  hdue : DueInv deviceMtu mem laws s cs l
  hnow1_val : now1.val = max (callTime now) s.clock.val
  hslot : SlotSome mem s nm.row row
  owned : TcpEffect.ownsName row nm.generation
  hcl : ¬ row.state = .Closed
  hsplit_c : cs (tcpNameId nm) = init ++ [last]
  hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row last
  hgen_pos : row.generation.val > 0
  hlast_tr : ∀ net, network last.pair = some net →
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      last.agreed (entries (last.carried ++ last.own)) last.start.isReopened
        (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
        (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt)
  hlast_time : ∀ x ∈ entries (last.carried ++ last.own),
    x.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  hnow_mono : row.now.val ≤ (if now1 > row.now then now1 else row.now).val
  h2_clk' : s2.clock = now1
  h2_owed' : s2.owed = s.owed
  h2_start' : s2.owed_start = s.owed_start
  h2_len' : s2.owed_len = s.owed_len
  h2_key' : s2.key = s.key
  h2_turn' : s2.turn = s.turn
  h2_rep' : s2.reports_owed = s.reports_owed
  h2_adv' : s2.advice_owed = s.advice_owed
  h2_dm' : s2.deferred_mask = s.deferred_mask
  h2_da' : s2.deferred_at = s.deferred_at
  h2_cnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  h2_other' : ∀ i, i ≠ nm.row →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i
  hcall_ok : (tcpHostApi mem).call s now ((.ReceiveRead nm count, data) : HostQ) = ok ((ans, out'), s2)
  h2_gen' : s2.generation = s.generation
  h2_ck' : s2.cookies = s.cookies
  h2_am' : s2.cookie_ack_mtu = s.cookie_ack_mtu
  h2_dev' : s2.device_mtu = s.device_mtu

end TcpLayerTopDataRecv
