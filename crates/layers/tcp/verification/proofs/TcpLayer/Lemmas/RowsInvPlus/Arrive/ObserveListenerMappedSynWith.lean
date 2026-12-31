import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerMappedSyn
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A listener's drop of a mapped peer's SYN keeps the listener records

`observe_listener_mapped_syn` with the witness the step keeps: the host event
`.dropped t a .mappedSyn`, the listener's clock, and `RecordsStep`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `observe_listener_mapped_syn` with the records step. -/
theorem observe_listener_mapped_syn_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn} {finalRows : Rw}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {arr : HostForm.Arriving}
    (related : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count finalRows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (rowsRead : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row finalRows j =
      if j = index then ok (some { row with now := eff })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (networkEq : network_of src dst = ok (some net))
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net decoded.fields.source_port
      decoded.fields.destination_port)
    (pair : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (source : arr.source = tcpToAddr src)
    (localAddress : arr.s.ip.localAddress = arr.destination)
    (accepted : arr.Accepted)
    (eligible : (discardsBroadcast arr.arrival || discardsSyn arr.arrival) = false)
    (lone : arr.seg.header.flags.syn = true ∧ arr.seg.header.flags.ack = false ∧
      arr.seg.header.flags.rst = false ∧ arr.seg.header.flags.fin = false)
    (mapped : TcpEffect.mappedOf net = true)
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment arr.source arr.destination arr.s))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let final := { s with
      clock := eff
      rows := finalRows
      reports_owed := row.reports.pending || s.reports_owed }
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At eff.val es ∧ OnTime form l es eff.val eff.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu s cs final (l ++ es) := by
  obtain ⟨es, rel', atTime, onTime, events, mid, evOk⟩ :=
    observe_listener_mapped_syn now eff proto dg related heff selected listens sameCount rowsRead
      networkEq takes pair source localAddress accepted eligible lone mapped below
  let he : HostEv Msg := .dropped ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    arr .mappedSyn
  obtain ⟨reads1, rows1, nb1, due1⟩ := witness_of_non_conn_ev now eff (.host he) he related
    heff rfl (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    (fun _ _ _ bad => by unfold he at bad; cases bad) hreads hrows hnb hdue (evOk cs hreads hrows)
  subst events
  have reports : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hostReports : s.reports_owed
    · rw [related.host_queue.reports_owed_sound hostReports index row selected]
      rfl
    · exact Bool.or_true _
  have other : ∀ j, j ≠ index → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      finalRows j = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
    fun j ne => by rw [rowsRead j, ite_eq_right ne]
  have atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row finalRows index =
      ok (some { row with now := eff }) := by
    rw [rowsRead index, ite_eq_left rfl]
  obtain ⟨-, rows3, nb3, due3⟩ := replace_listen_row_now_with (s := s) (s_b := { s with clock := eff })
    (s_a := { s with
      clock := eff
      rows := finalRows
      reports_owed := row.reports.pending || s.reports_owed })
    index eff row listens rfl rfl rfl rfl rfl reports rfl rfl rfl rfl rfl sameCount rfl
    other atRow selected mid reads1 rows1 nb1 due1
  refine ⟨[.host he], rel', atTime, onTime, cs, reads1, rows3, nb3, due3, fun hold => ?_⟩
  exact recordsInv_gone hold sameCount other selected atRow
    (by change ¬ HasFourTuple row.state; rw [listens]; exact id) (fun _ _ => rfl)
    (fun _ => .of_listen listens)

end TcpLayerTopRowsInvPlusArrive
