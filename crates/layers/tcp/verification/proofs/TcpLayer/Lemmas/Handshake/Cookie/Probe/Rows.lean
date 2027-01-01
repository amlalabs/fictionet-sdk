import TcpLayer.Lemmas.Handshake.Cookie.Probe.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Rows.Seat

/-!
# `RowsInv` after a seated window probe

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: after the take that seats a window
probe's connection and leaves the seated row SYN-RECEIVED owing the <ACK>,
`RowsInv` holds of the host the take leaves (`probe_rowsInv`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopHandshakeListenSynTrace (ListenClean)
open TcpLayerTopDataGeneralProcRow (ProcRowOk)
open TcpLayerCookieShape

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **`RowsInv` after a seated window probe.** -/
theorem probe_rowsInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {init : List (Inc Msg)} {inc : Inc Msg} {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address} {tag : Cookie.Tag} {net : Network} {a : Agreed}
    {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hclean : ListenClean l (slotRecordId at_ row) row.bound inc)
    (htakes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net0 sp dp)
    (hnet_of : network_of srcA dstA = ok (some net0))
    (hp : p = ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩)
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (synTaken : r.d.action = .process) (values : FirstOf a r.seg) (_answered : y.d.action = .replyAck)
    (hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym)))
      (TcpLayerCookieHost2.seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [TcpLayerCookieProbe.probeOf inc p a r rm sx sm y ym]))
      (tcpCookieTags cookieKey))
    (hclk' : ClockInv mem laws config key cookieKey deviceMtu s2
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym)))
    (hs2_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs2_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some c'))
    (hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs2_gen : s2.generation = s.generation)
    (hr'_gen : c'.generation = row.generation) (hsr : c'.state = .SynReceived)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s2
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym)) at_ c'
      (TcpLayerCookieProbe.probeOf inc p a r rm sx sm y ym)) :
    RowsInv mem laws config key cookieKey deviceMtu s2
      (TcpLayerCookieHost2.seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [TcpLayerCookieProbe.probeOf inc p a r rm sx sm y ym]))
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym)) := by
  have hproto' : (openInc inc p a r rm sx sm y ym []).proto = [.received r, .sent sx, .received y] := by
    show proj (entries (openInc inc p a r rm sx sm y ym []).log) = _
    rw [TcpLayerCookieHost.openInc_entries, List.append_nil, Uniq.proj_append,
      show proj (entries inc.log) = inc.proto from rfl, hclean.1]
    rfl
  have hnil : openEvs (slotRecordId at_ row) p r rm sx sm y ym =
      openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ [] := (List.append_nil _).symm
  rw [hnil] at hreads' hclk' hok ⊢
  exact TcpLayerCookieRows.seat_rowsInv (es := []) hreads hrows hslot hlis hcs hclean htakes hnet_of hp
    confirms synSeg synAckSeg synAt synAckAt synTaken values hproto' (fun e he => by cases he) hreads' hclk'
    hs2_cnt hs2_at hs2_ne hs2_gen hr'_gen (by rw [hsr]; trivial) (by rw [hsr]; nofun) hok

#print axioms probe_rowsInv

end TcpLayerCookieProbe
