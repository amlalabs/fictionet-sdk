import TcpLayer.Step.Handshake.Arrive.Cookie.SeatsAt
import TcpLayer.Step.Handshake.Arrive.Cookie.ListenSeatedWith
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Take
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Take
import TcpLayer.Lemmas.Handshake.Cookie.Confirms
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Front

/-!
# A seated confirmation returns

RFC 4987 §3.6: when the confirm hook seats the connection a cookie stood for
on the LISTEN row the lookup named, `arrive` returns, on any network and at
any device MTU, with no arrival evidence.

* `seat_returns`: the general path at the device MTU returns from the host
  the lookup and the tick left (the take of `seat_take`, without the records
  of the seated row).
* `listen_seated_returns`: an arrival the hook seats (`SeatsAt`) returns.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus TcpLayerTopArriveOver
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeRowSpecs
open TcpLayerCookieSeatedPremises

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- **The general path returns on a seated confirmation**, from the host
`after` the lookup and the tick left: the hook's run and the take of
`seat_take`. -/
theorem seat_returns {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {after start clocked : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)}
    {h : List LayerEv} {startNow clock : U64} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {row : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (ce : Bool)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu after L h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs L)
    (notBefore : NotBeforeInv deviceMtu mem laws after cs L)
    (clockAfter : after.clock = clock)
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (slot : SlotSome mem after at_ row) (lis : row.state = .Listen)
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segEq : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags syns net = ok false)
    (seated : SeatedRun mem after at_ net decoded sg syns clock deviceMtu) :
    ∃ r final, Tcp.take_general_with_mtu mem start net bytes syns ce startNow deviceMtu =
      ok (r, final) := by
  obtain @⟨codec, row2, listener, accepted, seatedRow, ends, peerMss, peerIsn, back, free, sent, keyc, bits,
    slot2, state2, readEnds, cookieOk, route, admitted, slotMut, acceptSyn, room, seatIss,
    synAckEnd⟩ := seated
  have confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg syns clock
      deviceMtu = ok { after with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent clock)) } :=
    TcpEffect.open_cookie_listener_of_run mem
      (.seated keyc bits slot2 state2 readEnds cookieOk route admitted slotMut acceptSyn room seatIss
        synAckEnd)
  -- Between calls the stash is 0, so the hook seated at the device MTU.
  have mtuEq : TcpEffect.confirmMtu after deviceMtu = deviceMtu := by
    unfold TcpEffect.confirmMtu
    split
    · next zero => rw [zero]; exact rel.clock_inv.cookie_ack_mtu_zero
    · rfl
  rw [mtuEq] at acceptSyn
  have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ =
      ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := slot; exact hr
  have hlistener : listener = row := by
    obtain ⟨o, b', read, write⟩ := laws.rows.1 after.rows at_
    rw [slotMut] at write
    have same := (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1
    rw [← same, hrow] at read
    exact (Option.some.inj (TcpLayerScoreboard.ok_inj read)).symm
  rw [hlistener] at slotMut acceptSyn
  have run : Run mem laws config key cookieKey deviceMtu after cs L at_ row clock sg ends peerMss peerIsn
      accepted (TcpEffect.cookieAckOwed accepted free) seatedRow sent :=
    ⟨rows, notBefore, slot, lis, by rw [TcpLayerCookieCompose.accept_now]; exact acceptSyn, seatIss,
      synAckEnd, rel.clock_inv.device_mtu_range⟩
  obtain ⟨x, -, -, hrel, hfit, -⟩ := TcpLayerCookieCompose.ack_segment dec segEq
  rcases TcpLayerCookieConfirms.isn_cases mem cookieOk with acked | probe
  · obtain ⟨_sack, _sackLen, _ce1, _c1, _back3, _arrives, _est, _write3, taken⟩ :=
      TcpLayerCookieCompose.seat_take (ce := ce) advance lookup dec segEq ign run acked confirm slotMut
        readEnds bits hrel hfit
    exact ⟨_, _, taken⟩
  · obtain ⟨_sack, _sackLen, _ce1, _c1, _back3, _arrives, _nonProc, _owes, _ackOwed, _rowEq, _write3, taken⟩ :=
      TcpLayerCookieProbe.probe_take (ce := ce) advance lookup dec segEq ign run probe confirm slotMut
        readEnds bits hrel hfit (by rw [← clockAfter]; exact rel.clock_inv.clock_lt_far)
    exact ⟨_, _, taken⟩

/-- **An arrival the confirm hook seats returns** (RFC 4987 §3.6), whatever
the network and the device MTU: the row's tick (`listenTick_with`) and the
seated take (`seat_returns`). -/
theorem listen_seated_returns {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (seats : SeatsAt mem s now proto dg net bytes decoded deviceMtu) :
    ∃ s', (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
  obtain ⟨sy, ce, at_, row, eff, s0, s2, sg, hfind, hslot, hlis, clock, equiv, tick, segEq, ign,
    seated, publicRun⟩ := seats
  obtain ⟨events, hRel2, hclkAfter, hclk0, lookup, hslot2, -, bump, -⟩ :=
    listenTick_with hRel clock equiv hfind hslot hlis tick reads rows notBefore due
  obtain ⟨-, cs', -, rows', notBefore', -, -⟩ :=
    TcpLayerTopRowsInvPlusArrive.recordsStep_of_rowBump bump
  obtain ⟨r, final, run⟩ :=
    seat_returns ce hRel2 rows' notBefore' hclkAfter hclk0 lookup hslot2 hlis decode segEq ign seated
  exact ⟨final, publicRun r final run⟩

end TcpLayerCookieListenSplit
