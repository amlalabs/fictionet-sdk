import TcpLayer.Lemmas.Handshake.Listen.MappedAfterTimeout
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Step.Handshake.Arrive.Cookie.ListenSeatedReturns

/-!
# `arrive` returns on a record without TCP's arrival evidence

`tcp_meets_rfc_plus` takes TCP's arrival evidence (`tcpArrivalEvidence`): an
IPv6 datagram comes from a device that carries IPv6 (RFC 8200 section 5). The
evidence is read only where an arrival adds an IPv6 row (`RowMatchesInc.v6_device`).
`tcp_arrive_returns_off_device`: under the invariant, on a record without the
evidence (an IPv6 datagram on a device of IP MTU 68 to 1279), `arrive` returns.

The invariant holds no IPv6 row on such a device, so the lookup names no
connection (`no_row_off_device`): the arrival is a decode error, a group
arrival, an ignored SYN, a closed port or a LISTEN row. Each arm's step over
the invariant returns, save the two that seat an IPv6 row: a usable SYN on a
LISTEN row (`listen_syn_returns`, from `arrive_listen_syn_step`) and a
confirmation the cookie hook seats (`listen_seated_returns`, `SeatsAt`).

Native check: `listen_small_device_mtu` (layers/tcp/tests/suite) answers an
IPv6 SYN on a device of MTU 68 to 72 with a reset.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopRowsInvPlusPrepare (TickDeferredReceiptPlus Phase4TimersPlus
  idleRestartReceiptPlus heldFuturePlus)
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveListenSyn (ListenSynMssUsable)
open TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A usable SYN on the LISTEN row the lookup names returns
(`arrive_listen_syn_step`), on any network. -/
theorem listen_syn_returns {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {decoded : fictionet_proto_tcp.segment.Decoded} {at_ : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (readSyns : syns_of dg = ok syns)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitSyn : syn_ignored decoded.fields.flags syns net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (selected : SlotSome mem s at_ row) (listen : row.state = .Listen)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (usableMss : ListenSynMssUsable deviceMtu net row decoded) :
    ∃ s', (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
  obtain ⟨ce, input, ceRead, -⟩ := arrive_transport_read mem proto dg h addresses network datagram
    readSyns
  obtain ⟨seg, received, header, -⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by
    rw [header]
  by_cases hmap : TcpEffect.mappedOf net = true
  · obtain ⟨cs, reads, rows, nb, due⟩ := rel.witness
    obtain ⟨final, -, taken, -⟩ :=
      TcpLayerListenMappedAfterTimeout.listener_mapped_run_direct (ce := ce) now proto dg addresses network
        datagram readSyns decode admitSyn unicast find selected listen rst ack syn fin hmap (.inr usableMss)
        rel reads rows nb due
    exact ⟨final, TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s final now proto dg
      addresses network datagram readSyns ceRead taken unicast⟩
  have unmapped : TcpEffect.mappedOf net = false := by simpa using hmap
  obtain ⟨_eff, _tsOff, s2, _row', _sg, _ends, -, arrived, -⟩ :=
    TcpLayerTopHandshakeArriveListenSyn.arrive_listen_syn_step now proto dg net unmapped bytes syns ce
      decoded seg at_ row rel decode admitSyn find selected listen
      (by rw [flags]; exact rst) (by rw [flags]; exact ack) (by rw [flags]; exact syn)
      (by rw [flags]; exact fin) receivedWire header usableMss
      (fun r s' taken => TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s s' now
        proto dg addresses network datagram readSyns ceRead taken unicast)
  exact ⟨s2, arrived⟩

/-- Under the invariant, on a network the device does not carry, the lookup
names no row with a connection: every such row is on a network the device
carries (`RowMatchesInc.v6_device`), and its network is the segment's. -/
theorem no_row_off_device {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {net : fictionet_proto_tcp.segment.Network} (off : ¬ TcpEffect.V6Device net deviceMtu)
    {sp dp : U16} {slot : Usize} {row : conn.Conn Bf Rn}
    (find : Tcp.find_for mem s net sp dp = ok (some slot)) (selected : SlotSome mem s slot row)
    (four : HasFourTuple row.state) : False := by
  obtain ⟨_, _, rowsPlus, _, _⟩ := H.witness
  obtain ⟨_, _, matched, _⟩ := ((rowsPlus.1.slot_wf slot row selected).connected four).matched
  have device := matched.v6_device four
  obtain ⟨-, -, same⟩ :=
    TcpLayerTopCloseArriveUntaken.find_for_conn_ends mem s net sp dp slot row find selected four
  have carried : ∀ a b : fictionet_proto_tcp.segment.Network,
      TcpLayerTopCloseArriveUntaken.NetMatches a b → TcpEffect.V6Device a deviceMtu →
        TcpEffect.V6Device b deviceMtu := by
    intro a b
    cases a <;> cases b <;> simp [TcpLayerTopCloseArriveUntaken.NetMatches, TcpEffect.V6Device]
  exact off (carried _ _ same device)

/-- **`arrive` returns on a record without TCP's arrival evidence.** See the
module comment. -/
theorem tcp_arrive_returns_off_device {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (now : U64) (b : Bl)
    (off : ¬ TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b) :
    ∃ a s', (tcpTakes mem).arrive s now b = ok (a, s') := by
  classical
  -- `prepare` returns under the invariant (as in `tcp_meets_rfc_plus`).
  obtain ⟨unheld, heldExpiry⟩ :=
    TcpLayerTopRowsInvPlusPrepare.selectedDeferredTickReceiptsPlus_of_native (cookieKey := cookieKey)
      (deviceMtu := deviceMtu) (laws := laws) (config := config) (key := key)
      (by
        intro _ _ _ _ _ reads rows _ _ _ _ selected _ last
        exact ⟨rows.recovery selected last,
          TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rows selected last⟩)
  have tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu :=
    { unheld := unheld.toSelectedTickReceiptPlus
      heldFuture := heldFuturePlus
      heldExpiry := heldExpiry.toSelectedTickReceiptPlus }
  have p4 : Phase4TimersPlus mem laws config key cookieKey deviceMtu :=
    phaseFourTimersPlus_of_minimal tickDeferred idleRestartReceiptPlus
  have prepareTotal : ∀ (now : U64), ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro now
    obtain ⟨o, s', _, run, _⟩ := p4.prepare_step now H
    exact ⟨o, s', run⟩
  cases b with
  | ProbeDue p pn =>
    exact (off (by simp only [TcpProtoSpec.HostCalls.tcpArrivalEvidence])).elim
  | Upward up =>
    cases up with
    | Error p e => exact (off (by simp only [TcpProtoSpec.HostCalls.tcpArrivalEvidence])).elim
    | Transport proto dg =>
      by_contra stuck
      obtain ⟨a, s', arrived, -⟩ := TcpLayerTopRowsInvPlusArrive.arrive_transport_of_decoded_plus
        now proto dg H
        (fun src dst net bytes sy ce input decErr =>
          TcpLayerTopRowsInvPlusArriveMatched.arrive_transport_discarded_unicast_plus now proto dg
            src dst net bytes sy ce input decErr H)
        (fun src dst net bytes d addresses network datagram decode unicast => by
          have offNet : ¬ TcpEffect.V6Device net deviceMtu := fun device =>
            off (TcpEffect.arrival_of_v6Device device addresses network)
          exfalso
          by_cases seats : TcpLayerCookieListenSplit.SeatsAt mem s now proto dg net bytes d deviceMtu
          · obtain ⟨_, reads, rowsPlus, notBefore, due⟩ := H.witness
            obtain ⟨s', arrived⟩ := TcpLayerCookieListenSplit.listen_seated_returns H.toRel decode
              reads rowsPlus.1 notBefore due seats
            exact stuck ⟨_, s', arrived⟩
          · obtain ⟨a, s', arrived, -⟩ := TcpLayerTopRowsInvPlusArrive.arrive_transport_decoded_plus
              (v6ev := fun seated => absurd seated seats) now proto dg src dst net bytes d H
              addresses network datagram decode unicast
              (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
                mem now H.toRel pos (prepareTotal now))
              (listenerTimestamp_of_rowMatchesInc H.toRel)
              (fun sy slot row readSyns admitSyn find selected listen rst ack syn fin usable =>
                False.elim (stuck (by
                  obtain ⟨s', arrived⟩ := listen_syn_returns now proto dg H.toRel addresses network
                    datagram readSyns decode admitSyn find selected listen unicast rst ack syn fin
                    usable
                  exact ⟨_, s', arrived⟩)))
              (fun _ slot row _ _ find selected state => False.elim
                (no_row_off_device H offNet find selected (by rw [state]; trivial)))
              (fun _ slot row _ _ find selected state => False.elim
                (no_row_off_device H offNet find selected (by rw [state]; trivial)))
              (fun _ slot row _ _ find selected state => False.elim
                (no_row_off_device H offNet find selected (by
                  revert state; cases row.state <;> simp [IsOpenDataState, HasFourTuple])))
              (fun _ slot row _ _ find selected state => False.elim
                (no_row_off_device H offNet find selected (by
                  revert state; cases row.state <;> simp [IsClosingState, HasFourTuple])))
            exact stuck ⟨a, s', arrived⟩)
      exact stuck ⟨a, s', arrived⟩

/-- The translated arrival returns on every record under the TCP invariant. -/
theorem tcp_arrive_returns {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (now : U64) (b : Bl) :
    ∃ a s', (tcpTakes mem).arrive s now b = ok (a, s') := by
  by_cases evidence : tcpArrivalEvidence deviceMtu b
  · have meets := tcp_meets_rfc_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu)
      mem laws.buf laws.runs laws.rows laws.owed config key
    obtain ⟨a, s', run, _⟩ := meets.arrive now b inv evidence
    exact ⟨a, s', run⟩
  · exact tcp_arrive_returns_off_device inv now b evidence

end TcpLayerTopAssemblyDischarges
