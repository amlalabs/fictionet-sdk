import TcpLayer.Lemmas.Calls.TakeSegSpec.Dispatch

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCalls

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match (generalizing := false) n with
  | fictionet_proto_tcp.segment.Network.V4 s d =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

local notation "RFCERR " e:max => (match e with
  | user.CallError.ConnectionDoesNotExist => TcpProtoSpec.CallError.connectionDoesNotExist
  | user.CallError.ConnectionClosing => TcpProtoSpec.CallError.connectionClosing
  | user.CallError.ConnectionAlreadyExists => TcpProtoSpec.CallError.connectionAlreadyExists
  | user.CallError.RemoteSocketUnspecified => TcpProtoSpec.CallError.remoteSocketUnspecified
  | user.CallError.InvalidRemote => TcpProtoSpec.CallError.invalidRemote
  | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources
  | user.CallError.ConnectionReset => TcpProtoSpec.CallError.connectionReset
  | user.CallError.ConnectionRefused => TcpProtoSpec.CallError.connectionRefused
  | user.CallError.ConnectionTimedOut => TcpProtoSpec.CallError.connectionTimedOut
  | user.CallError.PortInUse => TcpProtoSpec.CallError.connectionAlreadyExists)

local notation "LIVE " a:max tr:max =>
  TcpProtoSpec.connectionLive a tr = true

local notation "endsPair " e:max =>
  ({ localSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := UInt16.ofNat (UScalar.val (conn.Ends.local_port e)) },
     remoteSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := UInt16.ofNat (UScalar.val (conn.Ends.remote_port e)) } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "inPair(" n ", " seg ")" =>
  ({ localSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := (TcpProtoSpec.Segment.header seg).dstPort },
     remoteSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := (TcpProtoSpec.Segment.header seg).srcPort } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Incarnation.ends (conn.Conn.incarnation r)))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Listen => some (rowAwaits r)
         | _ => none
       | none => none) rs } : TcpProtoSpec.Lookup.Records AddressesRoutes.Address)

local notation "inArrival(" d ", " n ", " seg ")" =>
  ({ segment := seg,
     broadcastDestination :=
       ((match (generalizing := false) fictionet_interface_datagrams.Datagram.delivery d with | .Unicast => false | _ => true)) ||
       TcpProtoSpec.Network.localGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src)),
     sourceValid :=
       (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class d with | .Broadcast | .Anycast => false | _ => true) &&
       !(TcpProtoSpec.Network.remoteGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src))),
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (match (generalizing := false) n with
       | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
       | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv) } :
    TcpProtoSpec.Arrival)

/-! # Host-level ingress dispatch and egress reset pipeline against `rfc/tcp`

Composes the per-function TCP proofs (`TcpLayerUser`, `TcpLayerHost`,
`TcpLayerDispatch`, `TcpSegmentRfc`, `TcpLayerQueue`) over the whole host `Tcp`:

* `take_dispatch_rfc`: the whole-host ingress `Tcp.take` composes queue
  backpressure (`Untaken`), wire decoding (`Received ... (.drop e)`),
  MUST-57/63 SYN discard (`Lookup.Dispatch ... .ignored`), and TCB / listener /
  CLOSED lookup (`Lookup.Dispatch`).
* `prepare_emit_reset_rfc`: the `Layer` trait's `wake`, `prepare`, and `emit`
  on a host with a queued reset wake immediately (`0#u64`), prepare a 20-byte
  TCP datagram (`protocol = 6`), and emit an encoded segment meeting
  `TcpProtoSpec.RstFormOk` (RFC 9293 §3.5.2). -/

/-! ## Notations into `rfc/tcp` (no package definitions in statements) -/


/-- The destination admission shared by the ordinary and predicted receive paths. -/
def UnicastDestination (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) : Prop :=
  ((match d.delivery with | .Unicast => false | _ => true) ||
    (match network with
      | .V4 src dst => TcpProtoSpec.Network.ipv4 dst.bv src.bv
      | .V6 src dst => TcpProtoSpec.Network.ipv6 dst.bv src.bv).localGroup) = false

private theorem ingress_of_unicast (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (seg : TcpProtoSpec.Segment)
    (admitted : UnicastDestination d network) :
    TcpProtoSpec.Lookup.discardsIngress inArrival(d, network, seg) =
      TcpProtoSpec.discardsSyn inArrival(d, network, seg) := by
  unfold TcpProtoSpec.Lookup.discardsIngress TcpProtoSpec.discardsBroadcast
  have hg : (inArrival(d, network, seg)).broadcastDestination = false := admitted
  rw [hg, Bool.false_or]

variable {M Bf Rn Rw Ow : Type}


private theorem unicastDestination_eq : UnicastDestination = TakeSegSpecInternal.UnicastDestination := by
  funext d n; unfold UnicastDestination TakeSegSpecInternal.UnicastDestination
  cases d.delivery <;> cases n <;> rfl

local notation "dispatchAt(" rs ", " pair ", " arr ", " idx ")" =>
  ((idx : Usize).val < List.length rs ∧ ∃ row, rs[(idx : Usize).val]? = some (some row) ∧
    ((row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧
        TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.tcb pair)) ∨
     (row.incarnation.state = .Listen ∧
        TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.listen (rowAwaits row)))))

local notation "cookieUntaken(" mem ", " lw ", " s ", " s' ", " sClk ", " rs ", " eff ")" =>
  (∃ t : Tcp _ _ _ _ _, (t = sClk ∨ ∃ idx0 : Usize, idx0.val < List.length rs ∧
      Tcp.tick_row_for_take mem sClk idx0 eff = ok (true, t)) ∧
    s' = { t with owed := Tcp.owed s' } ∧
    PoolProofs.Lawful.view lw (Tcp.owed s') = PoolProofs.Lawful.view lw (Tcp.owed s) ∧
    Slice.length (PoolProofs.Lawful.view lw (Tcp.owed s)) ≤ UScalar.val (Tcp.owed_len s))

local notation "handoffTo(" mem ", " s ", " rs ", " network ", " bytes ", " now
    ", " pair ", " arr ", " idx ")" =>
  (∃ origin : Usize, ∃ afterTick decoded segment offers,
    dispatchAt(rs, pair, arr, origin) ∧
    fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) ∧
    arrive.seg_of decoded (Slice.len bytes) = ok segment ∧
    Tcp.find_for mem s network decoded.fields.source_port
      decoded.fields.destination_port = ok (some origin) ∧
    Tcp.tick_row_for_take mem s origin now = ok (false, afterTick) ∧
    Tcp.time_wait_handoff mem afterTick origin network decoded.fields.source_port
      decoded.fields.destination_port segment decoded.options.mss 0#u32 =
        ok (offers, some idx))


private theorem take_general_dispatch_core {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (specNet : TcpProtoSpec.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (arrived : Arrived)
    (hsn : specNet = net⟦network⟧)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (admitted : UnicastDestination dgram network)
    (hsyns : syns_of dgram = ok syns)
    (htake : Tcp.take_general mem s network bytes syns ce now = ok (arrived, s')) :
    let sClk := TcpLayerStepClock.stepped s now
    (∃ e, arrived = .Dropped ∧ s' = sClk ∧ TcpProtoSpec.Received specNet ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received specNet ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            ((s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (b_exp, s')) ∧
              s.owed_len.val = (lw.view s.owed).length) ∨
            cookieUntaken(mem, lw, s, s', sClk, rs, TcpLayerStepClock.effNow s now)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            dispatchAt(rs, pair, arr, idx) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 (TcpLayerStepClock.effNow s now) = ok (true, s1)) ∨
            handoffTo(mem, sClk, rs, network, bytes, TcpLayerStepClock.effNow s now, pair, arr, idx)))) := by
  rw [unicastDestination_eq] at admitted
  exact TakeSegSpecInternal.take_general_dispatch_core lw rowsLawful bufLawful s s' rs count
    dgram network specNet bytes syns ce now arrived hsn hcnt hlen hrow admitted hsyns htake

theorem take_dispatch_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bufLawful : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s s' : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (count : Usize)
    (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (arrived : Arrived)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (hrm : ∀ i : Usize, i.val < rs.length →
      ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (rs[i.val]?.join, back) ∧
        back (rs[i.val]?.join) = s.rows)
    (hcache : ∀ r, some r ∈ rs → r.incarnation.state = .Established →
      (∃ pc, fictionet_proto_tcp.segment.pseudo_const r.incarnation.ends.network = ok pc ∧
        r.incarnation.tx_base_sum.val = pc.val + r.incarnation.ends.local_port.val + r.incarnation.ends.remote_port.val) ∧
      fictionet_proto_tcp.segment.max_segment_len r.incarnation.ends.network = ok r.incarnation.tx_max_len)
    (admitted : ((match dgram.delivery with | .Unicast => false | _ => true) ||
      (match network with
        | .V4 src dst => TcpProtoSpec.Network.ipv4 dst.bv src.bv
        | .V6 src dst => TcpProtoSpec.Network.ipv6 dst.bv src.bv).localGroup) = false)
    (hsyns : syns_of dgram = ok syns)
    (htake : Tcp.take mem s network bytes syns now = ok (arrived, s')) :
    let now' := if now.val < U64.max then now else 18446744073709551614#u64
    let sClk := if now' > s.clock then { s with clock := now' } else s
    let nowClk := if now' > s.clock then now' else s.clock
    (∃ e, arrived = .Dropped ∧
        (s' = sClk ∨ ∃ idx r back st',
          idx.val < rs.length ∧ rs[idx.val]? = some (some r) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows idx = ok (some r, back) ∧
          s' = { sClk with rows := back (some { r with recv_buffer.storage := st' }) }) ∧
        TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.drop e)) ∨
    (∃ seg, TcpProtoSpec.Received net⟦network⟧ ⟪bytes.val⟫ (.accept seg) ∧
        let arr := inArrival(dgram, network, seg)
        let pair := inPair(network, seg)
        (TcpProtoSpec.discardsSyn arr = true →
          arrived = .Ignored ∧ s' = sClk ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr .ignored) ∧
        (TcpProtoSpec.discardsSyn arr = false →
          (arrived = .Untaken →
            ((s' = sClk ∨ ∃ idx0 b_exp, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 nowClk = ok (b_exp, s')) ∧
              s.owed_len.val = (lw.view s.owed).length) ∨
            cookieUntaken(mem, lw, s, s', sClk, rs, nowClk)) ∧
          (arrived = .Closed →
            (∀ reply, TcpProtoSpec.ClosedOk arr reply →
              TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) pair arr (.closed reply)) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 nowClk = ok (true, s1))) ∧
          (∀ idx, arrived = .Row idx →
            dispatchAt(rs, pair, arr, idx) ∨
            (∃ idx0 s1, idx0.val < rs.length ∧
              Tcp.tick_row_for_take mem sClk idx0 nowClk = ok (true, s1)) ∨
            handoffTo(mem, sClk, rs, network, bytes, nowClk, pair, arr, idx)))) := by
  exact TakeSegSpecInternal.take_dispatch_rfc lw rowsLawful bufLawful s s' rs count
    dgram network bytes syns now arrived hcnt hlen hrow hrm hcache
    (by cases hd : dgram.delivery <;> cases network <;> (rw [hd] at admitted; exact admitted)) hsyns htake

theorem prepare_emit_reset_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (out : Slice U8)
    (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment) (rep : arrive.Reply)
    (hstart : s.owed_start.val < (lw.view s.owed).length)
    (hlen : s.owed_len.val ≤ (lw.view s.owed).length)
    (hpos : 0 < s.owed_len.val) (hdef : s.deferred_mask = 0#u8)
    (hout : out.length =
      if ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 then 20 else 24)
    (hts : ((lw.view s.owed).val[s.owed_start.val]'hstart).ts_present = false)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hports :
      let o := (lw.view s.owed).val[s.owed_start.val]'hstart
      UInt16.ofNat o.ends.local_port.val = s_in.header.dstPort ∧
      UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok 0#u64 ∧
    ∃ (hdr : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (s1 : Tcp M Bf Rn Rw Ow),
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hdr, s1) ∧
      hdr.len.val =
        (if ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 then 20 else 24) ∧
      hdr.requested.protocol = 6#u8 ∧
      hdr.least = 0#usize ∧
      ∃ (s2 : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (r : TcpProtoSpec.Segment),
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
          ok (s2, out') ∧
        s2.prepared = .Nothing ∧
        TcpProtoSpec.Encodes net⟦((lw.view s.owed).val[s.owed_start.val]'hstart).ends.network⟧ r
          ⟪out'.val⟫ ∧
        let o := (lw.view s.owed).val[s.owed_start.val]'hstart
        ((match (generalizing := false) rep with
          | .None => False
          | .Advise => False
          | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
          | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) →
          TcpProtoSpec.RstFormOk s_in r) ∧
        (o.flags = (arrive.SYN ||| arrive.ACK) → o.ack = core.num.U32.wrapping_add sg.seq 1#u32 →
          o.syn_mss ≠ 0#u16 →
          r.header.srcPort = s_in.header.dstPort ∧ r.header.dstPort = s_in.header.srcPort ∧
          r.header.seq = UInt32.ofNat o.seq.val ∧ r.header.ack = s_in.header.seq + 1 ∧
          r.header.flags = TcpProtoSpec.Cookie.synAckOnly ∧ r.header.window = 0 ∧
          r.options = [TcpProtoSpec.TcpOption.mss (UInt16.ofNat o.syn_mss.val)] ∧
          0 < (UInt16.ofNat o.syn_mss.val).toNat ∧ r.data = []) := by
  have hpos_u : s.owed_len > 0#usize := hpos
  have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
  refine ⟨?_, ?_⟩
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
    simp only [hpos_u, hdef, hm0, lift, bind_ok, decide_true, Bool.true_and, ↓reduceIte]
  · obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hstart)
    obtain ⟨ip, hip⟩ := TcpLayerHost.send_of_owed_ok o (TcpEffect.wireLen o)
    have hproto : ip.protocol = 6#u8 := by
      unfold send_of_owed send_of_with at hip
      obtain ⟨p, hp⟩ := TcpLayerHost.length_ok (TcpEffect.wireLen o)
      cases hn : o.ends.network with
      | V4 _ _ =>
        rw [hn] at hip
        simp only [TcpLayerHost.addresses_of_v4, hp, bind_ok] at hip
        rw [← ok_inj hip]
        simp [PROTOCOL_eq]
      | V6 _ _ =>
        rw [hn] at hip
        simp only [TcpLayerHost.addresses_of_v6, hp, bind_ok] at hip
        rw [← ok_inj hip]
        simp [PROTOCOL_eq]
    have hots : o.ts_present = false := by rw [hov]; exact hts
    let s1 : Tcp M Bf Rn Rw Ow :=
      { s with prepared := .Reset, clock := TcpLayerStepClock.effNow s now }
    have hclen : Tcp.choose_len mem s now =
        ok (some (TcpEffect.wireLen o), s1) := by
      unfold Tcp.choose_len
      simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_eq,
        TcpLayerStepClock.stepped_clockAt, TcpLayerStepClock.effNow_clockAt, TcpLayerStepClock.stepped_eq]
      simp only [hpos_u, hdef, hm0, lw.as_ref, ho, hots, lift, bind_ok, decide_true,
        Bool.true_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, s1,
        TcpLayerStepClock.stepped_eq, TcpEffect.owed_wire_len_eq]
    have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some { len := TcpEffect.wireLen o, requested := ip, least := 0#usize }, s1) := by
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      rw [hclen, bind_ok]
      simp [s1, lw.as_ref, ho, hip, TcpLayerStepClock.stepped_eq]
    have hlenv : (TcpEffect.wireLen o).val =
        (if ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 then 20 else 24) := by
      rw [TcpEffect.wireLen_val, hots, hov]
      by_cases m : ((lw.view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 <;> simp [m]
    obtain ⟨s2, out', r, hwr, henc, hrst_ok, hcookie⟩ := TcpLayerDispatch.write_reset_rfc lw s1 out sg s_in rep
      hstart hlen hpos hout hts hseq hack hf ht hlt hrst hrep hports
    have hreached : Machines.callTime now ≤ s1.clock.val := by
      show Machines.callTime now ≤ (TcpLayerStepClock.effNow s now).val
      rw [TcpLayerStepClock.effNow_val]
      exact Nat.le_max_left _ _
    have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out =
        ok ({ s2 with prepared := .Nothing }, out') := by
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit Tcp.write_chosen
      rw [TcpLayerStepClock.step_clock_of_le mem s1 now hreached]
      simp [s1, hwr]
    exact ⟨_, s1, hprep, hlenv, hproto, rfl, { s2 with prepared := .Nothing }, out', r, hemit, rfl,
      henc, hrst_ok, hcookie⟩

#print axioms take_dispatch_rfc
#print axioms prepare_emit_reset_rfc

end TcpLayerCalls

namespace TcpLayerTopDataGeneralGoHost

open TcpProtoSpec

/-- The segment `decode_received_rfc_with_options` names for octets that
`decode_received` accepts as `decoded`: the arrival's segment at the host
step. -/
noncomputable def takeSeg {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) :
    Segment :=
  Classical.choose (TcpLayerCalls.decode_received_rfc_with_options netR bytes _ hdec)

/-- The octets are accepted as `takeSeg hdec`, whose options are the decoded
ones. -/
theorem takeSeg_spec {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) :
    Received (TcpSegmentRfc.netOf netR) (bytes.val.map (fun b : U8 => UInt8.ofNat b.val)) (.accept (takeSeg hdec)) ∧
      TcpSegmentRfc.Rep decoded.options (takeSeg hdec).options := by
  have h := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options netR bytes _ hdec)
  refine ⟨?_, h.2.2⟩
  have h1 := h.1
  revert h1
  cases netR <;> exact id

#print axioms takeSeg_spec

end TcpLayerTopDataGeneralGoHost
