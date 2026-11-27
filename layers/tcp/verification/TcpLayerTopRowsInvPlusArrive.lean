import TcpLayerTopRowsInvPlusKit
import TcpLayerTopHandshakeArriveBase

/-! # Carried arrivals

The arrivals that keep the row table and their relation's witness: the path
probe notice, the decoded group arrival, the segment that does not decode and the
ICMP error that matches no connection.
Each `_records` form is the arrival's obligation at a named witness
(`ArriveOblRecords`), from the step's `_with` form; each `_plus` form is the
obligation over the carried relation (`ArriveOblPlus`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArrive

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## A state whose row table reads the same -/

/-- A records step to a state whose row table reads as the old one's, at the old witness. -/
theorem recordsStep_of_rowsSame {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)}
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (rowsEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l') cs)
    (rows : RowsInv mem laws config key s' cs l') (notBefore : NotBeforeInv mem laws s' cs l')
    (due : DueInv mem laws s' cs l') : RecordsStep mem laws config key s cs s' l' :=
  ⟨cs, reads, rows, notBefore, due, fun hold => recordsInv_of_rows hold count rowsEq⟩

/-- An arrival whose every state reads the old row table at the old witness: its
obligation at the witness. -/
theorem arriveOblRecords_of_rowsSame {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key (RowsSameAt mem laws config key s cs) s l h now b) :
    ArriveOblRecords mem laws config key s cs l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr =>
    ⟨hr.1, recordsStep_of_rowsSame hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1
      hr.2.2.2.2.2.2⟩) H

/-- An arrival whose every state bumps one row's clock at the old witness: its
obligation at the witness (`lastRecords_of_bump`). -/
theorem arriveOblRecords_of_rowBump {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key (RowBumpAt mem laws config key s cs) s l h now b) :
    ArriveOblRecords mem laws config key s cs l h now b := by
  refine ArriveOblOver.mono (fun s' l' h' hr => ⟨hr.1, ?_⟩) H
  obtain ⟨-, reads, rows, notBefore, due, count, at_, row, x, slot, le, other, atRow⟩ := hr
  refine ⟨cs, reads, rows, notBefore, due, fun hold => ?_⟩
  refine recordsInv_step hold count other (fun _ _ => rfl) slot atRow (fun old => ?_)
  have hid : slotRecordId at_ ({ row with now := x } : conn.Conn Bf Rn) = slotRecordId at_ row := rfl
  rw [hid]
  exact TcpLayerTopRowsInvPlusSteps.lastRecords_of_bump x le old

/-- **The carried arrival over a kept row table.** An arrival whose `_with` form reads the
old row table at every witness holds over the carried relation. -/
theorem arriveOblPlus_of_rowsSame {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ArriveOblOver mem config key (RowsSameAt mem laws config key s cs) s l h now b) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_records H fun cs reads rows notBefore due =>
    arriveOblRecords_of_rowsSame (step cs reads rows notBefore due)

/-- **The carried arrival over one row's clock bump.** An arrival whose `_with` form bumps
one row's clock at every witness holds over the carried relation. -/
theorem arriveOblPlus_of_rowBump {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ArriveOblOver mem config key (RowBumpAt mem laws config key s cs) s l h now b) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_records H fun cs reads rows notBefore due =>
    arriveOblRecords_of_rowBump (step cs reads rows notBefore due)

/-! ## The path probe notice -/

theorem arrive_probe_due_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (hRel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.ProbeDue p pn) :=
  arriveOblRecords_of_rowsKept
    (TcpLayerTopHandshakeRowSpecs.arrive_probe_due_with now p pn hRel hreads hrows hnb hdue)

theorem arrive_probe_due_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (H : TcpTopInvPlus mem laws config key s l h) :
    ArriveOblPlus mem laws config key s l h now (.ProbeDue p pn) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_probe_due_records now p pn H.toRel reads rows notBefore due

/-! ## A segment that does not decode -/

theorem arrive_transport_discarded_same_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val)
      (.drop (decodeErrorOf decErr)))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsKept
    (TcpLayerTopHandshakeArriveBase.arrive_transport_discarded_same_with now eff proto dg srcA dstA
      net bytes segIn decErr hRel heff hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw
      hreads hrows hnb hdue)

theorem arrive_transport_discarded_same_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val)
      (.drop (decodeErrorOf decErr))) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_discarded_same_records now eff proto dg srcA dstA net bytes segIn decErr H.toRel
      heff hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw reads rows notBefore due

/-! ## A decoded group arrival -/

theorem arrive_transport_group_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (rel : TcpTopRel mem laws config key s l h)
    (effVal : eff.val = max s.clock.val now.val)
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsKept
    (TcpLayerTopHandshakeArriveBase.arrive_transport_group_with now eff proto dg src dst net bytes
      input seg rel effVal hostTime arrived group inputBytes localAddress pairNet below wire
      hreads hrows hnb hdue)

theorem arrive_transport_group_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key s l h)
    (effVal : eff.val = max s.clock.val now.val)
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg)) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_group_records now eff proto dg src dst net bytes input seg H.toRel effVal
      hostTime arrived group inputBytes localAddress pairNet below wire reads rows notBefore due

/-! ## An ICMP error that matches no connection -/

theorem arrive_icmp_unmatched_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key s l h)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [.unmatchedIcmp ((tcpHostForm config.receive_bytes key).clock l now) (tcpErroredOf e)]))
    (hrep : ∀ eff : U64, Tcp.report mem { s with clock := eff } e = ok { s with clock := eff })
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) :=
  arriveOblRecords_of_rowsKept
    (arrive_icmp_unmatched_with now p e hRel icmp hrep hreads hrows hnb hdue)

theorem arrive_icmp_unmatched_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (H : TcpTopInvPlus mem laws config key s l h)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [.unmatchedIcmp ((tcpHostForm config.receive_bytes key).clock l now) (tcpErroredOf e)]))
    (hrep : ∀ eff : U64, Tcp.report mem { s with clock := eff } e = ok { s with clock := eff }) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Error p e)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_icmp_unmatched_records now p e H.toRel icmp hrep reads rows notBefore due

end

#print axioms recordsStep_of_rowsSame
#print axioms arriveOblRecords_of_rowsSame
#print axioms arriveOblRecords_of_rowBump
#print axioms arriveOblPlus_of_rowsSame
#print axioms arriveOblPlus_of_rowBump
#print axioms arrive_probe_due_records
#print axioms arrive_probe_due_plus
#print axioms arrive_transport_discarded_same_records
#print axioms arrive_transport_discarded_same_plus
#print axioms arrive_transport_group_records
#print axioms arrive_transport_group_plus
#print axioms arrive_icmp_unmatched_records
#print axioms arrive_icmp_unmatched_plus

end TcpLayerTopRowsInvPlusArrive
