import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Accept
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch
import TcpLayer.Lemmas.Handshake.Arrive.Discarded
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Decoded
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
/-! # Carried arrivals

The arrivals that keep the row table and their relation's witness: the path
probe notice, the decoded group arrival and the segment that does not decode
(the ICMP error is `TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_plus`), together with the bad-checksum fast-path
drop, ignored SYN, closed-port stateless reset, listener non-SYN / full-queue /
zero-MSS / passive-SYN accept, and the top-level `recordsPreserved_arrive_of_leaves`
router.
Each `_records` form is the arrival's obligation at a named witness
(`ArriveOblRecords`), from the step's `_with` form; each `_plus` form is the
obligation over the carried relation (`ArriveOblPlus`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeDiscardedHelpers
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenBackpressure
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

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
theorem recordsStep_of_rowBump {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (hr : RowBumpAt mem laws config key s cs s' l' h') :
    TcpTopRel mem laws config key s' l' h' ∧ RecordsStep mem laws config key s cs s' l' := by
  refine ⟨hr.1, ?_⟩
  obtain ⟨-, reads, rows, notBefore, due, count, at_, row, x, slot, le, other, atRow⟩ := hr
  refine ⟨cs, reads, rows, notBefore, due, fun hold => ?_⟩
  refine recordsInv_step hold count other (fun _ _ => rfl) slot atRow (fun old => ?_)
  have hid : slotRecordId at_ ({ row with now := x } : conn.Conn Bf Rn) = slotRecordId at_ row := rfl
  rw [hid]
  exact TcpLayerTopRowsInvPlusSteps.lastRecords_of_bump x le old

theorem arriveOblRecords_of_rowBump {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key (RowBumpAt mem laws config key s cs) s l h now b) :
    ArriveOblRecords mem laws config key s cs l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => recordsStep_of_rowBump hr) H

/-- The taken branch of `ArriveOblOver` at `Rel`: the arrival is answered `Done` and its
record is taken below. -/
def TakenOver (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (b : Bl) :
    Prop :=
  ∃ s' es, (tcpTakes mem).arrive s now b = ok (.Done, s') ∧ Rel s' (l ++ es) (h ++ [.below b]) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)

/-- A taken arrival meets its obligation through the taken branch. -/
theorem TakenOver.over {Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TakenOver mem config key Rel s l h now b) : ArriveOblOver mem config key Rel s l h now b := by
  obtain ⟨s', es, arrived, related, atTime, onTime⟩ := H
  exact ⟨.Done, s', arrived, trivial,
    Or.inl ⟨es, related, atTime, onTime, (fun held => by cases held), (fun _ up => by cases up)⟩⟩

theorem TakenOver.mono {Rel Rel' : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    (f : ∀ s l h, Rel s l h → Rel' s l h)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TakenOver mem config key Rel s l h now b) : TakenOver mem config key Rel' s l h now b := by
  obtain ⟨s', es, arrived, related, atTime, onTime⟩ := H
  exact ⟨s', es, arrived, f _ _ _ related, atTime, onTime⟩

/-- A taken arrival with its records step at every witness is carried. -/
theorem TakenOver.plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      TakenOver mem config key
        (fun s' l' h' => TcpTopRel mem laws config key s' l' h' ∧
          RecordsStep mem laws config key s cs s' l') s l h now b) :
    TakenOver mem config key (TcpTopInvPlus mem laws config key) s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact (step cs reads rows notBefore due).mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 records)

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
    (heff : eff.val = max s.clock.val (callTime now))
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
    (heff : eff.val = max s.clock.val (callTime now))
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
    (effVal : eff.val = max s.clock.val (callTime now))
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
    (effVal : eff.val = max s.clock.val (callTime now))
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

/-! ## Named-record `RecordsInv` step helpers and closed/listen slot discharges -/

/-- `recordsInv_step` when `cs'` agrees with `cs` on every named record `n ∈ names (toHostLog l)`
other than `slotRecordId at_ row` (as in normalized `cs'` witnesses). -/
theorem recordsInv_step_named {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (at_rec : LastRecords (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))) :
    RecordsInv laws s' cs' := by
  intro j r hs'
  by_cases hj : j = at_
  · subst hj
    obtain rfl := slotSome_eq_of_row hs' at_row
    exact at_rec (hold.last slot)
  · obtain ⟨n, hn, hlt, hr⟩ := hs'
    rw [other j hj] at hr
    have hs : SlotSome mem s j r := ⟨n, by rw [← count]; exact hn, hlt, hr⟩
    by_cases hft : HasFourTuple r.state
    · obtain ⟨inc0, -, hm0, -⟩ :=
        (hrows.connected hs hft).matched
      rw [cs_other _ (TcpLayerTopFrameHost.other_id_ne j r hj) hm0.in_names]
      exact hold j r hs
    · exact LastRecords.of_not_four hft

/-- `recordsInv_gone` when `cs'` agrees with `cs` on every named record `n ∈ names (toHostLog l)`
other than `slotRecordId at_ row`. -/
theorem recordsInv_gone_named {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (gone : ¬ HasFourTuple row'.state) :
    RecordsInv laws s' cs' :=
  recordsInv_step_named hold hrows count other cs_other slot at_row
    (fun _ => LastRecords.of_not_four gone)

/-- Any slot step that leaves `row'.state = .Closed ∨ row'.state = .Listen` preserves `RecordsInv`. -/
theorem recordsInv_of_closed_or_listen {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hcl : row'.state = .Closed ∨ row'.state = .Listen) :
    RecordsInv laws s' cs' :=
  recordsInv_gone_named hold hrows count other cs_other slot at_row
    (by rcases hcl with h | h <;> rw [h] <;> exact id)

/-! ## Witness preservation across non-connection host events and row-table equivalences -/

/-- `RowsInv`, `NotBeforeInv`, and `DueInv` depend on `s` only through `s.rows`, `s.clock`,
and `s.reports_owed`. -/
theorem witness_of_rows_clock_rep {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (hrep : s0.reports_owed = s.reports_owed) (hclk : s0.clock = s.clock)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    RowsInv mem laws config key s0 cs l ∧ NotBeforeInv mem laws s0 cs l ∧
      DueInv mem laws s0 cs l := by
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns mem laws s0 l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact
      { count_ok := by
          obtain ⟨n, h1, h2⟩ := hrows.count_ok
          exact ⟨n, hcnt.trans h1, h2⟩
        gen_mono := fun i r g hs => hrows.gen_mono i r g ((hslot_iff i r).mp hs)
        cold_mask_sound := fun i r hs => hrows.cold_mask_sound i r ((hslot_iff i r).mp hs)
        live_no_reset := fun i r hs => hrows.live_no_reset i r ((hslot_iff i r).mp hs)
        live_no_close_report := fun i r hs => hrows.live_no_close_report i r ((hslot_iff i r).mp hs)
        est_fin_none := fun i r hs => hrows.est_fin_none i r ((hslot_iff i r).mp hs)
        est_recv_fin := fun i r hs => hrows.est_recv_fin i r ((hslot_iff i r).mp hs)
        rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
        retrans_limits_wf := fun i r hs => hrows.retrans_limits_wf i r ((hslot_iff i r).mp hs)
        syn_una_iss_sync := fun i r hs => hrows.syn_una_iss_sync i r ((hslot_iff i r).mp hs)
        ts_offset_sync := fun i r hs => hrows.ts_offset_sync i r ((hslot_iff i r).mp hs)
        receive_shift_sync := fun i r hs => hrows.receive_shift_sync i r ((hslot_iff i r).mp hs)
        pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
        send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun h => hna ((hown_iff nm inc).mpr h))
        unique_tcb := fun i j r1 r2 hne hs1 hs2 =>
          hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        unique_listen := fun i j r1 r2 hne hs1 hs2 =>
          hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hact_iff i r inc).mp ha) }
  · exact
      { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact_iff i r inc).mp ha)
        persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact_iff i r inc).mp ha)
        persist_at_una := fun i r inc ha => by
          rw [hclk]
          exact hnb.persist_at_una i r inc ((hact_iff i r inc).mp ha)
        time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact_iff i r inc).mp ha)
        time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
        user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
        idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
        idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
        rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
        timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) }
  · exact
      { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc ((hact_iff i r inc).mp ha)
        active_open_syn_due := fun i r inc ha => by
          rw [hclk]; exact hdue.active_open_syn_due i r inc ((hact_iff i r inc).mp ha)
        ack_deadline_armed := fun i r inc idx rx ha => by rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx ((hact_iff i r inc).mp ha)
        unacked_rto_armed := fun i r inc t0 ha => by rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 ((hact_iff i r inc).mp ha)
        unacked_retransmit_armed := fun i r inc ha => by rw [hclk]; exact hdue.unacked_retransmit_armed i r inc ((hact_iff i r inc).mp ha)
        zwp_armed := fun i r inc b ha => by rw [hclk]; exact hdue.zwp_armed i r inc b ((hact_iff i r inc).mp ha)
        fin_queued_progress := fun i r inc ha => by rw [hclk]; exact hdue.fin_queued_progress i r inc ((hact_iff i r inc).mp ha)
        fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc ((hact_iff i r inc).mp ha)
        unsent_progress := fun i r inc ha => by rw [hclk]; exact hdue.unsent_progress i r inc ((hact_iff i r inc).mp ha)
        pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
        pending_report_pullable := fun i r inc ha hnp => by
          rw [hrep]; exact hdue.pending_report_pullable i r inc ((hact_iff i r inc).mp ha) hnp }

/-- `tcpTopRel_of_owed_view_eq` at a named witness `cs`. -/
theorem tcpTopRel_of_owed_view_eq_with {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (hview : (owedLaw laws).view s0.owed = (owedLaw laws).view s.owed)
    (hstart : s0.owed_start = s.owed_start) (hlen : s0.owed_len = s.owed_len)
    (hkey : s0.key = s.key) (hturn : s0.turn = s.turn)
    (hrep : s0.reports_owed = s.reports_owed) (hadv : s0.advice_owed = s.advice_owed)
    (hdm : s0.deferred_mask = s.deferred_mask) (hda : s0.deferred_at = s.deferred_at)
    (hclk : s0.clock = s.clock)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key s0 l h ∧ RowsInv mem laws config key s0 cs l ∧
      NotBeforeInv mem laws s0 cs l ∧ DueInv mem laws s0 cs l :=
  ⟨tcpTopRel_of_owed_view_eq hview hstart hlen hkey hturn hrep hadv hdm hda hclk hcnt hrow hRel,
   witness_of_rows_clock_rep hrep hclk hcnt hrow hrows hnb hdue⟩

private theorem latest_snoc_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes key).clock l now)) :
    (tcpHostForm receiveBytes key).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes key).clock l now := by
  let r := tcpHostForm receiveBytes key
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have ht_ev : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
  rw [hsing]
  show max (r.latest l) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l)
  omega

/-- Witness preservation (`HostReads`, `RowsInv`, `NotBeforeInv`, `DueInv` at the same `cs`)
when appending a non-`.conn` host event `ev` (`toHostLog [ev] = [he]`) and advancing the host
clock to `eff`. -/
theorem witness_of_non_conn_ev {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hevok : EvOk cs (toHostLog l) he) :
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key { s with clock := eff } cs (l ++ [ev]) ∧
    NotBeforeInv mem laws { s with clock := eff } cs (l ++ [ev]) ∧
    DueInv mem laws { s with clock := eff } cs (l ++ [ev]) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append, hthl_ev]
  have hnames : HostForm.names (toHostLog (l ++ [ev])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_snoc_eq_clock l ev now htime_ev
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]
      exact hrec_r nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          simp at hle; omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi; rw [List.take_left]; exact hevok
    · constructor
      · intro i nm x hi hop j hj x'
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnc nm x hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj hlt)]
        exact hopen_ok.1 i nm x hi hop j hj x'
      · intro i t0 aw la hi
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnot_ref t0 aw la hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hopen_ok.2 i t0 aw la hi
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]; exact huniq_tcb i nm₁ nm₂ p hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        have hr1 : HostForm.recordAt cs (toHostLog l ++ [he]) nm₁ = HostForm.recordAt cs (toHostLog l) nm₁ := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc nm₁
        have hr2 : HostForm.recordAt cs (toHostLog l ++ [he]) nm₂ = HostForm.recordAt cs (toHostLog l) nm₂ := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc nm₂
        rw [htake, hr1, hr2]
        have h1 := huniq_tcb (toHostLog l).length nm₁ nm₂ p hne; rwa [List.take_length] at h1
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      have hlt : i < (toHostLog l).length := by
        by_contra hge
        have hle : i < (toHostLog l ++ [he]).length := by
          by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
        simp at hle; have heq : i = (toHostLog l).length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; exact hnc nm x hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      exact hact_open i nm x t0 la b0 r0 p hi hx hp nm' hne
    · intro i n1 n2 aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]; exact hlisU i n1 n2 aw1 aw2 hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        have hr1 : HostForm.recordAt cs (toHostLog l ++ [he]) n1 = HostForm.recordAt cs (toHostLog l) n1 := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc n1
        have hr2 : HostForm.recordAt cs (toHostLog l ++ [he]) n2 = HostForm.recordAt cs (toHostLog l) n2 := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc n2
        rw [htake, hr1, hr2]
        have h1 := hlisU (toHostLog l).length n1 n2 aw1 aw2 hne; rwa [List.take_length] at h1
    · intro n hn idx c hget hend hns
      rw [names_snoc_non_conn _ he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at hbe
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; rw [htime_he] at htb; cases htb
      exact hhost_le a ha ta hta
  have hrm_mp : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrm_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s1 cs (l ++ [ev]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun _ _ _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s1 (l ++ [ev]) nm inc := fun _ _ ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, h1, h2, h3, hrm_mp _ _ _ h4⟩
  refine ⟨hreads', ?_, ?_, ?_⟩
  · exact
      { count_ok := hrows.count_ok
        gen_mono := fun i row g hslot hmem => hrows.gen_mono i row g hslot (by rwa [hnames] at hmem)
        cold_mask_sound := hrows.cold_mask_sound, live_no_reset := hrows.live_no_reset
        live_no_close_report := hrows.live_no_close_report, est_fin_none := hrows.est_fin_none
        est_recv_fin := hrows.est_recv_fin
        rx_shift_eq := hrows.rx_shift_eq, retrans_limits_wf := hrows.retrans_limits_wf
        syn_una_iss_sync := hrows.syn_una_iss_sync, ts_offset_sync := hrows.ts_offset_sync
        receive_shift_sync := hrows.receive_shift_sync, pre_sync_clean := hrows.pre_sync_clean
        send_max_le_buf := hrows.send_max_le_buf
        listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [← hnames])
        reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [← hnames])
        all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [← hnames])
        slot_wf := fun i row hslot => by
          have hwf := hrows.slot_wf i row hslot
          refine { hwf with
              listener := ?_
              connected := ?_ }
          · intro hlis; obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
            exact ⟨hwk, inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
          · intro hft
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
              f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              inc, hlast, hrm, hpos⟩ := hwf.connected hft
            exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
              f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
        closed_inc_ended := fun nm hnm inc hinc hna => by
          obtain ⟨hend, hrest, -⟩ :=
            hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
          exact ⟨hend, hrest, TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
            hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat)⟩
        unique_tcb := hrows.unique_tcb, unique_listen := hrows.unique_listen
        reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
  · exact
      { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
        persist_at_una := fun i row inc ha =>
          (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
        persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
        time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
        time_wait_only := hnb.time_wait_only
        user_timeout_valid := hnb.user_timeout_valid
        idle_positive_and_eligible := hnb.idle_positive_and_eligible
        idle_deadlines_exact := hnb.idle_deadlines_exact
        rtt_min_floor := hnb.rtt_min_floor
        timers_wake_eq := hnb.timers_wake_eq }
  · exact
      { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
        active_open_syn_due := fun i row inc ha hss hnx =>
          (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s1]; omega)⟩)
        ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
          obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
          · exact Or.inl ha1
          · exact Or.inr (Or.inl ⟨ha2a, ha2b,
              hdef.imp (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he'))
                (fun hle => by dsimp only [s1]; omega)⟩)
          · exact Or.inr (Or.inr ha3)
        unacked_rto_armed := fun i row inc t0 ha heo => by
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
          refine ⟨hlt, ?_⟩
          rcases hdisj with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h3.clock_mono (by dsimp only [s1]; omega)))
        unacked_retransmit_armed := fun i row inc ha hlt =>
          (hdue.unacked_retransmit_armed i row inc (hact_mp i row inc ha) hlt).imp id
            (fun h => h.imp (fun h3 => h3.clock_mono (by dsimp only [s1]; omega)) id)
        zwp_armed := fun i row inc b ha hpw hlen => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with a1 | a2 | hrt_zwp | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (a3.clock_mono (by dsimp only [s1]; omega))))
          · rcases h2 hlt with a1 | a2 | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (a3.clock_mono (by dsimp only [s1]; omega)))
        fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
        fin_queued_progress := fun i row inc ha hq => by
          rcases hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hq with a1 | a2 | a3 | a4
          · exact Or.inl a1
          · exact Or.inr (Or.inl a2)
          · exact Or.inr (Or.inr (Or.inl a3))
          · exact Or.inr (Or.inr (Or.inr (by dsimp only [s1]; omega)))
        unsent_progress := fun i row inc ha hft hns hlen hum => by
          rcases hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen hum with a1 | a2 | a3
          · exact Or.inl a1
          · exact Or.inr (Or.inl a2)
          · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
        pending_reset_tracked := hdue.pending_reset_tracked
        pending_report_pullable := fun i row inc ha =>
          hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }

/-- `step_host_reply_owe` at a named witness `cs`. -/
theorem step_host_reply_owe_with {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h xs : List LayerEv} (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (arr : HostForm.Arriving) (r_seg : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes)
    (item : Owed)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (howed_ev : ∀ st, HostCalls.owedStep st ev = some { st with replies := st.replies ++ [.reply arr r_seg bs] })
    (hrep_ev : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he)
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down)
    (hs'_rows : s'.rows = s.rows) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dmask : s'.deferred_mask = s.deferred_mask) (hs'_dat : s'.deferred_at = s.deferred_at)
    (hs'_clk : s'.clock = eff)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length]? = some item)
    (hmatch : OwedItemMatches item (.reply arr r_seg bs))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key s' cs (l ++ [ev]) ∧
    NotBeforeInv mem laws s' cs (l ++ [ev]) ∧
    DueInv mem laws s' cs (l ++ [ev]) := by
  obtain ⟨hRel', hAt, hOT⟩ := step_host_reply_owe now eff ev he arr r_seg bs item hRel heff
    hthl_ev hnc htime_ev htime_he howed_ev hrep_ev hne_def hevok hnot_ref hbelow habove hup hdown
    hs'_rows hs'_key hs'_turn hs'_rep hs'_adv hs'_dmask hs'_dat hs'_clk hs'_start hs'_cap hs'_len
    hs'_lt hs'_old hs'_new hmatch
  obtain ⟨hreads', hrows1, hnb1, hdue1⟩ := witness_of_non_conn_ev now eff ev he hRel heff
    hthl_ev hnc htime_ev htime_he hnot_ref hreads hrows hnb hdue (hevok cs hreads hrows)
  obtain ⟨hrows', hnb', hdue'⟩ := witness_of_rows_clock_rep (s := { s with clock := eff }) hs'_rep hs'_clk
    (by rw [hs'_rows]) (fun _ => by rw [hs'_rows]) hrows1 hnb1 hdue1
  exact ⟨hRel', hAt, hOT, hreads', hrows', hnb', hdue'⟩

/-- `step_host_non_conn_with_rec` at a named witness `cs`. -/
theorem step_host_non_conn_with_rec_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h xs : List LayerEv} (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he)
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [.host he]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs ∧
    RowsInv mem laws config key { s with clock := eff } cs (l ++ [.host he]) ∧
    NotBeforeInv mem laws { s with clock := eff } cs (l ++ [.host he]) ∧
    DueInv mem laws { s with clock := eff } cs (l ++ [.host he]) := by
  obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec now eff he hRel heff hnc hnorep htime
    hevok hnot_ref hbelow habove hup hdown
  obtain ⟨hreads', hrows1, hnb1, hdue1⟩ := witness_of_non_conn_ev now eff (.host he) he hRel heff
    rfl hnc (by simpa [CallsEv.time] using htime) htime hnot_ref hreads hrows hnb hdue
    (hevok cs hreads hrows)
  exact ⟨hRel1, hAt, hOT, hreads', hrows1, hnb1, hdue1⟩

/-! ## Speculative `recv_buffer` free-space copy and general decode-fail arrivals -/

/-- `RowRecords` is unchanged by replacing `row.recv_buffer` with `r_buf`. -/
theorem rowRecords_replace_recv_buf {row : conn.Conn Bf Rn} {r_buf : ring.Ring Bf} {inc : Inc Msg}
    (h : RowRecords (runsLaw laws) row inc) :
    RowRecords (runsLaw laws) { row with recv_buffer := r_buf } inc :=
  TcpLayerTopRowsInvPlusSteps.rowRecords_of_append (es := []) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl (Nat.le_refl _) rfl rfl rfl id rfl rfl
      (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl
    id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

/-- `LastRecords` is unchanged by replacing `row.recv_buffer` with `r_buf`. -/
theorem lastRecords_replace_recv_buf {row : conn.Conn Bf Rn} {r_buf : ring.Ring Bf}
    {L : List (Inc Msg)} (h : LastRecords (runsLaw laws) row L) :
    LastRecords (runsLaw laws) { row with recv_buffer := r_buf } L :=
  h.of_kept (ReopenKept.of_same rfl rfl) (fun _ _ r => rowRecords_replace_recv_buf r)

/-- `RecordsInv` is preserved when slot `at_` has `row.recv_buffer` replaced by `r_buf`. -/
theorem recordsInv_replace_recv_buf {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {r_buf : ring.Ring Bf}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with recv_buffer := r_buf })) :
    RecordsInv laws s' cs :=
  recordsInv_step hold count other (fun _ _ => rfl) slot at_row lastRecords_replace_recv_buf

/-- `tcpTopRel_replace_recv_buf_free` at a named witness `cs`. -/
theorem tcpTopRel_replace_recv_buf_free_with {s_a s_b : Tcp M Bf Rn Rw Ow}
    {l' : List (CallsEv Msg)} {h' : List LayerEv} {cs : Nat → List (Inc Msg)}
    (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
    (hearly0 : row.early.len = 0#usize)
    (hbuf_len : ((bufLaw laws).view r_buf.storage).length =
      ((bufLaw laws).view row.recv_buffer.storage).length)
    (hbuf_st : r_buf.start = row.recv_buffer.start)
    (hbuf_rl : r_buf.len = row.recv_buffer.len)
    (hbuf_live : ∀ k < row.recv_buffer.len.val,
      ((bufLaw laws).view r_buf.storage).val[(row.recv_buffer.start.val + k) %
        ((bufLaw laws).view row.recv_buffer.storage).length]? =
      ((bufLaw laws).view row.recv_buffer.storage).val[(row.recv_buffer.start.val + k) %
        ((bufLaw laws).view row.recv_buffer.storage).length]?)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start)
    (h_ol : s_a.owed_len = s_b.owed_len) (h_k : s_a.key = s_b.key)
    (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_clk : s_a.clock = s_b.clock)
    (hcnt_ab : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows at_ =
      ok (some { row with recv_buffer := r_buf }))
    (hslot_b : SlotSome mem s_b at_ row)
    (hR : TcpTopRel mem laws config key s_b l' h')
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs)
    (hrows : RowsInv mem laws config key s_b cs l')
    (hnb : NotBeforeInv mem laws s_b cs l') (hdue : DueInv mem laws s_b cs l') :
    TcpTopRel mem laws config key s_a l' h' ∧ RowsInv mem laws config key s_a cs l' ∧
      NotBeforeInv mem laws s_a cs l' ∧ DueInv mem laws s_a cs l' := by
  let row2 : conn.Conn Bf Rn := { row with recv_buffer := r_buf }
  have hbyte_eq : ∀ k < row.recv_buffer.len.val,
      ringByteAt (bufLaw laws) r_buf k = ringByteAt (bufLaw laws) row.recv_buffer k := by
    intro k hk; unfold ringByteAt; dsimp only
    rw [hbuf_st, hbuf_len, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hbuf_live k hk]
  have hboard_nil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.early.rows) row.early.len = [] := by
    rw [hearly0]; simp [TcpLayerSackInv.boardOf]
  have hrm_iff : ∀ inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := by
    intro inc
    constructor <;> intro hrm
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns; dsimp only [row2, OfferOpens] at h ⊢
            rwa [hbuf_len, hbuf_rl] at h
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2] at h1 h2 h3 h4; rw [hbuf_rl] at h1 h4
            exact ⟨h1, h2, h3, fun k hk => by rw [← hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho; dsimp only [row2] at h; rwa [hbuf_len] at h }
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns; dsimp only [row2, OfferOpens] at h ⊢
            rwa [hbuf_len, hbuf_rl]
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2]; rw [hbuf_rl]
            exact ⟨h1, h2, h3, fun k hk => by rw [hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by
            dsimp only [row2] at hr; rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho; dsimp only [row2]; rwa [hbuf_len] }
  have hact_iff : ∀ inc,
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row2 inc ↔
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row inc := fun inc =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mp h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mpr h3⟩⟩
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hR hreads hrows hnb hdue hslot_b
    ⟨h_clk, h_o, h_os, h_ol, h_k, h_t, h_dm, h_da, hcnt_ab, h_rne, h_rat_a⟩
    (fun h => h_rep.trans h) (fun h => h_adv.trans h) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hrm => (hrm_iff inc).mpr hrm) (fun hinv => ?_)
  rw [h_clk, h_rep, h_adv]
  exact
    { hinv with
      rx_shift_eq := by dsimp only [row2]; rw [hbuf_len]; exact hinv.rx_shift_eq
      pre_sync_clean := by dsimp only [row2]; rw [hbuf_rl]; exact hinv.pre_sync_clean
      slot_wf := by
        have hwf := hinv.slot_wf
        refine { hwf with
            recv_ring := by dsimp only [row2]; unfold RingWf; rw [hbuf_len, hbuf_st, hbuf_rl]; exact hwf.recv_ring
            recv_storage := by dsimp only [row2]; rw [hbuf_len]; exact hwf.recv_storage
            early_runs := by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact hwf.early_runs
            listener := fun hl => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hl
                exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩
            connected := fun hf => by
                have c28 := (hwf.connected hf).window_storage
                obtain ⟨inc, hlast, hrm, hpos⟩ := (hwf.connected hf).matched
                exact { (hwf.connected hf) with
                    window_storage := by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact c28
                    matched := ⟨inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩ } }
      reopen_saved_sync := fun inc ha => by
        dsimp only [row2]; rw [hbuf_len]
        exact hinv.reopen_saved_sync inc ((hact_iff inc).mp ha)
      rto_floor := fun inc ha => hinv.rto_floor inc ((hact_iff inc).mp ha)
      persist_floor := fun inc ha => hinv.persist_floor inc ((hact_iff inc).mp ha)
      persist_at_una := fun inc ha => hinv.persist_at_una inc ((hact_iff inc).mp ha)
      time_wait_exact := fun inc ha => hinv.time_wait_exact inc ((hact_iff inc).mp ha)
      owed_conn_replies := fun inc ha => hinv.owed_conn_replies inc ((hact_iff inc).mp ha)
      active_open_syn_due := fun inc ha => hinv.active_open_syn_due inc ((hact_iff inc).mp ha)
      ack_deadline_armed := fun inc idx rx ha => hinv.ack_deadline_armed inc idx rx ((hact_iff inc).mp ha)
      unacked_rto_armed := fun inc t0 ha => hinv.unacked_rto_armed inc t0 ((hact_iff inc).mp ha)
      unacked_retransmit_armed := fun inc ha => hinv.unacked_retransmit_armed inc ((hact_iff inc).mp ha)
      zwp_armed := fun inc b ha => hinv.zwp_armed inc b ((hact_iff inc).mp ha)
      fin_queued_progress := fun inc ha => hinv.fin_queued_progress inc ((hact_iff inc).mp ha)
      fin_queued_ready := fun inc ha => hinv.fin_queued_ready inc ((hact_iff inc).mp ha)
      unsent_progress := fun inc ha => hinv.unsent_progress inc ((hact_iff inc).mp ha)
      pending_report_pullable := fun inc ha => hinv.pending_report_pullable inc ((hact_iff inc).mp ha) }

/-! ## Ignored SYN (`syn_ignored = ok true`) and closed-port untaken / reset arrivals -/

private theorem be32_layer_spec (bytes : Slice U8) (at' : Usize) (hlt : at'.val + 4 ≤ bytes.val.length) :
    ∃ w : U32, be32 bytes at' = ok w ∧
      w.val =
        (bytes.val[at'.val]'(by omega)).val * 16777216 +
        (bytes.val[at'.val + 1]'(by omega)).val * 65536 +
        (bytes.val[at'.val + 2]'(by omega)).val * 256 +
        (bytes.val[at'.val + 3]'(by omega)).val := by
  have heq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
  rw [heq]
  have hlt' : at'.val + 4 ≤ bytes.length := hlt
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
  refine ⟨w, hw, ?_⟩
  have hget : ∀ (k : Nat) (hk : k < bytes.val.length), (bytes.val[k]!).val = (bytes.val[k]'hk).val :=
    fun k hk => by rw [getElem!_pos bytes.val k hk]
  rw [hwv, hget at'.val (by omega), hget (at'.val + 1) (by omega),
    hget (at'.val + 2) (by omega), hget (at'.val + 3) (by omega)]
  omega

private theorem take_falls_to_general_of_syn (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (hsyn : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0) :
    ∃ eff, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      Tcp.take mem s net bytes syns now =
        Tcp.take_general mem { s with clock := eff } net bytes syns false eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  refine ⟨eff, hclk, ?_⟩
  unfold Tcp.take
  rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hblen : 20 ≤ bytes.val.length := by
      have : (Slice.len bytes).val ≥ 20 := by scalar_tac
      simpa [Slice.len_val] using this
    obtain ⟨w0, hw0, _⟩ := be32_layer_spec bytes 0#usize (by change 0 + 4 ≤ bytes.val.length; omega)
    obtain ⟨seqw, hseqw, _⟩ := be32_layer_spec bytes 4#usize (by change 4 + 4 ≤ bytes.val.length; omega)
    obtain ⟨ackw, hackw, _⟩ := be32_layer_spec bytes 8#usize (by change 8 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w3, hw3, hw3v⟩ := be32_layer_spec bytes 12#usize (by change 12 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w4, hw4, _⟩ := be32_layer_spec bytes 16#usize (by change 16 + 4 ≤ bytes.val.length; omega)
    rw [hw0, bind_ok]
    obtain ⟨i1, hi1, -, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    rw [hi1, bind_ok]; simp only [lift, bind_ok]
    rw [hseqw, bind_ok, hackw, bind_ok, hw3, bind_ok]
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    rw [hi3, bind_ok]
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    rw [hi4, bind_ok, hw4, bind_ok]
    have hdo_le : (UScalar.cast .Usize i3).val ≤ 15 := by
      rw [UScalar.cast_val_eq]
      have : i3.val ≤ 15 := by
        rw [hi3v, Nat.shiftRight_eq_div_pow]
        have : w3.val < 2 ^ 32 := by scalar_tac
        have : (28#i32 : I32).toNat = 28 := rfl
        rw [this]; omega
      exact le_trans (Nat.mod_le _ _) this
    obtain ⟨hlen, hhlen, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize) (by
        have := usize_max_ge_40; scalar_tac))
    rw [hhlen, bind_ok]
    have hfl_syn : ((UScalar.cast .U8 (i4 &&& 255#u32)).val &&& 2) ≠ 0 := by
      have hb13 : (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := hsyn hblen
      have hb12 : (bytes.val[12]'(by omega)).val < 256 := by scalar_tac
      have hb13lt : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      have hb14 : (bytes.val[14]'(by omega)).val < 256 := by scalar_tac
      have hb15 : (bytes.val[15]'(by omega)).val < 256 := by scalar_tac
      have hi4_eq : i4.val = (bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val := by
        have hw3v' : w3.val =
            (bytes.val[12]'(by omega)).val * 16777216 +
            (bytes.val[13]'(by omega)).val * 65536 +
            (bytes.val[14]'(by omega)).val * 256 +
            (bytes.val[15]'(by omega)).val := hw3v
        rw [hi4v, Nat.shiftRight_eq_div_pow]
        have h16 : (16#i32 : I32).toNat = 16 := rfl
        rw [h16, hw3v']; omega
      have hcast_eq : (UScalar.cast .U8 (i4 &&& 255#u32)).val = (bytes.val[13]'(by omega)).val := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have h255 : (255#u32 : U32).val = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, hi4_eq]
        have hmod : ((bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val) % 256 =
            (bytes.val[13]'(by omega)).val := by omega
        have h256 : 2 ^ 8 = 256 := rfl
        rw [h256, hmod]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      rwa [hcast_eq]
    have hmask :
        ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) |||
          arrive.CWR) ||| arrive.ACK) = 247#u8 := by
      apply UScalar.eq_of_val_eq
      simp [arrive.SYN, arrive.RST, arrive.FIN, arrive.URG, arrive.ECE, arrive.CWR, arrive.ACK]
    rw [hmask]
    have hne : ((UScalar.cast .U8 (i4 &&& 255#u32)) &&& 247#u8) ≠ arrive.ACK := by
      intro heq
      have hbit := congrArg (fun x : U8 => x.val.testBit 1) heq
      simp only [UScalar.val_and, Nat.testBit_and, arrive.ACK] at hbit
      have h247 : (247#u8 : U8).val.testBit 1 = true := by decide
      have h16 : (16#u8 : U8).val.testBit 1 = false := by decide
      rw [h247, Bool.and_true, h16] at hbit
      apply hfl_syn
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k = 1
      · subst hk; rw [hbit]; rfl
      · have : (2 : Nat).testBit k = false := by
          cases k with
          | zero => decide
          | succ k' =>
            cases k' with
            | zero => exact False.elim (hk rfl)
            | succ k'' =>
              exact Nat.testBit_lt_two_pow (by
                calc 2 < 2 ^ 2 := by decide
                _ ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by omega) (by omega))
        simp [this]
    simp [hne]
  · simp only [h20, ↓reduceIte]

/-- `arrive_transport_ignored` at a named witness `cs`: advances only the host clock,
keeping all rows and the witness `cs`. -/
theorem arrive_transport_ignored_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblOver mem config key (RowsKeptAt mem laws config key s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hclk_idem : Tcp.step_clock mem s1 eff = ok (eff, s1) := TcpLayerStepClock.step_clock_of_le mem s1 eff (TcpLayerStepClock.callTime_le eff)
  have hrec := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by rw [hseg_hdr, gfl]
  have hsyn_bit : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn = true := by
    unfold syn_ignored at hign; rw [TcpLayerHost.has_syn, bind_ok] at hign
    cases hs : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn with
    | true => rfl
    | false => simp [hs] at hign
  have hsyn_bytes : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := by
    intro h20
    have hph : TcpProtoSpec.parseHeader (tcpOcts bytes.val) = seg.header := hrec_raw.2.2.2.2.2.1.symm
    have hfl_eq : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat decoded.fields.flags.val := by rw [hph, hseg_hdr]
    have h13 : (tcpOcts bytes.val).getD 13 0 = UInt8.ofNat (bytes.val[13]'(by omega)).val := by
      have hlt : 13 < (tcpOcts bytes.val).length := by simp [tcpOcts]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; simp [tcpOcts]
    have hfl_b13 : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat (bytes.val[13]'(by omega)).val := by
      unfold TcpProtoSpec.parseHeader TcpProtoSpec.byteAt; dsimp only; rw [h13]
      have hlt256 : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      simp [UInt8.toNat_ofNat_of_lt' hlt256]
    have hsyn13 : (TcpProtoSpec.Flags.ofNat (bytes.val[13]'(by omega)).val).syn = true := by
      rw [← hfl_b13, hfl_eq]; exact hsyn_bit
    simp only [TcpProtoSpec.Flags.ofNat] at hsyn13
    intro hzero
    have hb1 : ((bytes.val[13]'(by omega)).val &&& 2).testBit 1 = false := by rw [hzero]; rfl
    rw [Nat.testBit_and] at hb1
    have h2b : (2 : Nat).testBit 1 = true := by decide
    rw [h2b, Bool.and_true] at hb1
    rw [hb1] at hsyn13; cases hsyn13
  have htg_s : Tcp.take_general mem s net bytes syns ce now = ok (.Ignored, s1) := by
    unfold Tcp.take_general; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only; rw [hsg, bind_ok, gfl, hign, bind_ok]; rfl
  have htg_s1 : Tcp.take_general mem s1 net bytes syns false eff = ok (.Ignored, s1) := by
    unfold Tcp.take_general; rw [hclk_idem, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only; rw [hsg, bind_ok, gfl, hign, bind_ok]; rfl
  have htake_ok :
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Ignored, s1) := by
    cases ce with
    | true => simp only [↓reduceIte, Tcp.take_with_ce]; exact htg_s
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨eff', hclk', hfall⟩ := take_falls_to_general_of_syn s net bytes syns now hsyn_bytes
      rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk'.symm)
      rw [hfall]; exact htg_s1
  have harr := htake_arr .Ignored s1 htake_ok
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg hseg_flags
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'.symm
  rw [gfl, hign] at hign_rfc
  have hSource : (netOf net).localAddress = tcpToAddr srcA := by
    have hPair := hnet_pair 0 0
    cases hs : tcpToAddr srcA <;> cases hd : tcpToAddr dstA <;>
      simp [HostForm.network, hs, hd] at hPair
    all_goals
      have hAddr := congrArg (fun n : TcpProtoSpec.Network => (netSwap n).localAddress) hPair
      cases net <;> exact hAddr.symm
  have hdisc_true : TcpProtoSpec.discardsSyn arr.arrival = true := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = true := by
      cases net <;> exact (ok_inj hign_rfc).symm
    unfold TcpProtoSpec.discardsSyn at h1 ⊢
    simpa [HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq, hSource] using h1
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let he : HostEv Msg := .ignored t arr
  obtain ⟨hRel', hAt, hOT, hwit⟩ := step_host_non_conn_event_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done) now eff he hRel heff hhost_le
    (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ _ _ => ⟨hloc_eq, hacc, by simp [TcpProtoSpec.Lookup.Dispatch, Lookup.discardsIngress, hdisc_true]⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer]) hreads hrows hnb hdue
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨[.host he], ⟨hRel', rfl, hwit⟩, hAt, hOT,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem arrive_transport_ignored_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsKept
    (arrive_transport_ignored_with now proto dg srcA dstA net bytes syns ce segIn decoded seg hRel
      hhost_le hdec hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hbcast_eq hsrcv_eq hnet_pair
      hbelow_eq htake_arr hreads hrows hnb hdue)

theorem arrive_transport_ignored_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_ignored_records now proto dg srcA dstA net bytes syns ce segIn decoded seg
      H.toRel hhost_le hdec hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hbcast_eq hsrcv_eq
      hnet_pair hbelow_eq htake_arr reads rows notBefore due

/-- Closed-port untaken arrival (`s.owed_len = cap`) at a named witness `cs`. -/
theorem arrive_closed_port_untaken_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsSame
    (arrive_transport_untaken_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      hRel hprep hnet_of hdec hign hfull hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
      hreads hrows hnb hdue)

theorem arrive_closed_port_untaken_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_rowsSame H fun _ =>
    arrive_transport_untaken_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      H.toRel hprep hnet_of hdec hign hfull hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

/-- `arrive_transport_closed` at a named witness `cs`: unmatched port with room in the
reply queue (`s.owed_len.val < cap`). The take on `s` itself reaches `.Closed` at `next`,
whose row table reads as that of `s` at the witness `cs` (`RowsSameAt`). It names the take,
not the public arrival, so it also serves a take on a host reached by an earlier step
(the due TIME-WAIT continuation). -/
theorem arrive_transport_closed_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes key
    ∃ next events,
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Closed, next) ∧
      RowsSameAt mem laws config key s cs next (l ++ events)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases ok_inj hf) hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_data_len : sg.text.val = seg.data.length := by
    have hp := hrec_raw.2.2.2.2.2.2.1
    rw [hp, gtxt, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader] at hph
    rw [List.length_drop, hph]; simp only [tcpOcts, List.length_map, Slice.length]
  have hseg_txt_lt : sg.text.val < 4294967296 := by
    have hmax := hrec_raw.2.1
    have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map] at hmax
    rw [gtxt, Slice.len_val, Slice.length]; omega
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gfl])
      hseg_data_len hseg_txt_lt
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res with
    | none => exact hres
    | some j =>
      exfalso
      obtain ⟨rj, ⟨n2, hn2, hj_lt, hrj⟩, hm⟩ := hsome j rfl
      rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      have hno := hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩
      rcases hm with hc | ⟨hl, -⟩
      · exact hno.1 hc
      · exact hno.2 hl
  have howed_len_ne : s0.owed_len ≠ Slice.len ((owedLaw laws).view s0.owed) := by
    intro heq; have hv := congrArg UScalar.val heq
    rw [Slice.len_val, hol0, ho0] at hv; omega
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
      hs2_st, hs2_cap, hs2_none, hs2_some⟩ :=
    owe_with_ts_spec laws s0
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
      (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
      (by rw [ho0, hol0]; exact hlt_cap)
      ends rep 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
  have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Closed, s2) := by
    rw [htk_eq]
    unfold Tcp.take_general
    rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only
    have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
    rw [hsg, bind_ok, hign_sg, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_ok_congr (a := (sg.stamps, seg_ts_present, seg_ts_ecr))
    · cases hs : sg.stamps with
      | none => simp [seg_ts_present, seg_ts_ecr, hs]
      | some p => rcases p with ⟨v, e⟩; simp [seg_ts_present, seg_ts_ecr, hs]
    · simp only [uncurry_apply_pair]
      rw [hfind0, bind_ok]; dsimp only
      rw [(owedLaw laws).as_ref, bind_ok]
      simp only [howed_len_ne, ↓reduceIte]
      rw [hends, bind_ok]
      have hsg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
      rw [hsg_eta, hrep, bind_ok, howe, bind_ok]
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  have hno_match : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs0 →
      RowsInv mem laws config key s cs0 l →
      arr.pair ∉ (held cs0 (toHostLog l)).tcbs ∧
      ∀ w ∈ (held cs0 (toHostLog l)).listening, ¬ w.takes arr.pair := by
    intro cs0 hreads0 hrows0
    obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    constructor
    · intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    · intro w hw htk
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads0 hrows0 w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk⟩)
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hcnt2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by rw [hs2_rows]; exact hcnt0
  have hrow2 : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j => by
    rw [hs2_rows]; exact hrow0_eq j
  cases hrst : seg.header.flags.rst with
  | true =>
    have hrep_none : rep = .None := hrf_rst hrst
    subst hrep_none
    obtain ⟨hs2_len, hs2_view⟩ := hs2_none rfl
    let he : HostEv Msg := .closed t arr none
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
      simp [TcpProtoSpec.ClosedOk, HostForm.Arriving.arrival, arr, hrst]
    obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_host_non_conn_with_rec_with
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hnt, hnl⟩ := hno_match cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, trivial, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
      hreads hrows hnb hdue
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := tcpTopRel_of_owed_view_eq_with (s := s1)
      (by rw [hs2_view, ho0]) (hs2_st.trans hos0) (hs2_len.trans hol0)
      (hs2_key.trans hk0) (hs2_turn.trans ht0) (hs2_rep.trans hrep0) (hs2_adv.trans hadv0)
      (hs2_dm.trans hdm0) (hs2_da.trans hda0)
      hs2_clk hcnt2 hrow2 hRel1 hrows1 hnb1 hdue1
    exact ⟨s2, [.host he], htake_ok,
      ⟨hRel2, hcnt2, hrow2, hreads1, hrows2, hnb2, hdue2⟩, hAt, hOT⟩
  | false =>
    have hrep_ne : rep ≠ .None := by
      cases ha : seg.header.flags.ack with
      | true => rw [hrf_ack hrst ha]; simp
      | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
    obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ := hs2_some hrep_ne
    have hitem_pair : endsToPair item.ends = arr.pair := by
      rw [hitem_ends, hpair_eq]
      cases srcA with
      | V4 a =>
        cases dstA with
        | V4 b =>
          simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
        | V6 _ => simp [network_of] at hnet_of
      | V6 a =>
        cases dstA with
        | V4 _ => simp [network_of] at hnet_of
        | V6 b =>
          simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
    have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
      rw [hpair_eq]; exact hnet_pair _ _
    obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
      build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
    have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
      rstFormOk_of_reset_for sg seg rep item r_seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gack])
        (by rw [hseg_hdr, gfl]) hseg_data_len hseg_txt_lt hrst hrep
        (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl
    let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
    have heq2 : TcpRowsEquiv mem s2 s2_base :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt2, hrow2⟩
    let ev : CallsEv Msg := .closedOwe t arr r_seg bs
    let he : HostEv Msg := .closed t arr (some (r_seg, bs))
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
      rw [TcpProtoSpec.ClosedOk, hdisc_false, notGroup]
      simp only [HostForm.Arriving.arrival, arr, hrst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r_seg, rfl, hrst_ok⟩
    obtain ⟨hRel_base, hAt, hOT, hreads1, hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
      (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff ev he arr r_seg bs item hRel heff
      rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ hc => by simp [ev] at hc)
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hnt, hnl⟩ := hno_match cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, hrep_ok, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
      (by simp [ev, CallsEv.above, tookAbove, answer])
      (by simp [ev, CallsEv.up, ups, answer])
      (by simp [ev, CallsEv.down, downs, answer])
      rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
      (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
      (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
      (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
      (fun k hk => by
        have h1 := hs2_old k (by rw [hol0]; exact hk)
        rwa [ho0, hos0] at h1)
      (by rwa [ho0, hos0, hol0] at hs2_new)
      hmatch hreads hrows hnb hdue
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := tcpTopRel_of_rowsEquiv_with heq2 hRel_base hrows_base hnb_base hdue_base
    exact ⟨s2, [ev], htake_ok,
      ⟨hRel2, hcnt2, hrow2, hreads1, hrows2, hnb2, hdue2⟩, hAt, hOT⟩

theorem arrive_transport_closed_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨next, events, took, same, atTime, onTime⟩ :=
    arrive_transport_closed_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      hRel hnet_of hdec hsyns hign hfind hlt_cap hrec_raw hseg_hdr hbytes_eq hloc_eq hnot_broadcast
      hbcast_eq hsrcv_eq hnet_pair hbelow_eq hreads hrows hnb hdue
  exact arriveOblRecords_of_rowsSame ⟨.Done, next, htake_arr _ _ took, trivial,
    Or.inl ⟨events, same, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem arrive_transport_closed_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_closed_records now proto dg srcA dstA net bytes syns ce segIn decoded seg
      H.toRel hnet_of hdec hsyns hign hfind hlt_cap hrec_raw hseg_hdr hbytes_eq hloc_eq
      hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr reads rows notBefore due

/-- `observe_closed_port_reset` at a named witness `cs`: the reset recorded at the unmatched
port keeps the row table of `s` and the witness `cs` (`RowsSameAt`). It reads the event and
its check from `observe_closed_port_reset`'s last conjunct. -/
theorem observe_closed_port_reset_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {owed : Ow} (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : TcpProtoSpec.Segment}
    {input : TcpProtoSpec.SegmentIn}
    (related : TcpTopRel mem laws config key s l h)
    (atClock : s.clock = clock) (view : (owedLaw laws).view owed = (owedLaw laws).view s.owed)
    (networkEq : network_of src dst = ok (some net))
    (selected : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (sourcePort : seg.header.srcPort = UInt16.ofNat decoded.fields.source_port.val)
    (destinationPort : seg.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val)
    (reset : seg.header.flags.rst = true)
    (inputBytes : input.bytes = tcpOcts bytes.val) (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (networkPair : ∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
      some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes key
    ∃ es, RowsSameAt mem laws config key s cs { s with owed := owed } (l ++ es)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val := by
  obtain ⟨es, rel', atTime, onTime, events, evOk⟩ :=
    observe_closed_port_reset clock proto dg related atClock view networkEq selected wire
      sourcePort destinationPort reset inputBytes inputLocal unicast networkPair below
  let he : HostEv Msg := .closed ((tcpHostForm config.receive_bytes key).clock l clock)
    ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩ none
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨reads', rows1, nb1, due1⟩ := witness_of_non_conn_ev clock clock (.host he) he related
    effective rfl (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    (fun _ _ _ bad => by unfold he at bad; cases bad) hreads hrows hnb hdue (evOk cs hreads hrows)
  obtain ⟨rows2, nb2, due2⟩ := witness_of_rows_clock_rep (s0 := { s with owed := owed })
    (s := { s with clock := clock }) rfl atClock rfl (fun _ => rfl) rows1 nb1 due1
  subst events
  exact ⟨[.host he], ⟨rel', rfl, fun _ => rfl, reads', rows2, nb2, due2⟩, atTime, onTime⟩

/-! ## `LISTEN` unmatched / non-SYN / full-queue / rejected zero-MSS SYN arrivals -/

/-- `replace_listen_row_now_rel` at a named witness `cs`. -/
theorem replace_listen_row_now_with {s s_a s_b : Tcp M Bf Rn Rw Ow}
    {l' : List (CallsEv Msg)} {h' : List LayerEv} {cs : Nat → List (Inc Msg)}
    (at_ : Usize) (eff : U64) (row : conn.Conn Bf Rn)
    (hlis : row.state = .Listen)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start)
    (h_ol : s_a.owed_len = s_b.owed_len) (h_k : s_a.key = s_b.key)
    (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_ca : s_a.clock = eff) (h_cb : s_b.clock = eff)
    (h_cnta : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (h_cntb : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows at_ =
      ok (some { row with now := eff }))
    (hslot_b : SlotSome mem s_b at_ row)
    (hR : TcpTopRel mem laws config key s_b l' h')
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs)
    (hrows : RowsInv mem laws config key s_b cs l')
    (hnb : NotBeforeInv mem laws s_b cs l') (hdue : DueInv mem laws s_b cs l') :
    TcpTopRel mem laws config key s_a l' h' ∧ RowsInv mem laws config key s_a cs l' ∧
      NotBeforeInv mem laws s_a cs l' ∧ DueInv mem laws s_a cs l' := by
  let row2 : conn.Conn Bf Rn := { row with now := eff }
  have noPair : ¬ HasFourTuple row2.state := by change ¬ HasFourTuple row.state; rw [hlis]; exact id
  have hrm_iff : ∀ inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := fun inc =>
    ⟨fun hrm =>
      { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => False.elim (noPair hf) },
     fun hrm =>
      { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => False.elim (noPair hf) }⟩
  have hact_iff : ∀ inc,
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row2 inc ↔
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row inc := fun inc =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mp h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mpr h3⟩⟩
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hR hreads hrows hnb hdue hslot_b
    ⟨h_ca.trans h_cb.symm, h_o, h_os, h_ol, h_k, h_t, h_dm, h_da, h_cnta.trans h_cntb.symm, h_rne, h_rat_a⟩
    (fun h => h_rep.trans h) (fun h => h_adv.trans h) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hrm => (hrm_iff inc).mpr hrm) (fun hinv => ?_)
  rw [h_ca, h_rep, h_adv]
  have hnow_le : row.now.val ≤ eff.val := by
    have := hinv.row_now_le; rwa [h_cb] at this
  exact
    { hinv with
      row_now_le := Nat.le_refl _
      row_ecn_hold_clock := hinv.row_ecn_hold_clock.of_frame rfl id rfl (by rw [h_cb])
      row_fresh_isn := hinv.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (by rw [h_cb])
      slot_wf := by
        have hwf := hinv.slot_wf
        refine { hwf with
            closed := (fun hc => False.elim (conn.State.noConfusion (hlis.symm.trans hc)))
            listener := (fun _ => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
                exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩)
            connected := fun hf => False.elim (noPair hf) }
      reopen_saved_sync := fun inc ha hftw => by
        have h0 := hinv.reopen_saved_sync inc ((hact_iff inc).mp ha) hftw
        rw [hlis] at h0; cases h0.1
      rto_floor := fun inc ha hne => by
        obtain ⟨t_arm, ht1, ht2⟩ := hinv.rto_floor inc ((hact_iff inc).mp ha) hne
        exact ⟨t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      persist_floor := fun inc ha hne => by
        obtain ⟨t_arm, ht1, ht2⟩ := hinv.persist_floor inc ((hact_iff inc).mp ha) hne
        exact ⟨t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      persist_at_una := fun inc ha => by
        have hp := hinv.persist_at_una inc ((hact_iff inc).mp ha)
        rwa [h_cb] at hp
      time_wait_exact := fun _ _ htw => by change row.state = .TimeWait at htw; rw [hlis] at htw; cases htw
      idle_positive_and_eligible := fun hne => by
        obtain ⟨helig, t_arm, ht1, ht2⟩ := hinv.idle_positive_and_eligible hne
        exact ⟨helig, t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      idle_deadlines_exact := ⟨hinv.idle_deadlines_exact.1, hinv.idle_deadlines_exact.2.1,
        hinv.idle_deadlines_exact.2.2.1, hinv.idle_deadlines_exact.2.2.2.1,
        KaOwedDue.frame hinv.idle_deadlines_exact.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl hnow_le⟩
      owed_conn_replies := fun inc ha => hinv.owed_conn_replies inc ((hact_iff inc).mp ha)
      active_open_syn_due := fun _ _ hss => by change row.state = .SynSent at hss; rw [hlis] at hss; cases hss
      ack_deadline_armed := fun inc idx rx ha => by
        have h := hinv.ack_deadline_armed inc idx rx ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      unacked_rto_armed := fun inc t0 ha => by
        have h := hinv.unacked_rto_armed inc t0 ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      unacked_retransmit_armed := fun inc ha => by
        have h := hinv.unacked_retransmit_armed inc ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      zwp_armed := fun inc b ha => by
        have h := hinv.zwp_armed inc b ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      fin_queued_progress := fun inc ha => by
        have h := hinv.fin_queued_progress inc ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      fin_queued_ready := fun inc ha => hinv.fin_queued_ready inc ((hact_iff inc).mp ha)
      unsent_progress := fun _ _ hft => False.elim (noPair hft)
      pending_report_pullable := fun inc ha => hinv.pending_report_pullable inc ((hact_iff inc).mp ha) }

/-- `observe_listener_ignored_segment` at a named witness `cs`: the listener that ignores
the segment keeps the witness `cs`, and its row only moves its clock, so the records step
keeps every record (`recordsInv_gone` at the listener's slot, which has no four-tuple). It
reads the event, the relation before the row write and the event's check from
`observe_listener_ignored_segment`'s last conjunct. -/
theorem observe_listener_ignored_segment_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {arr : HostForm.Arriving}
    (related : TcpTopRel mem laws config key s l h)
    (atClock : s.clock = clock)
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (mutate : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows index = ok (some row, back))
    (networkEq : network_of src dst = ok (some net))
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some index))
    (pair : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (localAddress : arr.s.ip.localAddress = arr.destination)
    (accepted : arr.Accepted)
    (eligible : (discardsBroadcast arr.arrival || discardsSyn arr.arrival) = false)
    (ignored : ∀ offer, TcpProtoSpec.ListenOk offer arr.arrival .ignore)
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment arr.source arr.destination arr.s))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes key
    let final := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed }
    ∃ es, TcpTopRel mem laws config key final (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val ∧
      RecordsStep mem laws config key s cs final (l ++ es) := by
  obtain ⟨es, rel', atTime, onTime, events, mid, evOk⟩ :=
    observe_listener_ignored_segment clock proto dg related atClock selected listens mutate
      networkEq find pair localAddress accepted eligible ignored below
  let he : HostEv Msg := .listen ((tcpHostForm config.receive_bytes key).clock l clock)
    (slotRecordId index row) arr none
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨reads1, rows1, nb1, due1⟩ := witness_of_non_conn_ev clock clock (.host he) he related
    effective rfl (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    (fun _ _ _ bad => by unfold he at bad; cases bad) hreads hrows hnb hdue (evOk cs hreads hrows)
  obtain ⟨rows2, nb2, due2⟩ := witness_of_rows_clock_rep (s0 := s) (s := { s with clock := clock })
    rfl atClock rfl (fun _ => rfl) rows1 nb1 due1
  subst events
  have reports : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hostReports : s.reports_owed
    · rw [related.host_queue.reports_owed_sound hostReports index row selected]
      rfl
    · exact Bool.or_true _
  obtain ⟨sameCount, rowsRead⟩ := laws.rows.2.1 s.rows index row back mutate { row with now := clock }
  have other : ∀ j, j ≠ index → mem.fictionet_corelayerRowsSelf_RowsConnInst.row
      (back (some { row with now := clock })) j = mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
    fun j ne => by rw [rowsRead j, ite_eq_right ne]
  have atRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some { row with now := clock })) index =
      ok (some { row with now := clock }) := by
    rw [rowsRead index, ite_eq_left rfl]
  obtain ⟨-, rows3, nb3, due3⟩ := replace_listen_row_now_with (s := s) (s_b := s)
    (s_a := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed })
    index clock row listens rfl rfl rfl rfl rfl reports rfl rfl rfl atClock atClock sameCount rfl
    other atRow selected mid reads1 rows2 nb2 due2
  refine ⟨[.host he], rel', atTime, onTime, cs, reads1, rows3, nb3, due3, fun hold => ?_⟩
  exact recordsInv_gone hold sameCount other selected atRow
    (by change ¬ HasFourTuple row.state; rw [listens]; exact id) (fun _ _ => rfl)

/-- `arrive_listen_reset_full` at a named witness `cs`. -/
theorem arrive_listen_reset_full_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hrst : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblOver mem config key (RowBumpAt mem laws config key s cs) s l h now
      (.Upward (.Transport proto dg)) :=
  arrive_listen_reset_full_of_guard_with now proto dg srcA dstA net bytes syns ce segIn decoded
    at_ row hRel hprep hnet_of hdec hign hfind hslot hlis hfull hbytes_eq hbelow_eq
    (Or.inl ⟨hrst, hack⟩)
    htake_arr hreads hrows hnb hdue

theorem arrive_listen_reset_full_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hrst : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowBump
    (arrive_listen_reset_full_with now proto dg srcA dstA net bytes syns ce segIn decoded
      at_ row hRel hprep hnet_of hdec hign hfind hslot hlis hfull hrst hack hbytes_eq hbelow_eq
      htake_arr hreads hrows hnb hdue)

theorem arrive_listen_reset_full_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hrst : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_rowBump H fun _ =>
    arrive_listen_reset_full_with now proto dg srcA dstA net bytes syns ce segIn decoded
      at_ row H.toRel hprep hnet_of hdec hign hfind hslot hlis hfull hrst hack hbytes_eq hbelow_eq
      htake_arr

/-- `replace_listener_after_zero_mss` at a named witness `cs`. -/
theorem replace_listener_after_zero_mss_with
    {host next : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key host log events)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs)
    (rows : RowsInv mem laws config key host cs log)
    (notBefore : NotBeforeInv mem laws host cs log) (due : DueInv mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener) (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem host next slot listener)
    (reports : next.reports_owed = host.reports_owed) (advice : next.advice_owed = host.advice_owed) :
    TcpTopRel mem laws config key next log events ∧ RowsInv mem laws config key next cs log ∧
      NotBeforeInv mem laws next cs log ∧ DueInv mem laws next cs log := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have slotFacts := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows notBefore due selected
  have newFacts := listener_slot_inv_after_zero_mss rows notBefore selected listening port clock
    accepts restore shape cold slotFacts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _, _, _, _, _, _, reset, report, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun; obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, actualRestore, layout, _, _, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  rw [restore] at actualRestore; obtain rfl := ok_inj actualRestore
  have state : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have newBound : listener.bound = row.bound := by rw [shape, layout]; exact bound
  have newPort : listener.ends.local_port = row.ends.local_port := by
    rw [shape, layout]; exact (congrArg conn.Ends.local_port endpoints).trans port
  have newReset : listener.reset = row.reset := by rw [shape, layout]; exact reset
  have newReports : listener.reports = row.reports := by rw [shape, layout]; exact report
  have newPending : rowPendingReports listener = rowPendingReports row := by
    unfold rowPendingReports; rw [newReports]
  have noTuple : ¬ HasFourTuple listener.state := by rw [state]; exact id
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_with_records
    (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [state]; intro h0; cases h0))
    rel reads rows notBefore due selected update (fun h => reports.trans h) (fun h => advice.trans h)
    newGen (fun h => (noTuple h).elim) (fun _ => newPort) newBound
    (state.trans listening.symm) newReset (congrArg conn.Reports.pending newReports)
    newPending (fun h => ?_) (fun inc matched => ?_) (fun _ => ?_)
  · change (listener.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at h
    rw [shape] at h; exact (h clear).elim
  · exact rowMatchesInc_listener_replacement matched listening state newBound newPort
      (by rw [shape, layout]; exact settings) (by rw [shape, layout]; exact opened)
      (by rw [shape, layout]; exact TcpLayerTopHandshakeListenSynTrace.accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (TcpLayerTopFrame.probeAt_listen_far matched.probe_at_sync listening))
  · simpa only [update.clock, reports, advice] using newFacts

/-- `arrive_transport_listener_zero_mss` at a named witness `cs`. -/
theorem arrive_transport_listener_zero_mss_records
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs)
    (hrows : RowsInv mem laws config key host cs log)
    (hnb : NotBeforeInv mem laws host cs log) (hdue : DueInv mem laws host cs log) :
    TakenOver mem config key
      (fun s' l' h' => TcpTopRel mem laws config key s' l' h' ∧
        RecordsStep mem laws config key host cs s' l')
      host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨seg, rawReceive, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact rawReceive
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have acceptedWire : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept seg)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ wire⟩
  have decodedFlags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  obtain ⟨actualSyns, synsRun, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg decodedFlags
  have syEq := ok_inj (synsRun.symm.trans synsRead)
  subst actualSyns
  rw [admit] at guard
  have admitted : discardsSyn incoming.arrival = false := by
    have native : discardsSyn
        ({ segment := seg
           broadcastDestination := dg.directed_broadcast ||
             (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := !dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guard).symm
    rw [netOf_source_of_network network] at native
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using native
  have notGroup : discardsBroadcast incoming.arrival = false := unicast
  obtain ⟨eff, start, clocked, back, sg, ends, present, echo, effVal, equiv, tick,
    rowMut, takeEq, segRead, endsRead, _, clockedReports, clockedAdvice, take⟩ :=
    take_listen_room now net bytes sy ce decoded slot row rel decode admit find selected listen room
  obtain ⟨sequence, acknowledgment, flags, _, _, text, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg segRead
  have sequenceWire : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [header, sequence]
  have ackWire : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [header, acknowledgment]
  have flagsWire : seg.header.flags = Flags.ofNat sg.flags.val := by rw [header, flags]
  have textWire : sg.text.val = seg.data.length := by
    rw [wire.2.2.2.2.2.2.1, text, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]
    simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : sg.text.val < 4294967296 := by
    have longest := wire.2.1
    have h : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map] at longest
    rw [text, Slice.len_val, Slice.length]; omega
  obtain ⟨checkedEnds, endsRun, endsLocal, endsRemote, endsNet⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have endsEq := ok_inj (endsRun.symm.trans endsRead)
  subst checkedEnds
  obtain ⟨wake, inc, latest, matched, _⟩ :=
    (hrows.slot_wf slot row selected).listener listen
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listen).2.1
    unfold listening at logListens
    simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively; rw [logListens.1.1.1]; rfl
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with
    | Active => rw [mode] at native; cases native
    | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := hrows.reopen_saved_sync slot row inc
        ⟨selected, by rw [listen]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listen] at conflicting; cases conflicting.1
  obtain ⟨startOwed, startHead, startLen, startKey, startTurn, _, _, startReports, startAdvice,
    startMask, startDeferred, startClock, startCount, startRows⟩ := equiv
  have owed : clocked.owed = host.owed := tick.owed.trans startOwed
  have head : clocked.owed_start = host.owed_start := tick.owed_start.trans startHead
  have len : clocked.owed_len = host.owed_len := tick.owed_len.trans startLen
  have clock : clocked.clock = eff := tick.clock.trans startClock
  have clockedRoom : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length := by rwa [owed, len]
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  have noRst : seg.header.flags.rst = false := by rw [header]; exact rst
  have noAck : seg.header.flags.ack = false := by rw [header]; exact ack
  have hasSyn : seg.header.flags.syn = true := by rw [header]; exact syn
  obtain ⟨next, listener, answerAck, item, taken, nextRows, hlis_next, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    accepted, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws start clocked net bytes sy ce eff eff decoded sg seg
      slot stepped back ends false present echo take endsRead clockedRoom
      (by rw [owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [owed, head]; exact rel.clock_inv.owed_start_lt)
      (Nat.le_refl _) wake listen rowOpen ordinary rejected stamps flagsWire sequenceWire textWire textBound
      noRst noAck hasSyn
  let writes : Tcp M Bf Rn Rw Ow :=
    { clocked with rows := back (some listener), reports_owed := listener.reports.pending || clocked.reports_owed }
  obtain ⟨queued, enqueueRun, _, nextKey, nextTurn, _, _, nextReports, nextAdvice, nextMask,
    nextDeferred, nextHead, nextCap, _, queuedMarks⟩ :=
    owe_with_ts_spec laws writes (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_pos)
      (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head];
          exact rel.clock_inv.owed_start_lt)
      clockedRoom ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have enqueue : Tcp.owe_with_ts mem writes ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo = ok next := enqueue
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨nextLen, oldItems, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, _⟩ :=
    queuedMarks (by intro h; cases h)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = incoming.pair := by
    rw [itemEnds, incomingPair]
    cases src with
    | V4 a =>
      cases dst with
      | V4 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net; simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
      | V6 _ => simp [network_of] at network
    | V6 a =>
      cases dst with
      | V4 _ => simp [network_of] at network
      | V6 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net; simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
  obtain ⟨reply, wireReply, encoded, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg incoming (netSwap (netOf net)) item
      (by rw [incomingPair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk seg reply :=
    rstFormOk_of_reset_for sg seg (.ResetAck answerAck) item reply sequenceWire ackWire flagsWire textWire
      textBound noRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  let form := tcpHostForm config.receive_bytes key
  let t := form.clock log now
  let ev : CallsEv Msg := .listenOwe t (slotRecordId slot row) incoming reply wireReply
  let he : HostEv Msg := .listen t (slotRecordId slot row) incoming (some (reply, wireReply))
  let base : Tcp M Bf Rn Rw Ow := { next with rows := host.rows }
  have nextClock := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans clock
  have reports : next.reports_owed = host.reports_owed := by
    rw [nextReports]
    change (listener.reports.pending || clocked.reports_owed) = host.reports_owed
    rw [sameReports]
    by_cases enabled : host.reports_owed = true
    · have pending : clocked.reports_owed = true := clockedReports.trans (startReports.trans enabled)
      simp [enabled, pending]
    · have disabled : host.reports_owed = false := Bool.eq_false_iff.mpr enabled
      have noReport : stepped.reports.pending = false :=
        rel.host_queue.reports_owed_sound disabled slot row selected
      have clockedDisabled : clocked.reports_owed = false := clockedReports.trans (startReports.trans disabled)
      simp [disabled, noReport, clockedDisabled]
  obtain ⟨baseRel, atTime, onTime, hreads', hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
    (s' := base) (xs := [.below (.Upward (.Transport proto dg))])
    now eff ev he incoming reply wireReply item rel effVal
    rfl (fun _ _ h => by simp [he] at h) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => by simp [ev] at h)
    (fun cs0 reads0 rows0 => by
      obtain ⟨listener0, routes, holds⟩ := dispatch cs0 incoming reads0 rows0 incomingPair admitted notGroup
      refine ⟨inputLocal, acceptedWire, encoded, listener0, routes, holds, ?_⟩
      exact listen_zero_mss_reply_ok row decoded incoming.arrival reply _
        rejected options (offer cs0 reads0 rows0) admitted notGroup hasSyn noRst exactReset)
    (fun _ _ _ h => by simp [he] at h)
    (by simp [ev, incoming, CallsEv.below, tookBelow, below])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
    rfl (nextKey.trans (tick.key_eq.trans startKey)) (nextTurn.trans (tick.turn.trans startTurn))
    reports (nextAdvice.trans (clockedAdvice.trans startAdvice))
    (nextMask.trans (tick.deferred_mask.trans startMask))
    (nextDeferred.trans (tick.deferred_at.trans startDeferred)) nextClock
    (nextHead.trans head) (nextCap.trans (congrArg (fun q => ((owedLaw laws).view q).length) owed))
    (by rw [show writes.owed_len = host.owed_len from len] at nextLen; exact nextLen) room
    (fun k hk => by
      have preserved := oldItems k (by rw [show writes.owed_len = host.owed_len from len]; exact hk)
      simpa only [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head] using preserved)
    (by simpa only [owed, head, len] using stored) itemMatches
    hreads hrows hnb hdue
  obtain ⟨count, rowReads⟩ := laws.rows.2.1 clocked.rows slot stepped back rowMut listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base next slot listener := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [nextRows]; exact count.trans (tick.count.trans startCount)
    · intro j different
      rw [nextRows, rowReads j, ite_eq_right different, tick.other j different]
      exact startRows j
    · rw [nextRows, rowReads slot, ite_eq_left rfl]
  obtain ⟨related, hrows_next, hnb_next, hdue_next⟩ := replace_listener_after_zero_mss_with baseRel
    hreads' hrows_base hnb_base hdue_base
    (show SlotSome mem base slot row from selected) listen (endsLocal.trans localPort) nextClock
    (by simpa only [stepped] using accepts) restore shape cold clear replaced rfl rfl
  refine ⟨next, [ev], finish (.Row slot) next (takeEq.trans taken),
    ⟨related, cs, hreads', hrows_next, hnb_next, hdue_next, fun hold => ?_⟩, atTime, onTime⟩
  exact recordsInv_gone hold replaced.count replaced.other selected replaced.at_row
    (by change ¬ HasFourTuple listener.incarnation.state; rw [hlis_next]; exact id)
    (fun _ _ => rfl)

theorem arrive_transport_listener_zero_mss_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    (arrive_transport_listener_zero_mss_records now proto dg src dst net bytes sy ce input decoded
      slot row H.toRel network decode admit find selected listen localPort room rejected synsRead
      inputBytes unicast broadcast sourceValid dispatch offer rst ack syn inputLocal pairNet below
      finish reads rows notBefore due).over

private theorem has_ok_flag (flags flag : U8) :
    ∃ b : Bool, arrive.has flags flag = ok b ∧
      (b = true ↔ (flags &&& flag) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& flag) = 0#u8) := by
  unfold arrive.has; simp only [lift, bind_ok]
  refine ⟨((flags &&& flag) != 0#u8), rfl, ?_, ?_⟩ <;> simp

private theorem flag_test_iff_bit (flags flag : U8) (k : Nat) (hfk : flag.val = 2 ^ k) (_hk : k < 8) :
    ((flags &&& flag) != 0#u8) = true ↔ flags.val.testBit k = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, hfk, UScalar.ofNatCore_val_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp_all
    · simp [hkj]
  · intro ht heq
    have hv := congrArg (fun x : U8 => x.val.testBit k) heq
    simp only [UScalar.val_and, hfk, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      UScalar.ofNatCore_val_eq, Nat.zero_testBit] at hv
    rw [ht] at hv; cases hv

/-- `arrive_transport_listen_non_syn` at a named witness `cs`: bumps only the listener row's
`now` to `eff`, preserving all records at `cs`. -/
theorem arrive_transport_listen_non_syn_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨ seg.header.flags.syn = false)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TakenOver mem config key (RowBumpAt mem laws config key s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hsj
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
    rw [hlis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel hnot_est hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem s s0 net _ _ hcnt0 hrow0_eq _ hfind
  have hwk_far : row.timers.wake = seq.FAR :=
    ((hrows.slot_wf at_ row hslot).listener hlis).1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    unfold seq.reached; rw [hwk_far]; simp
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row1
  have hcnt_b : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some row1)) =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows := hcnt_b2.trans hcnt_b1
  have hrow_b : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row1)) j =
      if j = at_ then ok (some row1) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j := fun j => by
    rw [hrow_b2 j]; by_cases hja : j = at_
    · simp [hja]
    · simp only [hja, ↓reduceIte]; dsimp only [s0_ticked]; rw [hrow_b1 j]; simp [hja]
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  let nm := slotRecordId at_ row
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have hdisp_listen : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs0 →
      RowsInv mem laws config key s cs0 l →
      Lookup.Dispatch (held cs0 (toHostLog l)) arr.pair arr.arrival (.listen w) ∧
      Holds cs0 (toHostLog l) nm (.listen w) := by
    intro cs0 hreads0 hrows0
    obtain ⟨n2, hn2, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n2 hn2 net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', ⟨_, _, _, hr'⟩, hm'⟩ := hsome at_ rfl
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    have hwtk : w.takes arr.pair := by
      rw [hpair_eq]
      exact ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
    have hnt : arr.pair ∉ (held cs0 (toHostLog l)).tcbs := by
      intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    have hw_mem : w ∈ (held cs0 (toHostLog l)).listening :=
      (mem_held_listening_iff hreads0 hrows0 w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    exact ⟨⟨Bool.or_eq_false_iff.mpr ⟨notGroup, hdisc_false⟩, hnt, hw_mem, hwtk⟩,
      congrArg Lookup.Records.listening (recordAt_listen hreads0 hrows0 hslot hlis)⟩
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have hadv_b : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
    cases ha_adv : row.retrans.negative_advice_owed with
    | false => rfl
    | true =>
      cases hao : s0.advice_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, hao]) at_ row hslot
        rw [ha_adv] at this; cases this
  have hnow_b : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s0 at_ eff row back hmut
      (by rw [hwk_far]; intro h0; exact Nat.lt_irrefl _ h0.2)
      (by rw [htw_at_far]; intro h0; cases h0.2)
      (by change row.state ≠ .Closed; rw [hlis]; intro h0; cases h0)]
    rw [hnow_b, hrep_b, hadv_b]
  have harr_row_listen1 : ∀ rep row',
      listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (rep, row') →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (rep, row') := by
    intro rep row' hl_ok
    unfold arrive_row_with
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_id, hr1_st]; dsimp only; rw [hends, bind_ok]; exact hl_ok
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hs0eta : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by rw [← hclk0_eq]
  have hclk0' : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by rw [hs0eta]; exact hclk0
  have hfind0' : Tcp.find_for mem { s0 with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) := by rw [hs0eta]; exact hfind0
  have htick_take' : Tcp.tick_row_for_take mem { s0 with clock := eff } at_ eff = ok (false, s0_ticked) := by
    rw [hs0eta]; exact htick_take
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg seg_ts_present seg_ts_ecr := by
    cases hs : sg.stamps with
    | none => exact Or.inl ⟨hs, by simp [seg_ts_present, hs], by simp [seg_ts_ecr, hs]⟩
    | some p => exact Or.inr ⟨p.2, by simp [seg_ts_ecr, hs], by simp [seg_ts_present, hs]⟩
  have hrep_row1 : (row1.reports.pending || s0_ticked.reports_owed) = s0.reports_owed := hrep_b
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff_bit sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff_bit sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff_bit sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hfinish_none : (seg.header.flags.rst = true ∨
      (seg.header.flags.rst = false ∧ seg.header.flags.ack = false ∧ seg.header.flags.syn = false)) →
      TakenOver mem config key (RowBumpAt mem laws config key s cs) s l h now
        (.Upward (.Transport proto dg)) := by
    intro hcase
    have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (.None, row1) := by
      have hspec := listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact hspec.1 (hrst_iff.mpr hr)
      · exact hspec.2.2.2
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this)
          (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this)
          (by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
    have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
      unfold Tcp.row_would_owe_reset
      have hrow_t : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rw [hrow_t, bind_ok]; dsimp only
      obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok_flag sg.flags arrive.RST
      rw [hbr, bind_ok]
      rcases hcase with hr | ⟨hr, ha, -⟩
      · have hbt : br = true := by
          cases br with
          | true => rfl
          | false => exact absurd (hrst_iff.mpr hr) (by simp [hbr_f.mp rfl])
        simp [hbt]
      · have hbf : br = false := by
          cases br with
          | false => rfl
          | true => have := hrst_iff.mp (by simp [hbr_t.mp rfl]); rw [hr] at this; cases this
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, row1, hlis]
        obtain ⟨ba, hba, hba_t, -⟩ := has_ok_flag sg.flags arrive.ACK
        rw [hba]
        cases ba with
        | false => rfl
        | true => exfalso; have := hack_iff.mp (by simp [hba_t.mp rfl]); rw [ha] at this; cases this
    have opening : Tcp.listen_syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss = ok false := by
      have selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem s0_ticked at_ row1 sg
        decoded.options.mss selected hlis]
      have flags : TcpProtoSpec.Flags.ofNat sg.flags.val = seg.header.flags := by rw [hseg_hdr, gfl]
      rw [flags]
      rcases hcase with rst | ⟨_, _, syn⟩
      · simp [rst]
      · simp [syn]
    let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
    have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
      rw [htk_eq]
      have hgo := (TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes syns ce
        eff eff decoded sg at_ s0_ticked row1 back2 ends false seg_ts_present seg_ts_ecr hclk0' hdec
        hsg hign_sg hmarks hfind0' htick_take' hmut2 hlis hends (fun _ => hrwor_false) (fun _ => opening)).2
        (fun h0 => by cases h0.2) .None row1 0#u8 none (harr_row_listen1 .None row1 hl_ok)
        ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
      rw [hgo.1 rfl, hrep_row1]
    have harr := htake_arr (.Row at_) s2 htake_ok
    let he : HostEv Msg := .listen t nm arr none
    have hlis_ok (offer : Bool) : TcpProtoSpec.ListenOk offer arr.arrival .ignore := by
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr ⟨hr, ha, hs⟩))
    obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_host_non_conn_with_rec_with
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hd, hh⟩ := hdisp_listen cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, trivial, w, hd, hh, hlis_ok _⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
      hreads hrows hnb hdue
    have hcnt2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt_b.trans hcnt0
    have hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j hne => by
      dsimp only [s2]; rw [hrow_b j]; simp [hne, hrow0_eq j]
    have hat2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some row1) := by
      dsimp only [s2]; rw [hrow_b at_]; simp
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := replace_listen_row_now_with (s := s) (s_a := s2) (s_b := s1)
      at_ eff row hlis ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
      hcnt2 rfl hother2 hat2 hslot hRel1 hreads1 hrows1 hnb1 hdue1
    exact ⟨s2, [.host he], harr,
      ⟨hRel2, hreads1, hrows2, hnb2, hdue2, hcnt2, at_, row, eff, hslot, hrow_now_le, hother2, hat2⟩,
      hAt, hOT⟩
  cases hrst : seg.header.flags.rst with
  | true => exact hfinish_none (Or.inl hrst)
  | false =>
    cases hack : seg.header.flags.ack with
    | false =>
      have hsyn : seg.header.flags.syn = false := by
        rcases hnon_syn with h1 | h1 | h1
        · rw [hrst] at h1; cases h1
        · rw [hack] at h1; cases h1
        · exact h1
      exact hfinish_none (Or.inr ⟨hrst, hack, hsyn⟩)
    | true =>
      have hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hnot_full ⟨hrst, hack⟩
      have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok (.Reset sg.ack, row1) :=
        (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff).2.1
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
          (hack_iff.mpr hack)
      have howed_len_ne : s0_ticked.owed_len ≠ Slice.len ((owedLaw laws).view s0_ticked.owed) := by
        intro heq; have hv := congrArg UScalar.val heq
        dsimp only [s0_ticked] at hv; rw [Slice.len_val, hol0, ho0] at hv; omega
      let s0_row : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
      obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
          hs2_st, hs2_cap, -, hs2_some⟩ :=
        owe_with_ts_spec laws s0_row
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
          (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap)
          ends (.Reset sg.ack) 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
      have hts0 : TcpLayerTopCloseSpec.resetTimestampValue row1 = 0#u32 := by
        unfold TcpLayerTopCloseSpec.resetTimestampValue
        rw [show row1.incarnation.state = .Listen from hlis]
      have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
      obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
        hs2_some (by simp)
      have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
          else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
        rw [htk_eq]
        have hgo := (TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes syns ce
          eff eff decoded sg at_ s0_ticked row1 back2 ends false seg_ts_present seg_ts_ecr hclk0' hdec
          hsg hign_sg hmarks hfind0' htick_take' hmut2 hlis hends
          (fun h0 => absurd h0 howed_len_ne) (fun h0 => absurd h0 howed_len_ne)).2
          (fun h0 => howed_len_ne h0.1) (.Reset sg.ack) row1 0#u8 none
          (harr_row_listen1 (.Reset sg.ack) row1 hl_ok)
          ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
        exact hgo.2 s2 (fun h0 => by cases h0) (by rw [hrep_row1, hts0]; exact howe)
      have harr := htake_arr (.Row at_) s2 htake_ok
      have hitem_pair : endsToPair item.ends = arr.pair := by
        rw [hitem_ends, hpair_eq]
        cases srcA with
        | V4 a =>
          cases dstA with
          | V4 b =>
            simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
          | V6 _ => simp [network_of] at hnet_of
        | V6 a =>
          cases dstA with
          | V4 _ => simp [network_of] at hnet_of
          | V6 b =>
            simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
      have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
        rw [hpair_eq]; exact hnet_pair _ _
      obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
        build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
      have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
        rstFormOk_of_listen_ack sg seg item r_seg (by rw [hseg_hdr, gack]) hack
          hitem_rep.1 hitem_rep.2.2 hsp hdp hsq hfl
      let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
      let ev : CallsEv Msg := .listenOwe t nm arr r_seg bs
      let he : HostEv Msg := .listen t nm arr (some (r_seg, bs))
      obtain ⟨hRel_base, hAt, hOT, hreads1, hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
        (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
        now eff ev he arr r_seg bs item hRel heff
        rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hc => by simp [ev] at hc)
        (fun cs0 hreads0 hrows0 => by
          obtain ⟨hd, hh⟩ := hdisp_listen cs0 hreads0 hrows0
          exact ⟨hloc_eq, hacc, hrep_ok, w, hd, hh, ⟨hdisc_false, notGroup, hrst, Or.inl hack, hrst_ok⟩⟩)
        (fun _ _ _ hc => by simp [he] at hc)
        (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
        (by simp [ev, CallsEv.above, tookAbove, answer])
        (by simp [ev, CallsEv.up, ups, answer])
        (by simp [ev, CallsEv.down, downs, answer])
        rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
        (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
        (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
        (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
        (fun k hk => by
          have h1 := hs2_old k (by rw [hol0]; exact hk)
          rwa [ho0, hos0] at h1)
        (by rwa [ho0, hos0, hol0] at hs2_new)
        hmatch hreads hrows hnb hdue
      have hcnt2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
        rw [hs2_rows]; exact hcnt_b.trans hcnt0
      have hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j hne => by
        rw [hs2_rows, hrow_b j]; simp [hne, hrow0_eq j]
      have hat2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some row1) := by
        rw [hs2_rows, hrow_b at_]; simp
      obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := replace_listen_row_now_with (s := s) (s_a := s2) (s_b := s2_base)
        at_ eff row hlis rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2_clk hs2_clk
        hcnt2 rfl hother2 hat2 hslot hRel_base hreads1 hrows_base hnb_base hdue_base
      exact ⟨s2, [ev], harr,
        ⟨hRel2, hreads1, hrows2, hnb2, hdue2, hcnt2, at_, row, eff, hslot, hrow_now_le, hother2, hat2⟩,
        hAt, hOT⟩

theorem arrive_transport_listen_non_syn_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨ seg.header.flags.syn = false)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowBump
    (arrive_transport_listen_non_syn_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      at_ row hRel hnet_of hdec hsyns hign hfind hslot hlis hnon_syn hnot_full hrec_raw hseg_hdr
      hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr hreads
      hrows hnb hdue).over

theorem arrive_transport_listen_non_syn_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨ seg.header.flags.syn = false)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_rowBump H fun _ reads rows notBefore due =>
    (arrive_transport_listen_non_syn_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      at_ row H.toRel hnet_of hdec hsyns hign hfind hslot hlis hnon_syn hnot_full hrec_raw hseg_hdr
      hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr
      reads rows notBefore due).over

/-- The listener selected in storage owns the RFC listening endpoint for this decoded pair. -/
theorem selected_listener_dispatch_arrive
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (slot : Usize) (row : conn.Conn Bf Rn)
    (network : network_of src dst = ok (some net))
    (find : Tcp.find_for mem host net sp dp = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs)
    (rows : RowsInv mem laws config key host cs log) :
    dp = row.ends.local_port ∧ ∀ incoming : HostForm.Arriving,
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat dp.val⟩, ⟨tcpToAddr src, UInt16.ofNat sp.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) := by
  obtain ⟨count, countRun, _⟩ := rows.count_ok
  obtain ⟨lookup, lookupRun, found, _⟩ := find_for_spec laws.rows host count countRun net sp dp
  rw [find] at lookupRun
  obtain rfl := ok_inj lookupRun
  obtain ⟨selectedRow, ⟨_, _, _, selectedRead⟩, matchResult⟩ := found slot rfl
  have ⟨_, _, _, rowRead⟩ := selected
  have selectedEq : selectedRow = row := Option.some.inj (ok_inj (selectedRead.symm.trans rowRead))
  subst selectedRow
  obtain ⟨listenerMatch, noConn⟩ : MatchesPeerListen row net dp ∧
      ∀ j other, SlotSome mem host j other → ¬ MatchesPeerConn other net sp dp := by
    rcases matchResult with conn | listener
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, state] at conn)
    · exact listener
  refine ⟨listenerMatch.2.1.symm, fun incoming pair admitted unicast => ?_⟩
  let listener : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have named : Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) :=
    congrArg Lookup.Records.listening (recordAt_listen reads rows selected state)
  refine ⟨listener, ⟨?_, ?_, ?_, ?_⟩, named⟩
  · simp only [Lookup.discardsIngress]
    exact Bool.or_eq_false_iff.mpr ⟨unicast, admitted⟩
  · intro heldPair
    obtain ⟨j, other, stored, hst, endpoints⟩ :=
      (mem_held_tcbs_iff reads rows incoming.pair).mp heldPair
    rw [pair] at endpoints
    exact noConn j other stored ((matchesPeerConn_iff_endsToPair other src dst net _ _ network).mpr ⟨hst, endpoints⟩)
  · exact (mem_held_listening_iff reads rows listener).mpr ⟨slot, row, selected, state, rfl⟩
  · rw [pair]
    exact ((matchesPeerListen_iff_takes row src dst net _ _ network).mp listenerMatch).2

/-- A rejected zero-MSS SYN when the host's reset queue is full (`ArriveOblRecords`). -/
theorem arrive_listener_zero_mss_full_records
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key host log events)
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synsRead : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (timestampOffer : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs)
    (rows : RowsInv mem laws config key host cs log)
    (notBefore : NotBeforeInv mem laws host cs log) (due : DueInv mem laws host cs log) :
    ArriveOblRecords mem laws config key host cs log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨segment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have flags : segment.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, segment⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have accepted : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept segment)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ receivedWire⟩
  obtain ⟨actualSy, actualSyns, guardWire⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags segment flags
  have synEq : actualSy = sy := ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  rw [admission] at guardWire
  have admitted : discardsSyn incoming.arrival = false := by
    have actual : discardsSyn
        ({ segment := segment
           broadcastDestination := dg.directed_broadcast ||
             (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := !dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guardWire).symm
    rw [netOf_source_of_network network] at actual
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using actual
  obtain ⟨listener, dispatch, named⟩ :=
    (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected state reads rows).2
      incoming incomingPair admitted unicast
  have ⟨_, _, _, rowRead⟩ := selected
  have initial : segment.isInitialSyn = true := by simp [Segment.isInitialSyn, flags, ack, syn]
  refine arriveOblRecords_of_rowBump
    (arrive_listen_reset_full_of_guard_with
      now proto dg src dst net bytes sy ce input decoded slot row rel prepare network decode admission find
      selected state full inputBytes below (Or.inr ?_) finish reads rows notBefore due)
  intro sg readSegment
  obtain ⟨_, _, sgFlags, _, _, _, _, sgStamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg readSegment
  have decodedFlags : segment.header.flags = Flags.ofNat sg.flags.val := by rw [sgFlags]; exact flags
  have guard : Tcp.listen_syn_would_owe_reset mem host slot sg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem host slot row sg _ rowRead state,
      sgFlags, syn, rst, sgStamps, Option.isSome_map]
    unfold ListenSynMssUsable at rejected
    simp only [Bool.true_and, Bool.not_false]
    cases evaluation : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
        synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome)))
    · exact (rejected evaluation).elim
    · rfl
  exact ⟨guard, listener_syn_reset_controlOnly
    mem host slot row decoded sg incoming (slotRecordId slot row) listener
    rowRead state sgStamps options decodedFlags guard reads named dispatch
    (timestampOffer cs reads rows) inputLocal accepted initial⟩

theorem arrive_listener_zero_mss_full_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key host log events)
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synsRead : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (timestampOffer : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_listener_zero_mss_full_records now proto dg src dst net bytes decoded sy ce input slot row
      H.toRel prepare network decode synsRead admission find selected state full rejected rst ack syn
      timestampOffer inputBytes inputLocal unicast broadcast sourceValid pairNet below finish
      reads rows notBefore due

/-! ## Passive-SYN accept (`LISTEN + SYN -> SYN-RECEIVED`, `user.Conn.accept_syn`) -/

private theorem rtoStep_estimate_other {M : Type} (p : RtoProfile) (a : Agreed) (st : RtoState)
    (pre : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoStep p a st (pre, e)).estimate = st.estimate := by
  unfold rtoStep
  cases e with
  | rtt t r => exact absurd rfl (hrtt t r)
  | rttCleared t => exact absurd rfl (hclr t)
  | timerExpired _ =>
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl
  | _ =>
    dsimp only
    split <;> rfl

private theorem rtoAfter_estimate_snoc {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoAfter p a (tr ++ [e])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rtoStep_estimate_other p a _ tr e hrtt hclr

private theorem rtoAfter_estimate_append {M : Type} (p : RtoProfile) (a : Agreed)
    (tr es : List (Entry M))
    (h : ∀ e ∈ es, (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t)) :
    (rtoAfter p a (tr ++ es)).estimate = (rtoAfter p a tr).estimate := by
  induction es generalizing tr with
  | nil => simp
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    rw [show tr ++ e :: rest = (tr ++ [e]) ++ rest by simp,
      ih (tr ++ [e]) (fun e' hm => h e' (List.mem_cons_of_mem e hm)),
      rtoAfter_estimate_snoc p a tr e he.1 he.2]

private theorem deferredRtoOrigin_snoc_received_none {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore)
    (hbefore : earliestOutstanding a (proj tr) = none)
    (hnone : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  unfold deferredRtoOrigin at hnone ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnone]
  dsimp only
  simp [hbefore]

/-- `RowSackCong` for the accepted `SYN-RECEIVED` row (`sacked.len = 0`). -/
theorem rowSackCong_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32} {inc' : Inc Msg} {rx : Rx}
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hproto' : inc'.proto = [.received rx]) :
    RowSackCong (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } inc' := by
  obtain ⟨actual, ⟨hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, huna0, _, hmax0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsk_len, _⟩, _, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  exact RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (by change row'.send.max.val = row'.send.una.val; rw [hmax0, huna0]))) (by change row'.sacked.len.val = 0; rw [hsk_len]; rfl)
    (fun _ => TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed _ _ (by
      change sackAgreed inc'.proto = false
      rw [hproto']
      exact TcpLayerTopRowSackMerge.sackAgreed_received rx))

/-- `RowPathCong` for the accepted `SYN-RECEIVED` row (`RowPathCong.fresh`). -/
theorem rowPathCong_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {rx : Rx} {inc' : Inc Msg}
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hproto' : inc'.proto = [.received rx]) :
    RowPathCong
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } inc' := by
  obtain ⟨actual, ⟨hrun, -⟩, -, hcold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  have hfar : ({ row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } :
      conn.Conn Bf Rn).send_cold.path_mss = seq.FAR := by
    change row'.send_cold.path_mss = seq.FAR
    rw [hcold]; simp [conn.SendCold.EMPTY]
  exact TcpLayerTopRowPath.RowPathCong.fresh hfar (fun cfg => by
    rw [hproto']
    simpa using TcpLayerTopRowPath.pathLimit_append_quiet cfg [] [.received rx]
      (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩))

/-- `RowRecovery` for the accepted `SYN-RECEIVED` row (`RowRecovery.of_presyn`). -/
theorem rowRecovery_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx]) :
    RowRecovery
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } inc' := by
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  obtain ⟨actual, ⟨hrun, _, _, _, _, _, _, _, _, _, _, _, _, hiss, huna, hnxt, hmax,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret, _⟩, -, hsc0, -, -, -, -,
      hsackIff, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  obtain ⟨acceptedFacts, hrtt_none, _, _, _, _, ⟨_, hrecov0, _⟩, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hlis hacc
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hkarn, _, _, _, _, _, _, _, hps_far, _⟩ := acceptedFacts
  let tr0 := entries inc.log
  have hquiet0 : ∀ e ∈ tr0, TcpLayerTopRowRecovery.Quiet e := by
    intro e he
    have hok := hent_ok e he
    cases e with
    | user _ call =>
      cases call <;> simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk, UserCall.isSetting] at hok
      all_goals exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | refused _ _ _ => exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
  have hlim0 : limitedSent inc'.agreed tr0 = 0 := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent inc'.agreed)
      (TcpLayerTopRowRecovery.limitedSent_snoc_reaction inc'.agreed) [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h; exact h
  have hpre_proj : proj tr0 = [] := hproto0
  have huna_rx : (sndState inc'.agreed (proj tr0 ++ [.received rx])).una =
      (sndState inc'.agreed (proj tr0)).una := by
    rw [hpre_proj, List.nil_append]
    simp [sndState, sndStep, SndState.init, withPrefix, withPrefixAux]
  have hno_ack : acksNew inc'.agreed (proj tr0) rx = false := by
    unfold acksNew
    rw [huna_rx, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hlim : limitedSent inc'.agreed (entries inc'.log) = 0 := by
    rw [hlog', limitedSent_snoc_received_old inc'.agreed tr0 rx more hno_ack, hlim0]
  have hdef0 : deferredRtoOrigin inc'.agreed tr0 = none := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (deferredRtoOrigin inc'.agreed)
      (fun tr e hr => by
        rcases hr with hq | ⟨_, _, rfl⟩
        · exact TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc'.agreed tr e hq
        · unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h; exact h
  have hdef : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
    rw [hlog']
    exact deferredRtoOrigin_snoc_received_none inc'.agreed tr0 rx more
      (by rw [hpre_proj]; rfl) hdef0
  have hrtoEst : TcpLayerTopRowRecovery.RtoEst finalRow inc' := by
    intro _
    have hc_none : (RttProofs.tcp finalRow.rtt).estimate = none := by
      change (RttProofs.tcp row'.rtt).estimate = none
      simp [RttProofs.tcp, hrtt_none]
    have hl_none : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate = none := by
      have happ := rtoAfter_estimate_append tcpEndpointConfig.rto inc'.agreed [] (entries inc'.log)
        (fun e he => by
          rw [hlog', List.mem_append, List.mem_singleton] at he
          rcases he with hset | rfl
          · have hok := hent_ok e hset
            cases e with
            | rtt _ _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
            | rttCleared _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
            | _ => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
      rw [List.nil_append] at happ; exact happ
    rw [hc_none, hl_none]; trivial
  have hlastSend : TcpLayerTopRowRecovery.LastSendLe finalRow inc' :=
    TcpLayerTopRowRecovery.lastSendLe_of_none (by
      unfold lastTextSendAt
      change ((txs inc'.proto).filter _).getLast?.map _ = none
      rw [hproto']; rfl)
  exact TcpLayerTopRowRecovery.RowRecovery.of_presyn
    (notEst := by
      have hf := sndState_synAcked_false_of_ourSyns_nil inc'.agreed inc'.proto (by rw [hproto']; rfl)
      unfold established; rw [hf]; simp)
    (by change row'.send.max.val ≤ row'.send.iss.val; rw [hmax, hiss])
    hlim
    (by change row'.send.max.val ≤ row'.send.una.val; rw [hmax, huna])
    hhandoff
    hdef
    (by rw [hproto']; exact Nat.zero_le 1)
    (TcpLayerTopRowRecovery.karnUnsampled_of_no_sends (by
      rw [hlog']
      intro e he z m' h'
      rcases List.mem_append.mp he with h | h
      · exact (hquiet0 e h).not_sent z m' h'
      · simp only [List.mem_singleton] at h
        subst h
        cases h'))
    hrtoEst
    hlastSend
    (TcpLayerTopRowRecovery.DeferredOriginRowInv.of_clear hhandoff
      (Or.inl (by change row'.timers.retransmit = seq.FAR; exact hret))
      (by
        intro pre hpre
        rw [hlog'] at hpre
        rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
        · obtain ⟨suf, hsuf⟩ := hp
          have h := TcpLayerTopRowRecovery.append_quiet_of_snoc (deferredRtoOrigin inc'.agreed)
            (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc'.agreed) [] pre
            (fun e he => hquiet0 e (by
              change e ∈ entries inc.log
              rw [← hsuf]
              exact List.mem_append_left suf he))
          rw [List.nil_append] at h
          rw [h]
          simp [deferredRtoOrigin, prefixes, prefixesAux]
        · rw [← hlog']; exact hdef)
      (TcpLayerTopRowRecovery.IdleProbeFar.of_far hps_far))
    (TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed
      (by change row'.timers.retransmit = seq.FAR; exact hret))
    (TcpLayerTopRowRecovery.ResentSync.of_fresh
      (by change row'.send.max.val ≤ row'.send.una.val; rw [hmax, huna])
      (by change row'.send_cold.timer_resent_end.val = 0; rw [hsc0]; simp [conn.SendCold.EMPTY])
      (by rw [hlog']; exact TcpLayerTopRowRecovery.timerResentPosition_bit_quiet_received _ _ _ _ hquiet0 _)
      (by change row'.congestion.recovery ≠ .Timeout; rw [hrecov0]; exact fun h0 => nomatch h0))
    (TcpLayerTopRowRecovery.dupIdle_of_zero (by
      have hdup0 : dupAcks inc'.agreed tr0 = 0 := by
        have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc'.agreed)
          (TcpLayerTopRowRecovery.dupAcks_snoc_reaction inc'.agreed) [] tr0
          (fun e he => Or.inl (hquiet0 e he))
        rw [List.nil_append] at h
        rw [h]; rfl
      have hno_dup : isDuplicateAck inc'.agreed (proj tr0) rx = false := by
        unfold isDuplicateAck; rw [hpre_proj]
        simp [sndState, SndState.init, withPrefix, withPrefixAux]
      rw [hlog', TcpProtoSpec.dupAcks_snoc_received inc'.agreed tr0 rx more, hno_ack, hno_dup, hdup0]
      rfl))
    (TcpLayerTopRowRecovery.FastGate.of_not_fast
      (fun _ hne => absurd (by change row'.send.next = row'.send.max; rw [hnxt, hmax]) hne)
      (fun _ _ ho => hsackIff.mpr ho)
      (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by
        change row'.send_cold.limited_credit = 0#u8; rw [hsc0]; simp [conn.SendCold.EMPTY]))
      (by change row'.congestion.recovery ≠ .Fast; rw [hrecov0]; exact fun h0 => nomatch h0))
    (by
      intro _ _ _ fast
      change row'.congestion.recovery = .Fast at fast
      rw [hrecov0] at fast
      cases fast)
    (by
      have noIss := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil inc'.agreed inc'.proto
        (by rw [hproto']; rfl)
      unfold earliestOutstanding
      simp [noIss])

/-- `RowReads` for the accepted `SYN-RECEIVED` row. -/
theorem rowReads_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {rx : Rx} {inc' : Inc Msg}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (hlogNone : lastReductionOffset inc'.agreed (entries inc'.log) = none)
    (hopened : row.opened = conn.Opened.Passive) :
    RowReads
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } inc' := by
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  obtain ⟨actual, ⟨hrun, hst, _, _, _, _, _, _, _, _, hisnDue, _, _, hiss, hunaC, _, hmax, _, hsfin0, _, _, _, _, _, _, _, _, _, _, _, hfin0, _, _, _, _, _, hper0, _, hack0, _⟩, -, hcold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  obtain ⟨acceptedFacts, _, _, _, earlyFar, hshiftOff, ⟨congMss, congRecovery, congWindow, congSs⟩, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hlis hacc
  obtain ⟨_, _, _, _, _, accCongWf, _, _, _, _,
      _, _, _, _, _, _, _, _, hprb0,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hth0, hred0, _, _, _, _, _, _,
      _, _, _, _, hpa_no, _⟩ := acceptedFacts
  have noInitial : (ourSyns inc'.proto).any (·.isInitialSyn) = false := by
    rw [hproto']; simp [ourSyns, txs, Event.tx?]
  have notAwaited : finalRow.incarnation.send_cold.crossing ≠ .Awaited := by
    change row'.send_cold.crossing ≠ .Awaited
    rw [hcold]; simp [conn.SendCold.EMPTY]
  obtain ⟨wnd, marker⟩ := TcpLayerTopRowsInvPlusAccept.unsent_of_tsOffset ts_off
    (TcpLayerTopRowsInvPlusAccept.accept_syn_unsent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hacc)
  have hpos : 0 < row'.congestion.mss.val := by
    rw [congMss]
    rcases Nat.eq_zero_or_pos row'.agreed.send_mss.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by rw [h0]; rfl)) hmss0
    · exact h0
  -- The accepted row is in SYN-RECEIVED.
  refine RowReads.of_states [.SynReceived] (state_mem_single hst) ?_
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_not_sent (fun at' h => by
      change row'.send.fin = conn.Fin.Sent at' at h; rw [hsfin0] at h; cases h)
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_not_fast (by rw [congRecovery]; intro h; cases h)
  case fast_una_le =>
    exact fastUnaLe_of_not_fast (by rw [congRecovery]; intro h; cases h)
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (by rw [congRecovery]; intro h; cases h)
  case cwnd_le_largest =>
    exact cwndLeLargest_of_iw (Nat.le_of_eq congWindow) accCongWf.1 (by rw [congSs]; decide)
  case cwnd_floor =>
    -- the accept opens ssthresh at the largest window and cwnd at the initial window
    intro _
    have hiw := TcpLayerTopRowReads.le_initialWindow finalRow.congestion.mss.val
    have hm := accCongWf.1
    refine ⟨by rw [congSs]; exact Nat.le_trans hm (by decide), fun _ => by rw [congWindow]; exact hiw, ?_⟩
    exact Or.inl hprobe_at
  case iss_guard =>
    exact TcpLayerTopRowReads.issGuard_of_iw (row := finalRow) hth0 hpos congWindow
  case mss_pos =>
    exact TcpLayerTopRowReads.mssPos_of_pos (row := finalRow) hpos
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprb0
  case ecn_off_quiet =>
    exact fun _ hoff => hece_off hoff
  case ecn_may_mark =>
    exact fun _ _ ready _ => by
      have sent := ready hst
      change row'.send.iss.val < row'.send.max.val at sent
      rw [hiss, hmax] at sent
      exact (Nat.lt_irrefl _ sent).elim
  case challenge_sync =>
    exact challengeSync_of_zero hchal_win hchal_cnt
  case probe_sync =>
    exact fun _ => by
      change (row'.retrans.probe_seen = true ↔ _) ∧
        (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true)
      rw [hprobe_seen, hpa_no, hproto']
      exact ⟨by simp [withPrefix, withPrefixAux], fun h => by cases h⟩
  case crossing_taken =>
    exact crossingTaken_of_no_initialSyn noInitial
  case crossing_awaited =>
    exact crossingAwaited_of_not_awaited notAwaited
  case unsent_wnd =>
    exact wnd
  case unsent_crossing =>
    exact marker
  case awaited_syns =>
    exact awaitedSyns_of_not_awaited notAwaited
  case reopened_settled =>
    exact reopenedSettled_of_not_awaited notAwaited
  case fin_ack_owed =>
    exact finAckOwed_of_not_fin (by change row'.recv.fin = false; exact hfin0)
  case awaited_fresh =>
    exact awaitedFresh_of_not_awaited notAwaited
  case synrecv_max =>
    exact synRecvMaxLe_of_le (by change row'.send.max.val ≤ row'.send.iss.val + 1; rw [hmax, hiss]; omega)
  case awaited_open =>
    exact awaitedOpen_of_not_awaited notAwaited
  case awaited_quiet =>
    exact awaitedQuiet_of_not_awaited notAwaited
  case syn_unseen =>
    exact synUnseen_of_probe_false (by change row'.retrans.probe_seen = false; exact hprobe_seen)
  case synack_head =>
    exact synackHead_of_head (by
      unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
      rw [hproto']
      exact TcpLayerTopRowSynUnacked.head_single_received _ _)
  case shift_off =>
    exact fun _ _ off => hshiftOff off
  case synack_ack =>
    exact synAckAck_of_max (by change row'.send.max = row'.send.iss; rw [hmax, hiss])
  case first_syn_ack =>
    exact firstSynAck_of_gone_unsent
      (by change row'.send_cold.first_syn_ack = .Gone; rw [hcold]; simp [conn.SendCold.EMPTY])
      (Or.inr (by change row'.send.max = row'.send.iss; rw [hmax, hiss]))
  case seat_reads =>
    exact seatReads_of_zero (by change row'.ecn.reduced_until = 0#u64; exact hred0)
      (by change row'.retrans.first_handoff = .None; exact hhandoff)
      (by change row'.ecn.timer_hold = false; exact hth0) hlogNone
      (by have h := TcpLayerTopRowReads.lt_initialWindow hpos; rw [← congWindow] at h; exact h)
  case syn_recv_unheld =>
    exact synRecvUnheld_of_clear (by change row'.ecn.timer_hold = false; exact hth0)
  case syn_timers_quiet =>
    exact synTimersQuiet_of_vals (by change row'.timers.ack = seq.FAR; exact hack0)
      (by change row'.timers.persist = seq.FAR; exact hper0)
      (by change row'.probes_unanswered = 0#u8; exact hprb0)
  case isn_due_passive =>
    exact isnDuePassive_of_passive (by
      change row'.opened = conn.Opened.Passive
      rw [TcpLayerTopHandshakeConnOps.accept_syn_opened mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row row' mss ws sack_perm sg ends eff
        hacc]
      exact hopened)
  case syn_recv_fresh =>
    exact synRecvFresh_of_cong
      { mss_eq := congMss
        not_fast := by rw [congRecovery]; intro h; cases h
        prev_loss_zero := by change row'.send_cold.prev_loss_end = 0#u64; rw [hcold]; simp [conn.SendCold.EMPTY]
        iw_cap := Nat.le_of_eq congWindow
        early_far := earlyFar
        recover_unsent := fun _ due => absurd hisnDue due }
  case rto_armed =>
    exact rtoArmed_of_una_eq_max
      (by change row'.send.una = row'.send.max; rw [hunaC, hmax])
  case syn_recv_lost =>
    exact synRecvLost_of_fresh (by rw [hproto']; rfl)
      (by rw [hproto']; exact synLost_single _) 

/-- `RowRecords` for the accepted `SYN-RECEIVED` row. -/
theorem rowRecords_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (hopened : row.opened = conn.Opened.Passive) :
    RowRecords (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } inc' :=
  ⟨rowRecovery_accept_syn laws hlis hacc hhandoff hent_ok hproto0 hlog' hproto',
   rowReads_accept_syn laws hlis hacc hmss0 hhandoff hprobe_seen hprobe_at hproto' hece_off hchal_win hchal_cnt
     (by
       -- the LISTEN log holds only calls (`ListenEntryOk`), then the SYN: no reduction
       rw [hlog']
       refine TcpLayerTopRowReads.lastReductionOffset_append_noRed _ _ _ ?_
         (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
       have h0 := TcpLayerTopRowReads.lastReductionOffset_append_noRed inc'.agreed [] (entries inc.log)
         rfl (fun e he => by
           have hok := hent_ok e he
           cases e with
           | wire w => exact False.elim hok
           | timerExpired _ => exact False.elim hok
           | lossDetected _ _ => exact False.elim hok
           | congestion _ _ => exact False.elim hok
           | _ => trivial)
       rw [List.nil_append] at h0
       exact h0) hopened,
   rowPathCong_accept_syn laws hacc hproto',
   rowSackCong_accept_syn hacc hproto'⟩

/-- `LastRecords` for the accepted `SYN-RECEIVED` row against `init ++ [inc']`. -/
theorem lastRecords_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hftw : row.reopen.from_tw = false)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (hopened : row.opened = conn.Opened.Passive) :
    LastRecords (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
      (init ++ [inc']) := by
  obtain ⟨acceptedFacts, _, _, _, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hlis hacc
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, hro_eq, _⟩ := acceptedFacts
  exact LastRecords.snoc
    (rowRecords_accept_syn hlis hacc hmss0 hhandoff hprobe_seen hprobe_at hent_ok hproto0 hlog' hproto' hece_off
      hchal_win hchal_cnt hopened)
    (SavedEst.of_not_from_tw (by
      change row'.reopen.from_tw = false
      rw [hro_eq]; exact hftw))

/-- `RecordsInv` preserved across passive-SYN accept (`LISTEN + SYN -> SYN-RECEIVED`). -/
theorem recordsInv_accept_syn {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }))
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk row.bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32) :
    RecordsInv laws s' cs' := by
  obtain ⟨actual, ⟨hrun, _, hgen, -⟩, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  have hftw : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have hwf := hrows.slot_wf at_ row hslot
      obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf.listener hlis
      have h0 := hrows.reopen_saved_sync at_ row inc0
        ⟨hslot, (by rw [hlis]; exact conn.State.noConfusion), hlast0, hrm0⟩ read
      rw [hlis] at h0; cases h0.1
  have hid : slotRecordId at_
      ({ row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } : conn.Conn Bf Rn) =
      slotRecordId at_ row := by
    unfold slotRecordId; dsimp only; rw [hgen]
  refine recordsInv_step_named hold hrows count other hcs'_other hslot at_row (fun _ => ?_)
  rw [hid, hcs'_nm]
  have hopened : ({ row with now := eff } : conn.Conn Bf Rn).opened = conn.Opened.Passive := by
    obtain ⟨-, inc0, -, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    show row.opened = conn.Opened.Passive
    exact TcpLayerTopRowReads.opened_passive_of_listen hrm0 hlis
  exact lastRecords_accept_syn hlis hftw hacc hmss0 hhandoff hprobe_seen hprobe_at hent_ok hproto0 hlog' hproto'
    hece_off hchal_win hchal_cnt hopened

/-- Taken-branch `listenSynUsable` leaf over `TcpTopInvPlus`:
a unicast, admitted, pure-SYN segment with usable MSS matching a `LISTEN` row is accepted
and preserves `TcpTopInvPlus`. -/
def ListenSynAcceptPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .Listen →
    (Flags.ofNat decoded.fields.flags.val).rst = false →
    (Flags.ofNat decoded.fields.flags.val).ack = false →
    (Flags.ofNat decoded.fields.flags.val).syn = true →
    ListenSynMssUsable row decoded →
    ∃ s' es,
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') ∧
      TcpTopInvPlus mem laws config key s' (l ++ es)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now)

/-- Turn the selected native listener acceptance into a carried arrival. -/
theorem listenSynAcceptPlus :
    ListenSynAcceptPlus mem laws config key := by
  intro s l h now proto dg src dst net bytes decoded sy slot row H addresses network datagram
    decode unicast syns admission find selected listens rst ack syn usable
  obtain ⟨cs, reads, rows, nb, due⟩ := H.witness
  obtain ⟨after, events, cs', arrived, rel, atTime, onTime, ⟨reads', rows', nb', due'⟩, facts⟩ :=
    arrive_transport_listen_syn_decoded_with_records now proto dg H.toRel addresses network datagram
      syns decode admission find selected listens unicast rst ack syn usable
      (cs := cs) ⟨reads, rows.1, nb, due⟩
  obtain ⟨accepted, sg, ends, eff, tsOff, init, inc, inc', rx, more, run, count, other,
    installed, _, newCS, otherCS, clean, protoOld, logNew, protoNew, _, nzMss⟩ :=
    facts
  have runFields := (TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg ends eff listens run).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    challenge, _, ece, _⟩ := runFields
  obtain ⟨probe, probeAt, marker, -⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_retrans_and_repair
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg ends eff listens run
  have window : accepted.challenge.window_ms.val ≤ accepted.now.val := by
    rw [challenge]
    simp [conn.ChallengeLimit.DEFAULT]
  have challengeZero : accepted.challenge.count = 0#u32 := by
    rw [challenge]
    unfold conn.ChallengeLimit.DEFAULT; rfl
  have records' := recordsInv_accept_syn rows.2 rows.1 count other selected listens installed newCS
    otherCS run nzMss marker probe probeAt clean protoOld logNew protoNew (fun _ => ece) window challengeZero
  exact ⟨after, events, arrived,
    ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', ⟨rows', records'⟩, nb', due'⟩,
      rel.no_wire_close, rel.no_rtt_cleared, rel.open_first⟩, atTime, onTime⟩

/-- The `LISTEN` usable-SYN arrival over the carried relation: the accepted
child's records step, as the arrival obligation. -/
theorem arrive_listen_syn_usable_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (listens : row.state = .Listen)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (usable : ListenSynMssUsable row decoded) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨after, events, arrived, plus, atTime, onTime⟩ :=
    listenSynAcceptPlus now proto dg src dst net bytes decoded sy slot row H addresses network
      datagram decode unicast syns admission find selected listens rst ack syn usable
  exact ⟨.Done, after, arrived, trivial, Or.inl ⟨events, plus, atTime, onTime,
    (fun held => by cases held), (fun _ up => by cases up)⟩⟩

/-! ## Non-process-drop (`SYN-SENT` `dropSilent`) records preservation -/

/-- `RowRecovery` preserved across a `SYN-SENT` `dropSilent` arrival (`x.d.action = .dropSilent`). -/
theorem rowRecovery_synSent_drop {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (old : RowRecovery row inc)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowRecovery { row with now := eff, owes := ow } inc' := by
  have hne : x.d.action ≠ .process := TcpLayerTopHandshakeSynSentDropSpec.ne_process_of_drop hact
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hsnd : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed (proj (entries inc.log))
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false := by
    unfold acksNew
    rw [hsnd, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false := by
    unfold isDuplicateAck
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have heo_eq : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      earliestOutstanding inc.agreed (proj (entries inc.log)) := by
    unfold earliestOutstanding; rw [hsnd]
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [TcpLayerTopRowRecovery.proj_snoc_received, heo_eq]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have hpos_eq : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    simp only [earliestRtoPosition, TcpLayerTopRowRecovery.proj_snoc_received, heo_eq, hdef_eq]
  have hord_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      ordinaryRtoStallSince inc.agreed (entries inc.log ++ [.received x m]) y =
        ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
    intro y hpos
    unfold ordinaryRtoStallSince
    dsimp only
    rw [hdef_eq]
    cases hd : ((deferredRtoOrigin inc.agreed (entries inc.log)).filter (fun o => o.seq == y)).map (·.time) with
    | some s => rfl
    | none =>
      cases hout : earliestOutstanding inc.agreed (proj (entries inc.log)) with
      | some z =>
        have hzy : z = y := by
          simp only [earliestRtoPosition, hout, Option.some_or] at hpos
          exact Option.some.inj hpos
        subst hzy
        rw [TcpLayerTopHandshakeSynSentDropSpec.stalledSince_snoc_drop hact inc.agreed
          (entries inc.log) m z (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)]
      | none =>
        simp only [earliestRtoPosition, hout, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        simp [ho, Option.filter, hseq] at hd
  have hcnt_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      retransmissionTimeouts inc.agreed (entries inc.log ++ [.received x m]) y =
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
    intro y hpos
    rw [retransmissionTimeouts_snoc_received, hpos_eq, hpos]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  refine TcpLayerTopRowRecovery.rowRecovery_frame old
    [] (by rr_parts_by [])
    [.una_since_far, .rxt_high, .lost_owed] (TcpLayerTopRowRecovery.RFld.logKept_nosent hag [.received x m] hlog (by simp)) ?_
  rr_fields
  case r1 =>
    exact old.r1.append_calm id rfl rfl rfl rfl rfl rfl rfl rfl rfl id hag hlog
      (TcpLayerTopRowRecovery.Calm.single
        (by rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact hsnd)
        (fun x' m' h hp => by cases h; exact hne hp.2) hdef_eq
        (fun y hy => ⟨by rw [hpos_eq]; exact hy, hord_eq y hy⟩))
      (by simp) (by simp)
      (fun pa => by
        rw [hproto, hag, TcpLayerTopDataArriveRfcCore.probesAnswered_snoc_nonProcess _ _ _ hne] at pa
        exact pa)
      (fun s => by
        rw [hproto, TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]; exact s)
      (by rw [hproto]; simp [ourSyns, txs, List.filterMap_append, Event.tx?])
  case newreno_sync =>
    exact fun hf hsyn => by
        rw [hag, hlog, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact old.newreno_sync hf hsyn
  case limited_sync =>
    exact fun hf hest hep hdup => by
        change established inc'.agreed (proj (entries inc'.log)) = true at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
          TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup] at hdup
        simp only [Bool.false_eq_true, ↓reduceIte] at hdup
        rw [hag, hlog, limitedSent_snoc_received_old _ _ x m hno_ack]
        exact old.limited_sync hf hest hep hdup
  case retrans_origin_sync =>
    exact fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := old.retrans_origin_sync hf hflt
        rw [hag, hlog, hpos_eq, hord_eq _ hp, hcnt_eq _ hp]
        exact ⟨hp, hs, hc⟩
  case rto_sync =>
    exact fun hf hsyn rp hrp => by
        rw [hag, hlog, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrp
          exact old.rto_sync hf hsyn rp (hr0.trans hrp)
  case handoff_sync =>
    exact fun hf hidle => by
        obtain ⟨hd, hn⟩ := old.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag, hlog, hdef_eq]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        rw [hag, hlog, hdef_eq, hpos_eq, hcnt_eq _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
  case syn_resent_timeout =>
    exact TcpLayerTopRowRecovery.synResentTimeout_of_same old id rfl
        (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  case karn_unsampled =>
    exact TcpLayerTopRowRecovery.karnUnsampled_snoc old.karn_unsampled id rfl rfl rfl rfl hag hlog
        (fun _ _ h => by cases h)
  case rto_est_sync =>
    exact TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync id rfl
        (by rw [hag, hlog]; exact rtoAfter_estimate_snoc _ _ _ _ (fun _ _ h => by cases h) (fun _ h => by cases h))
  case last_send_sync =>
    exact TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync id rfl
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])
  case deferred_origin =>
    exact fun f => (old.deferred_origin f).snoc_received rfl rfl rfl rfl rfl rfl hag
        hlog hdef_eq
  case flight_cover =>
    exact TcpLayerTopRowRecovery.flightCover_of_same old.flight_cover id rfl rfl hag
        ⟨_, hlog⟩
  case resent_sync =>
    exact old.resent_sync.received_same (es := []) id rfl rfl rfl rfl Iff.rfl hag
        (by rw [hlog, List.append_nil]) (fun _ => by rw [List.append_nil]) (by rw [List.append_nil])
        (fun _ => by rw [hsnd]) hno_ack
  case dup_idle =>
    exact fun hf hu => by
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact old.dup_idle hf hu
  case fast_gate =>
    exact old.fast_gate.snoc_fst id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hag
        hlog (TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack)
        (fun _ _ h => by cases h) (fun he => by
          change established inc'.agreed (proj (entries inc'.log)) = true at he
          rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
          exact he)
  case spec_round =>
    exact TcpLayerTopRowRecovery.specRound_append_kept old.spec_round id rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hag hlog
      (fun he => by
        rw [hag, hproto, TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
        exact he)
      (fun hep => by
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        exact hep)
      (by simp)
  case go_back =>
    exact TcpLayerTopRowRecovery.GoBackCover.of_same old.go_back id rfl hag _ hlog (by simp)
  case go_back_pending =>
    exact TcpLayerTopRowRecovery.GoBackPending.of_same old.go_back_pending id rfl hag _
        hlog (by simp) (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  case iw_count =>
    exact old.iw_count.of_same id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (TcpLayerTopRowIwFrames.iwLogKept_snoc_np hne hag hlog)
  case lt_credit =>
    exact old.lt_credit.of_same id rfl (TcpLayerTopRowIwFrames.ltLogKept_snoc_np hne hag hlog)

/-- `RowReads` preserved across a `SYN-SENT` `dropSilent` arrival (`x.d.action = .dropSilent`). -/
theorem rowReads_synSent_drop {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (old : RowReads row inc)
    (hss : row.state = .SynSent)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowReads { row with now := eff, owes := ow } inc' := by
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hd : demandedReply inc.agreed inc.proto x = none := by
    unfold demandedReply; rw [hact]
  have howed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto := by
    rw [hag, hproto, TcpLayerTopHandshakePreEstRxTrace.owedReplies_snoc_rx]
    have hnot : x.d.action ≠ .process := by rw [hact]; decide
    simp [TcpProtoSpec.owedStep, hact, hd, settleOwed_of_not_process _ hnot]
  refine TcpLayerTopRowReads.RowReads.frame old []
    (by parts_same)
    []
    (by xparts_same)
    [.challenge]
    (fun o ho => by
      obtain rfl := List.mem_singleton.mp ho
      exact TcpLayerTopRowReads.RObs.challenge_of_append hag _ hlog)
    [.SynSent]
    (TcpLayerTopRowReads.state_mem_single hss) ?_
  reads_rest
  case syn_sent =>
    have oldF := old.syn_sent
    intro st
    exact TcpLayerTopRowReads.synSent_of_same oldF id id rfl rfl rfl rfl rfl rfl rfl
        (fun ho => by rw [howed]; exact ho) rfl rfl hle rfl rfl rfl
        (fun hb t => by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]; exact hb t)
        rfl rfl
        (fun hos => TcpLayerTopRowReads.ourSynIss_of_same hos rfl rfl
          (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]))
        rfl rfl id id id (fun _ => id) st
  case probe_sync =>
    have hold := old.probe_sync
    exact TcpLayerTopRowReads.probeSync_of_same hold rfl rfl rfl (by
        unfold TcpLayerTopRowReads.effProbeAny
        rw [hag, hproto, TcpProtoSpec.Progress.withPrefix_append, List.any_append]
        simp)
  case synack_head =>
    intro four ntw
    exact (fun hdh => by
      unfold TcpLayerTopRowSynUnacked.SynAckOwedHead at hdh ⊢
      rw [hag, hproto]
      exact TcpLayerTopRowSynUnacked.head_snoc_received (fun hd' => by rw [hd] at hd'; cases hd') hdh) (old.synack_head four ntw)
  case seat_reads =>
    have o := old.seat_reads
    exact TcpLayerTopRowReads.seatReads_of_append o rfl rfl rfl rfl rfl rfl id rfl hag _ hlog (fun _ _ _ => (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil))
  case first_syn_ack =>
    exact TcpLayerTopRowReads.firstSynAck_of_step old.first_syn_ack rfl rfl rfl rfl rfl
      (fun h => by rw [howed] at h; exact h)
      (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])

/-- `RowRecords` preserved across a `SYN-SENT` `dropSilent` arrival (`x.d.action = .dropSilent`). -/
theorem rowRecords_synSent_drop {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (h : RowRecords (runsLaw laws) row inc)
    (hss : row.state = .SynSent)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowRecords (runsLaw laws) { row with now := eff, owes := ow } inc' :=
  ⟨rowRecovery_synSent_drop eff ow h.1 hact hag hlog,
   rowReads_synSent_drop eff ow h.2.1 hss hle hact hag hlog,
   h.2.2.1.of_append (TcpLayerTopRowPath.RowPathCong.same_state rfl) rfl rfl rfl rfl hlog
     (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
   h.2.2.2.of_same_hist id rfl
     (fun _ => by
       rw [hag, hlog]
       exact TcpLayerTopRowSack.sackedBlocks_append inc.agreed (entries inc.log) [.received x m]
         (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
         (fun e he x' m' heq => by
           rw [List.mem_singleton] at he; subst he; cases heq; rw [hact]; exact nofun))
     rfl le_rfl rfl
     (TcpLayerTopRowSack.FirstOwed.frame_drop h.2.2.2.first_owed id id rfl rfl id
       (fun _ => le_rfl) rfl rfl rfl hag hlog (by rw [hact]; exact nofun))⟩

/-- `LastRecords` preserved across a `SYN-SENT` `dropSilent` arrival. -/
theorem lastRecords_synSent_drop {row : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (h : LastRecords (runsLaw laws) row (init ++ [inc]))
    (hss : row.state = .SynSent)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    LastRecords (runsLaw laws) { row with now := eff, owes := ow } (init ++ [inc']) :=
  h.of_snoc (ReopenKept.of_same rfl rfl hle)
    (fun hr => rowRecords_synSent_drop eff ow hr hss hle hact hag hlog)

/-- `RecordsInv` preserved across a `SYN-SENT` `dropSilent` arrival. -/
theorem recordsInv_synSent_drop {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (hss : row.state = .SynSent)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := eff, owes := ow }))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RecordsInv laws s' cs' := by
  refine recordsInv_step_named hold hrows count other hcs'_other hslot at_row (fun old => ?_)
  have hid : slotRecordId at_ ({ row with now := eff, owes := ow } : conn.Conn Bf Rn) = slotRecordId at_ row := rfl
  rw [hid, hcs'_nm]; rw [hcs_nm] at old
  exact lastRecords_synSent_drop eff ow old hss hle hact hag hlog

/-! ## General transport target classification and top-level `recordsPreserved_arrive_of_leaves` -/

/-- The slot found by `Tcp.find_for` on any decoded and admitted transport arrival across all
connection phases. -/
inductive ArriveTarget (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop where
  | closedPort (find : Tcp.find_for mem host net sp dp = ok none)
  | listen (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .Listen)
  | synSent (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynSent)
  | synReceived (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynReceived)
  | openData (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : IsOpenDataState row.state)
  | closing (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : IsClosingState row.state)

/-- Native lookup classification for any decoded transport segment across all connection states. -/
theorem arrive_transport_target {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (rows : RowsInv mem laws config key host cs log) :
    ArriveTarget mem host net sp dp := by
  obtain ⟨count, countRead, _⟩ := rows.count_ok
  obtain ⟨found, find, selected, _⟩ := find_for_spec laws.rows host count countRead net sp dp
  cases found with
  | none => exact .closedPort find
  | some slot =>
    obtain ⟨row, atSlot, matching⟩ := selected slot rfl
    cases state : row.state with
    | Closed =>
      rcases matching with connection | ⟨listener, _⟩
      · exact False.elim (by simpa [state, HasFourTuple] using connection.1)
      · exact False.elim (by simpa [state] using listener.1)
    | Listen => exact .listen slot row find atSlot state
    | SynSent => exact .synSent slot row find atSlot state
    | SynReceived => exact .synReceived slot row find atSlot state
    | Established | FinWait1 | FinWait2 | CloseWait =>
      exact .openData slot row find atSlot (by simp [state, IsOpenDataState])
    | Closing | LastAck | TimeWait =>
      exact .closing slot row find atSlot (by simp [state, IsClosingState])

/-- Dispatch a decoded unicast transport arrival across all non-active arms (`syn_ignored = true`,
`.closedPort` with room or full queue, `.listen` non-SYN with room or full queue, `.listen`
rejected zero-MSS SYN with room or full queue) and hand the active connection arms
(`listen` usable-MSS SYN accept, `synSent`, `synReceived`, `openData`, `closing`) to their leaves. -/
theorem arrive_transport_decoded_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (H : TcpTopInvPlus mem laws config key host log events)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (listenerTimestamp : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem host slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
        RowsInv mem laws config key host cs log →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (listenSynUsable : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .Listen →
      (Flags.ofNat decoded.fields.flags.val).rst = false →
      (Flags.ofNat decoded.fields.flags.val).ack = false →
      (Flags.ofNat decoded.fields.flags.val).syn = true →
      ListenSynMssUsable row decoded →
      ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)))
    (synSent : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynSent →
      ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)))
    (synReceived : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynReceived →
      ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)))
    (openData : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → IsOpenDataState row.state →
      ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)))
    (closing : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → IsClosingState row.state →
      ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, sy, ce, input, addrRead, netRead, dataRead,
    synsRead, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (ok_inj (netRead.symm.trans network))
  have bytesEq := ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  have finishUnicast (r : Arrived) (next : Tcp M Bf Rn Rw Ow) :=
    finish host next now r (broadcast.trans unicast)
  obtain ⟨seg, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨actualSy, actualSyns, synCheck⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg flags
  have synEq := ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  obtain ⟨ignore, ignored⟩ : ∃ ignore : Bool,
      syn_ignored decoded.fields.flags sy net = ok ignore := ⟨_, synCheck⟩
  cases ignore
  · obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
    have target := arrive_transport_target net decoded.fields.source_port decoded.fields.destination_port rows
    have cap := rel.clock_inv.owed_len_le
    cases target with
    | closedPort find =>
      by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
      · exact arrive_transport_closed_plus now proto dg src dst net bytes sy ce input decoded seg H
          network decode synsRead ignored find room receivedWire header inputBytes inputLocal
          (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
      · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
        exact arrive_closed_port_untaken_plus now proto dg src dst net bytes sy ce input decoded seg H prepare
          network decode ignored full find receivedWire header inputBytes below finishUnicast
    | listen slot row find selected state =>
      let f := Flags.ofNat decoded.fields.flags.val
      by_cases pure : f.rst = false ∧ f.ack = false ∧ f.syn = true
      · by_cases usable : ListenSynMssUsable row decoded
        · exact listenSynUsable sy slot row synsRead ignored find selected state pure.1 pure.2.1 pure.2.2 usable
        · by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
          · have port := (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected state reads rows).1
            exact arrive_transport_listener_zero_mss_plus
              now proto dg src dst net bytes sy ce input decoded slot row H
              network decode ignored find selected state port room usable synsRead inputBytes
              (broadcast.trans unicast) broadcast sourceValid
              (fun _ incoming reads0 rows0 => (selected_listener_dispatch_arrive src dst net _ _ slot row
                network find selected state reads0 rows0).2 incoming)
              (listenerTimestamp slot row selected state) pure.1 pure.2.1 pure.2.2
              inputLocal pairNet below finishUnicast
          · have full := Nat.le_antisymm cap (Nat.le_of_not_gt room)
            exact arrive_listener_zero_mss_full_plus now proto dg src dst net bytes decoded sy ce
              input slot row H prepare network decode synsRead ignored find selected state full usable
              pure.1 pure.2.1 pure.2.2 (listenerTimestamp slot row selected state)
              inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
      · have nonSyn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
            seg.header.flags.syn = false := by
          rw [flags]
          change f.rst = true ∨ f.ack = true ∨ f.syn = false
          by_cases rst : f.rst = true
          · exact Or.inl rst
          · by_cases ack : f.ack = true
            · exact Or.inr (Or.inl ack)
            · exact Or.inr (Or.inr (Bool.eq_false_iff.mpr fun syn =>
                pure ⟨Bool.eq_false_iff.mpr rst, Bool.eq_false_iff.mpr ack, syn⟩))
        by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
        · exact arrive_transport_listen_non_syn_plus now proto dg src dst net bytes sy ce input decoded seg
            slot row H network decode synsRead ignored find selected state nonSyn
            (fun _ => room) receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
            below finishUnicast
        · by_cases reset : f.rst = false ∧ f.ack = true
          · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
            exact arrive_listen_reset_full_plus now proto dg
              src dst net bytes sy ce input decoded slot row H prepare network decode ignored find
              selected state full reset.1 reset.2 inputBytes below finishUnicast
          · refine arrive_transport_listen_non_syn_plus now proto dg src dst net bytes sy ce input decoded seg
              slot row H network decode synsRead ignored find selected state nonSyn
              ?_ receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
              below finishUnicast
            rw [flags]
            exact fun flagsReset => False.elim (reset flagsReset)
    | synSent slot row find selected state =>
      exact synSent sy slot row synsRead ignored find selected state
    | synReceived slot row find selected state =>
      exact synReceived sy slot row synsRead ignored find selected state
    | openData slot row find selected state =>
      exact openData sy slot row synsRead ignored find selected state
    | closing slot row find selected state =>
      exact closing sy slot row synsRead ignored find selected state
  · exact arrive_transport_ignored_plus now proto dg src dst net bytes sy ce input decoded seg H
      hostTime decode synsRead ignored receivedWire header inputBytes inputLocal broadcast sourceValid
      pairNet below finishUnicast

/-- Dispatch any `.Upward (.Transport proto dg)` arrival over `TcpTopInvPlus` into:
- group decoded arrival (discharged via `arrive_transport_group_plus`),
- group decode-error arrival (discharged via `arrive_transport_discarded_same_plus`),
- unicast decode-error arrival (`discardedUnicast`),
- unicast decoded arrival (dispatched through `arrive_transport_decoded_plus`). -/
theorem arrive_transport_of_decoded_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (H : TcpTopInvPlus mem laws config key host log events)
    (discardedUnicast : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
      (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
      (∀ event ∈ toHostLog log, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes key).clock log now) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net))) →
      tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
      (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem host net bytes sy true now
         else Tcp.take mem host net bytes sy now) = ok (r, s') →
        (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
      ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)))
    (decoded : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (d : fictionet_proto_tcp.segment.Decoded),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key host log events now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨src, dst, net, bytes, sy, ce, input, addresses, network, datagram,
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨read, decode, decodedWire⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
  obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem host now
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  cases read with
  | Ok d =>
    cases group : input.facts.broadcastDestination with
    | false =>
      exact decoded src dst net bytes d addresses network datagram decode (broadcast.symm.trans group)
    | true =>
      obtain ⟨seg, received, _, _⟩ := decodedWire
      have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact received
      exact arrive_transport_group_plus now eff proto dg src dst net bytes input seg H effVal
        hostTime (clockOnly host now eff group clock) group inputBytes inputLocal pairNet below wire
  | Err e =>
    have reason : TcpSegmentRfc.errOf e = decodeErrorOf e := by cases e <;> rfl
    have wire : Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf e)) := by
      rw [← reason]
      have checked := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Err e) decode
      cases net <;> exact checked
    cases group : input.facts.broadcastDestination with
    | false =>
      exact discardedUnicast src dst net bytes sy ce input e hostTime decode inputBytes inputLocal
        pairNet below wire (fun r s' => finish host s' now r group)
    | true =>
      exact arrive_transport_discarded_same_plus now eff proto dg src dst net bytes input e H effVal
        hostTime (clockOnly host now eff group clock) inputBytes inputLocal pairNet below wire

/-- Drop-in `recordsPreserved_arrive_of_leaves` matching the exact signature of
`RecordsPreserved.arrive` (`TcpLayer/Top/Assembly/Discharges.lean:4235-4241`), routing every
arrival input `b : Bl` across all non-active arms and leaving only the active connection/ICMP
leaves parameterized. -/
theorem recordsPreserved_arrive_of_leaves
    (prepare : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem laws config key s l h →
      0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (listenerTimestamp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopInvPlus mem laws config key s l h →
      ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
        RowsInv mem laws config key s cs l →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId slot row))
    (icmp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)),
      TcpTopInvPlus mem laws config key s l h →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Error p e)))
    (discardedUnicast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
      (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
      TcpTopInvPlus mem laws config key s l h →
      (∀ event ∈ toHostLog l, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes key).clock l now) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net))) →
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
      (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem s net bytes sy true now
         else Tcp.take mem s net bytes sy now) = ok (r, s') →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)))
    (listenSynUsable : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .Listen →
      (Flags.ofNat decoded.fields.flags.val).rst = false →
      (Flags.ofNat decoded.fields.flags.val).ack = false →
      (Flags.ofNat decoded.fields.flags.val).syn = true →
      ListenSynMssUsable row decoded →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)))
    (synSent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)))
    (synReceived : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)))
    (openData : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → IsOpenDataState row.state →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)))
    (closing : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → IsClosingState row.state →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key s l h →
      (∀ p pn, b ≠ .ProbeDue p pn) →
      (∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv},
        TcpTopRel mem laws config key s' l' h' →
        s'.rows = s.rows →
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
          RowsInv mem laws config key s' cs' l' ∧
          NotBeforeInv mem laws s' cs' l' ∧
          DueInv mem laws s' cs' l' ∧
          RecordsInv laws s' cs') →
      ArriveOblPlus mem laws config key s l h now b := by
  intro s l h now b H hnotProbe _
  cases b with
  | ProbeDue p pn => exact False.elim (hnotProbe p pn rfl)
  | Upward up =>
    cases up with
    | Error p e => exact icmp now p e H
    | Transport proto dg =>
      refine arrive_transport_of_decoded_plus now proto dg H
        (fun src dst net bytes sy ce input decErr =>
          discardedUnicast now proto dg src dst net bytes sy ce input decErr H)
        (fun src dst net bytes d addresses network datagram decode unicast => ?_)
      exact arrive_transport_decoded_plus now proto dg src dst net bytes d H
        addresses network datagram decode unicast
        (prepare now H) (listenerTimestamp H)
        (listenSynUsable now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (synSent now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (synReceived now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (openData now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (closing now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)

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
#print axioms recordsInv_step_named
#print axioms recordsInv_gone_named
#print axioms recordsInv_of_closed_or_listen
#print axioms witness_of_rows_clock_rep
#print axioms tcpTopRel_of_owed_view_eq_with
#print axioms witness_of_non_conn_ev
#print axioms step_host_reply_owe_with
#print axioms step_host_non_conn_with_rec_with
#print axioms rowRecords_replace_recv_buf
#print axioms lastRecords_replace_recv_buf
#print axioms recordsInv_replace_recv_buf
#print axioms tcpTopRel_replace_recv_buf_free_with
#print axioms arrive_transport_ignored_with
#print axioms arrive_transport_ignored_records
#print axioms arrive_transport_ignored_plus
#print axioms arrive_closed_port_untaken_records
#print axioms arrive_closed_port_untaken_plus
#print axioms arrive_transport_closed_with
#print axioms arrive_transport_closed_records
#print axioms arrive_transport_closed_plus
#print axioms replace_listen_row_now_with
#print axioms arrive_listen_reset_full_with
#print axioms arrive_listen_reset_full_records
#print axioms arrive_listen_reset_full_plus
#print axioms replace_listener_after_zero_mss_with
#print axioms arrive_transport_listener_zero_mss_records
#print axioms arrive_transport_listener_zero_mss_plus
#print axioms arrive_transport_listen_non_syn_with
#print axioms arrive_transport_listen_non_syn_records
#print axioms arrive_transport_listen_non_syn_plus
#print axioms selected_listener_dispatch_arrive
#print axioms arrive_listener_zero_mss_full_records
#print axioms arrive_listener_zero_mss_full_plus
#print axioms rowSackCong_accept_syn
#print axioms rowPathCong_accept_syn
#print axioms rowRecovery_accept_syn
#print axioms rowReads_accept_syn
#print axioms rowRecords_accept_syn
#print axioms lastRecords_accept_syn
#print axioms recordsInv_accept_syn
#print axioms listenSynAcceptPlus
#print axioms arrive_listen_syn_usable_plus
#print axioms rowRecovery_synSent_drop
#print axioms rowReads_synSent_drop
#print axioms rowRecords_synSent_drop
#print axioms lastRecords_synSent_drop
#print axioms recordsInv_synSent_drop
#print axioms arrive_transport_target
#print axioms arrive_transport_decoded_plus
#print axioms arrive_transport_of_decoded_plus
#print axioms recordsPreserved_arrive_of_leaves

end TcpLayerTopRowsInvPlusArrive
