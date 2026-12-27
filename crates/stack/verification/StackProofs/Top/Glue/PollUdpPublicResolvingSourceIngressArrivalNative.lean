import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Effect.Arrive
import UdpLayer.Top.SendQueue
import UdpLayer.Inv.Sim

/-! # What one native UDP arrival did to the receive queues

`UdpArrivalFate` reads it from the returned call. A datagram goes last on one
row's receive queue, or it is dropped, and then the reason is one of three: it is
no valid UDP datagram, no row takes it, or the queue of the row that takes it has
no room. A valid one is dropped only for the last two (`not_bad`). Nothing else of
the UDP state changes but the stored path report. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev rowsAf (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A datagram put on row `slot`'s receive queue: its addresses, its remote port,
its entry with the specific destination, the checksum and the length of its IP
options, and its octets, options first. -/
structure UdpRxGain where
  slot : Usize
  remote : addresses.Address
  local_ : addresses.Address
  port : U16
  entry : Entry
  octets : List U8

/-- The gain an entry `m` over the octets `pay` is. -/
def UdpRxGain.of (slot : Usize) (pay : List U8) (m : Meta) : UdpRxGain :=
  ⟨slot, m.remote, m.local, m.port, m.entry, octetsOf pay m⟩

/-- What UDP read in the IP record `d` before it looked at a queue: the addresses,
the UDP datagram `whole` that its length field names, both ports, the specific
destination, the checksum and the IP options. -/
structure UdpRecordRead (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : addresses.Address) (whole options : Slice U8) (port to_ : U16)
    (specific : Option addresses.Address) (checksum : Checksummed) : Prop where
  valid : ∃ bytes d1, UdpEffect.TakeValid d source destination bytes d1 whole ∧ UdpEffect.TakePorts d1 port to_
  specific_ : UdpEffect.SpecificRun destination d specific
  prep : UdpEffect.QueueArrivalPrep d whole options checksum

/-- The search for a row that takes a datagram from `source` and `port` to port
`to_`. One that IP handed up for an address being acquired goes to a row that
acquires, and to no other. -/
inductive UdpRowSearch (mem : memory.Memory UM U P Rows Addr) (s : UdpState)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (source : addresses.Address) (port to_ : U16)
    (specific : Option addresses.Address) (found : Option Usize) : Prop where
  | bound (plain : fictionet_layer_udp.acquiring d.specific = ok false)
      (find : UdpEffect.FindRun mem s to_ specific source port found) :
      UdpRowSearch mem s d source port to_ specific found
  | acquiring (asked : fictionet_layer_udp.acquiring d.specific = ok true)
      (find : UdpEffect.FindAcquiringRun mem s to_ found) : UdpRowSearch mem s d source port to_ specific found

/-- The record carries no valid UDP datagram: the header does not parse, the
checksum is wrong, or the source is no address a datagram may come from. -/
inductive UdpRecordBad (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop where
  | header {source destination : addresses.Address} {bytes : Slice U8} {why : fictionet_proto_udp.datagram.Refusal}
      (decode : UdpEffect.TakeDecode d source destination bytes (.Err why)) : UdpRecordBad d
  | checksum {source destination : addresses.Address} {bytes whole : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram}
      (decode : UdpEffect.TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
        { «end» := Slice.len d1.octets } = ok whole)
      (wrong : UdpEffect.ChecksumOkRun source destination whole false) : UdpRecordBad d
  | source {source destination : addresses.Address} {bytes : Slice U8} {d1 : fictionet_proto_udp.datagram.Datagram}
      (decode : UdpEffect.TakeDecode d source destination bytes (.Ok d1))
      (invalid : UdpEffect.SourceInvalidRun source d true) : UdpRecordBad d

/-- No row takes the valid datagram in `d`, and what UDP answers: nothing when no
error may answer it or an address is being acquired, port unreachable otherwise. -/
inductive UdpNoRow (mem : memory.Memory UM U P Rows Addr) (s : UdpState)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) : UdpEffect.TakeArrival → Prop where
  | silent {source destination : addresses.Address} {bytes whole : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {port to_ : U16} {specific : Option addresses.Address}
      (valid : UdpEffect.TakeValid d source destination bytes d1 whole) (ports : UdpEffect.TakePorts d1 port to_)
      (found : UdpEffect.SpecificRun destination d specific)
      (search : UdpRowSearch mem s d source port to_ specific none)
      (unanswerable : UdpEffect.UnanswerableRun source destination d true) : UdpNoRow mem s d .Done
  | refused {source destination : addresses.Address} {bytes whole : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {port to_ : U16} {specific : Option addresses.Address}
      (valid : UdpEffect.TakeValid d source destination bytes d1 whole) (ports : UdpEffect.TakePorts d1 port to_)
      (found : UdpEffect.SpecificRun destination d specific)
      (search : UdpRowSearch mem s d source port to_ specific none)
      (answerable : UdpEffect.UnanswerableRun source destination d false) :
      UdpNoRow mem s d (.Refused (UdpBuild.portUnreachable d))
  | acquiring {source destination : addresses.Address} {bytes whole : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {port to_ : U16}
      (valid : UdpEffect.TakeValid d source destination bytes d1 whole) (ports : UdpEffect.TakePorts d1 port to_)
      (asked : fictionet_layer_udp.acquiring d.specific = ok true) (find : UdpEffect.FindAcquiringRun mem s to_ none) :
      UdpNoRow mem s d .Done

inductive UdpArrivalFate (mem : memory.Memory UM U P Rows Addr) (s : UdpState) :
    Bl → UdpEffect.TakeArrival → UdpState → Option UdpRxGain → Prop
  /-- `m` is now the last entry of row `slot`. Every entry before it has the octets
  it had. -/
  | queued {proto : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {source destination : addresses.Address} {whole options : Slice U8} {port to_ : U16}
      {specific : Option addresses.Address} {checksum : Checksummed}
      {slot : Usize} {sock : Socket U P} {back : Option (Socket U P) → Rows} {rx' : Queue U P}
      {es old : List Meta} {m : Meta} {met met' : Slice Meta} {pay pay' : Slice U8}
      (record : UdpRecordRead d source destination whole options port to_ specific checksum)
      (row : UdpRowSearch mem s d source port to_ specific (some slot))
      (access : (rowsAf mem).row_mut s.rows slot = ok (some sock, back))
      (before : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.rx es met pay)
      (after : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        rx' (old ++ [m]) met' pay')
      (older : old.map (UdpLayerTop.waitingOf pay'.val) = es.map (UdpLayerTop.waitingOf pay.val))
      (gain : UdpRxGain.of slot pay'.val m = ⟨slot, source, destination, port,
        .Datagram specific checksum (Slice.len options), options.val ++ whole.val.drop HEADER.val⟩)
      (datagram : DatagramAt m specific checksum (Slice.len options)) :
      UdpArrivalFate mem s (.Upward (.Transport proto d)) .Done
        { s with rows := back (some { sock with rx := rx' }) } (some (.of slot pay'.val m))
  /-- The row was found and its queue refused the datagram. -/
  | full {proto : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {source destination : addresses.Address} {whole options : Slice U8} {port to_ : U16}
      {specific : Option addresses.Address} {checksum : Checksummed}
      {slot : Usize} {sock : Socket U P} {back : Option (Socket U P) → Rows}
      {es : List Meta} {met : Slice Meta} {pay : Slice U8}
      (record : UdpRecordRead d source destination whole options port to_ specific checksum)
      (row : UdpRowSearch mem s d source port to_ specific (some slot))
      (access : (rowsAf mem).row_mut s.rows slot = ok (some sock, back))
      (queue : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.rx es met pay)
      (room : es ≠ [] ∨ pay.length < options.length + (whole.length - HEADER.val)) :
      UdpArrivalFate mem s (.Upward (.Transport proto d)) .Done { s with rows := back (some sock) } none
  | bad {proto : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)} (why : UdpRecordBad d) :
      UdpArrivalFate mem s (.Upward (.Transport proto d)) .Done s none
  | noRow {proto : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)} {answer : UdpEffect.TakeArrival}
      (why : UdpNoRow mem s d answer) : UdpArrivalFate mem s (.Upward (.Transport proto d)) answer s none
  /-- An ICMP error or a path notice: no datagram. An error may leave a path report. -/
  | control {record : Bl} {answer : UdpEffect.TakeArrival}
      {lesson : Option fictionet_interface_datagrams.TooBig}
      (other : ∀ proto d, record ≠ .Upward (.Transport proto d)) :
      UdpArrivalFate mem s record answer { s with too_big := lesson } none

/-- A valid datagram is not a bad one: UDP drops it only when no row takes it or
the row's queue is full. -/
theorem UdpRecordBad.not_valid {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {source destination : addresses.Address} {bytes whole : Slice U8} {d1 : fictionet_proto_udp.datagram.Datagram}
    (valid : UdpEffect.TakeValid d source destination bytes d1 whole) : ¬ UdpRecordBad d := by
  have same_ : ∀ {a b x r}, UdpEffect.TakeDecode d a b x r → a = source ∧ b = destination ∧ x = bytes ∧ r = .Ok d1 := by
    intro a b x r decode
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (decode.addrs.symm.trans valid.decode.addrs)
    obtain rfl := Library.ok_inj (decode.datagram.symm.trans valid.decode.datagram)
    exact ⟨rfl, rfl, rfl, Library.ok_inj (decode.read.symm.trans valid.decode.read)⟩
  rintro (decode | ⟨decode, trim, wrong⟩ | ⟨decode, invalid⟩)
  · cases (same_ decode).2.2.2
  · obtain ⟨rfl, rfl, rfl, eq⟩ := same_ decode
    cases eq
    obtain rfl := Library.ok_inj (trim.symm.trans valid.trim)
    cases Library.ok_inj ((UdpEffect.checksum_ok_of_run wrong).symm.trans
      (UdpEffect.checksum_ok_of_run valid.checksum_run))
  · obtain ⟨rfl, rfl, rfl, _⟩ := same_ decode
    cases Library.ok_inj ((UdpEffect.source_invalid_of_run invalid).symm.trans
      (UdpEffect.source_invalid_of_run valid.source_run))

/-- A row a search found holds a socket. -/
private theorem UdpRowSearch.live {mem : memory.Memory UM U P Rows Addr} {s : UdpState}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {source : addresses.Address} {port to_ : U16}
    {specific : Option addresses.Address} {slot : Usize}
    (search : UdpRowSearch mem s d source port to_ specific (some slot)) :
    ∃ sock, (rowsAf mem).row s.rows slot = ok (some sock) := by
  cases search with
  | bound _ find => cases find with | mk _ loop => cases loop with
    | hit _ _ _ at_ => cases at_ with | found row => exact ⟨_, row⟩
  | acquiring _ find => cases find with
    | on _ _ loop => cases loop with
      | hit _ _ _ at_ => cases at_ with | found row => exact ⟨_, row⟩

/-- The octets after the UDP header, as `queue_arrival` slices them. -/
private theorem after_header {whole payload : Slice U8}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) whole
      { start := HEADER } = ok payload) : payload.val = whole.val.drop HEADER.val := by
  have inside : HEADER.val ≤ whole.length := by
    by_contra past
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index, past] at run
  obtain ⟨_, same_, value, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ({ start := HEADER } : core.ops.range.RangeFrom Usize) whole inside)
  obtain rfl := Library.ok_inj (same_.symm.trans run)
  exact value

/-- A datagram UDP queues on a row it found. -/
private theorem queue_arrival_fate {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {s next : UdpState} {proto : U8} {slot : Usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {source destination : addresses.Address} {bytes whole : Slice U8} {d1 : fictionet_proto_udp.datagram.Datagram}
    {port to_ : U16} {specific : Option addresses.Address}
    (reads : ∀ slot sock, (rowsAf mem).row s.rows slot = ok (some sock) → ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.rx es met pay)
    (valid : UdpEffect.TakeValid d source destination bytes d1 whole) (ports : UdpEffect.TakePorts d1 port to_)
    (found : UdpEffect.SpecificRun destination d specific)
    (search : UdpRowSearch mem s d source port to_ specific (some slot))
    (run : UdpEffect.QueueArrivalRun mem s slot d whole (source, destination) port specific next) :
    ∃ gain, UdpArrivalFate mem s (.Upward (.Transport proto d)) .Done next gain := by
  cases run with
  | empty _ row =>
    obtain ⟨_, live⟩ := search.live
    obtain ⟨_, _, read, access⟩ := storage.rows.1 s.rows slot
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (access.symm.trans row)
    cases Library.ok_inj (read.symm.trans live)
  | @queued options c sock back _ q prep row push =>
    obtain ⟨_, _, read, access⟩ := storage.rows.1 s.rows slot
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.symm.trans row)
    obtain ⟨es, met, pay, view⟩ := reads slot sock read
    cases push with
    | @mk payload b _ slice push =>
      have tail := after_header slice
      have called := UdpEffect.queue_push_parts_of_run push
      obtain ⟨b', q', out⟩ := push_view _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
        (UdpLayerRfc.Lawful.of_chain storage.payload) view
        (UdpBuild.queueMeta destination source port 0#usize 0#usize (.Datagram specific c (Slice.len options)))
        options payload
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (out.call.symm.trans called)
      have record : UdpRecordRead d source destination whole options port to_ specific c :=
        ⟨⟨_, _, valid, ports⟩, found, prep⟩
      cases b' with
      | false =>
        obtain ⟨rfl, why⟩ := out.full rfl
        have size : payload.length = whole.length - HEADER.val := by
          simp only [Slice.length, tail, List.length_drop]
        exact ⟨none, .full record search row view (by rw [← size]; exact why)⟩
      | true =>
        obtain ⟨place, done⟩ := out.queued rfl
        have gain := congrArg (UdpRxGain.mk slot source destination port
          (.Datagram specific c (Slice.len options))) (done.reads.trans (congrArg (options.val ++ ·) tail))
        have fits : (Slice.len options).val ≤ place.len.val := by rw [done.len_val, slice_len_val]; omega
        have older : (es.map (moved place.gap)).map (UdpLayerTop.waitingOf place.octets.val) =
            es.map (UdpLayerTop.waitingOf pay.val) := by
          rw [List.map_map]
          refine List.map_congr_left fun e he => ?_
          show UdpLayerTop.Waiting.mk _ _ _ _ _ _ = UdpLayerTop.Waiting.mk _ _ _ _ _ _
          rw [done.keeps e he]
          rfl
        exact ⟨_, .queued record search row view done.view older gain ⟨rfl, fits⟩⟩

/-- Every returned arrival, for every record of IP. -/
theorem udp_arrival_fate_of_run {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {s next : UdpState} {now : U64} {record : Bl} {answer : UdpEffect.TakeArrival}
    (reads : ∀ slot sock, (rowsAf mem).row s.rows slot = ok (some sock) → ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.rx es met pay)
    (run : (UdpTakes mem).arrive s now record = ok (answer, next)) :
    ∃ gain, UdpArrivalFate mem s record answer next gain := by
  have effect := UdpEffect.arrive_to_run (now := now) run
  cases effect with
  | probe_due => exact ⟨none, .control (lesson := s.too_big) fun _ _ same_ => by cases same_⟩
  | error _ _ =>
    refine ⟨none, .control fun _ _ same_ => ?_⟩
    injection same_ with same_
    injection same_
  | transport take =>
    cases take with
    | acquiring_branch asked acquiring =>
      cases acquiring with
      | bad_header decode => exact ⟨none, .bad (.header decode)⟩
      | bad_checksum decode trim wrong => exact ⟨none, .bad (.checksum decode trim wrong)⟩
      | bad_source decode _ _ invalid => exact ⟨none, .bad (.source decode invalid)⟩
      | unmatched valid ports find => exact ⟨none, .noRow (.acquiring valid ports asked find)⟩
      | matched valid ports find queued =>
        cases queued with
        | mk found write => exact queue_arrival_fate storage reads valid ports found (.acquiring asked find) write
    | bad_header _ decode => exact ⟨none, .bad (.header decode)⟩
    | bad_checksum _ decode trim wrong => exact ⟨none, .bad (.checksum decode trim wrong)⟩
    | bad_source _ decode _ checks => exact ⟨none, .bad (.source decode checks.source_run)⟩
    | unmatched_silent plain valid lookup un =>
      exact ⟨none, .noRow (.silent valid lookup.ports lookup.spec_run (.bound plain lookup.find_run) un)⟩
    | unmatched_refused plain valid lookup un =>
      exact ⟨none, .noRow (.refused valid lookup.ports lookup.spec_run (.bound plain lookup.find_run) un)⟩
    | matched plain valid lookup write =>
      exact queue_arrival_fate storage reads valid lookup.ports lookup.spec_run (.bound plain lookup.find_run) write

#print axioms UdpRecordBad.not_valid
#print axioms udp_arrival_fate_of_run

end StackGlue.Poll
