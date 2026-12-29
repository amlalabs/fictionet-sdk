import FictionetEngineDns

/-! # One builder per native record the check values use

The witnesses and refutations of the acceptance file run the code on
concrete values that no code builds. Each native record they need has one
builder here: a function taking the fields that matter, with every other
field a plain value (zero, `false`, `none`, an empty table). The check values
are written through these, so a field the Rust code adds changes the builder
of its record, not every check value. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsBuild

/-- A resolver configuration: every limit `0` and every table empty unless given. -/
@[simp] def config {P X : Usize} (work_limit : U32 := 0#u32) (max_retained : U64 := 0#u64)
    (max_lookups : U32 := 0#u32) (udp_receive : U16 := 0#u16) (udp_minimum : U32 := 0#u32)
    (no_history : U32 := 0#u32) (retry_limit : U32 := 0#u32) (tcp_wait : U64 := 0#u64)
    (server_idle : U64 := 0#u64) (sources : Array Endpoint P := Array.repeat P NO_ENDPOINT)
    (source_count : Usize := 0#usize) (excluded : Array U16 X := Array.repeat X 0#u16)
    (excluded_count : Usize := 0#usize) (unicast : Array Address P := Array.repeat P NO_ENDPOINT.address)
    (unicast_count : Usize := 0#usize) : Config P X :=
  { work_limit, max_retained, max_lookups, udp_receive, udp_minimum, no_history, retry_limit,
    tcp_wait, server_idle, sources, source_count, excluded, excluded_count, unicast,
    unicast_count }

/-- A question for `name` (type and class `0` unless given). -/
@[simp] def question («name» : names.Name) (qtype : U16 := 0#u16) (qclass : U16 := 0#u16) :
    Question :=
  { «name», qtype, qclass }

/-- A lookup request for `question`: handle `0`, no server, no deadline, EDNS
off, unless given. -/
@[simp] def lookup {S : Usize} (question : Question) (handle : U64 := 0#u64)
    (servers : Array Endpoint S := Array.repeat S NO_ENDPOINT) (server_count : Usize := 0#usize)
    (sources : Array Address S := Array.repeat S NO_ENDPOINT.address) (deadline : U64 := 0#u64)
    (tcp_first : Bool := false) (edns : EdnsMode := .Off) : Lookup S :=
  { handle, question, servers, server_count, sources, deadline, tcp_first, edns }

/-- A pending lookup of `request`, asking `current`: no attempt, no round, nothing
sent, nothing left, unless given. -/
@[simp] def pending {S A : Usize} (request : Lookup S) (current : names.Name)
    (attempts : Array Attempt A := Array.repeat A Attempt.ZERO) (attempt_count : Usize := 0#usize)
    (removed : U64 := 0#u64) (round : Array U8 S := Array.repeat S 0#u8)
    (round_count : Usize := 0#usize) (sent : Array Sent A := Array.repeat A Sent.ZERO)
    (sent_count : Usize := 0#usize) (udp_sends : Array U32 S := Array.repeat S 0#u32)
    (tcp_sends : Array U32 S := Array.repeat S 0#u32) (next : U64 := 0#u64)
    (server_next : Array U64 S := Array.repeat S 0#u64) (remaining : U32 := 0#u32)
    (tcp : Bool := false) (edns : Bool := false) (udp_size : U16 := 0#u16)
    (middle_size_tried : Bool := false) (preferred : Option U8 := none) : Pending S A :=
  { request, current, attempts, attempt_count, removed, round, round_count, sent, sent_count,
    udp_sends, tcp_sends, next, server_next, remaining, tcp, edns, udp_size, middle_size_tried,
    preferred }

/-- A slot table whose rows are `rows` (all `fill` unless given), `count` of
them in use in the slot order `order` (all `0` unless given). -/
@[simp] def slots {T : Type} {N : Usize} (fill : T) (rows : Array T N := Array.repeat N fill)
    (order : Array U16 N := Array.repeat N 0#u16) (count : Usize := 0#usize) : slots.Slots T N :=
  { rows, order, count }

/-- A queue of `N` slots holding `len` values from `head` (empty unless given). -/
@[simp] def queue (T : Type) (N : Usize) (slots : Array (Option T) N := Array.repeat N none)
    (head : Usize := 0#usize) (len : Usize := 0#usize) : fictionet_core.queue.Queue T N :=
  { slots, head, len }

/-- A resolver with configuration `config`, lookups `lookups` and output queue
`output`: clock `0`, no connection, no RTT, no credit, nothing drawn, unless
given. -/
@[simp] def dns {L S A C Q P X : Usize} (config : Config P X) (lookups : slots.Slots (Pending S A) L)
    (output : fictionet_core.queue.Queue Queued Q := queue Queued Q) (now : U64 := 0#u64)
    (connection_count : Usize := 0#usize) (opening_count : Usize := 0#usize)
    (client_credits : U64 := 0#u64) (draw : Option Draw := none)
    (server_idle : Option U64 := none)
    (rtts : slots.Slots Rtt 1024#usize := slots Rtt.ZERO)
    (connections : Array Connection C := Array.repeat C Connection.ZERO)
    (opening : Array Open C := Array.repeat C Open.ZERO) : Dns L S A C Q P X :=
  { now, connection_count, opening_count, client_credits, draw, server_idle, output, config,
    lookups, rtts, connections, opening }

/-- A message view over `octets`: its question section from `question_at` to
`question_end`, no record, unless given. -/
@[simp] def message {B : Type} {R : Usize} (octets : B) (question_at : U16 := 0#u16)
    (question_end : U16 := 0#u16) (records : Array message.Record R := Array.repeat R message.Record.ZERO)
    (answers : U16 := 0#u16) (authorities : U16 := 0#u16) (additionals : U16 := 0#u16) :
    message.Message B R :=
  { octets, question_at, question_end, records, answers, authorities, additionals }

/-- A responder configuration offering `udp_payload` octets over UDP, capped at
`nocookie_udp_bytes_max` for clients without a cookie. -/
@[simp] def responderConfig (udp_payload : U16 := 512#u16)
    (nocookie_udp_bytes_max : U16 := 1232#u16) : responder.Config :=
  { udp_payload, nocookie_udp_bytes_max }

/-- The responder's six arenas. -/
@[simp] def arenas {M Z R B O S X : Type} (zones : Z) (records : R) (blocked : B) (octets : O)
    (stage : S) (sections : X) : responder.Arenas M Z R B O S X :=
  { zones, records, blocked, octets, stage, sections }

/-- A responder over `arenas` with encoder scratch `scratch`: nothing stored
unless given. -/
@[simp] def server {M Z R B O S X : Type} (arenas : responder.Arenas M Z R B O S X)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (config : responder.Config := responderConfig)
    (zones_len : Usize := 0#usize) (records_len : Usize := 0#usize) (blocked_len : Usize := 0#usize)
    (octets_len : Usize := 0#usize) (truncate : responder.Truncate := .AsNeeded) :
    responder.Server M Z R B O S X :=
  { zones_len, records_len, blocked_len, octets_len, config, truncate, arenas, scratch }

/-- A responder reply: RCODE `0`, no flag, no question echoed, no record, no
OPT, nothing staged, and all RRsets for ANY, unless given. -/
@[simp] def reply (rcode : U16 := 0#u16) (aa : Bool := false) (echo : Bool := false)
    (qname_len : Usize := 0#usize) (qtype : U16 := 0#u16) (qclass : U16 := 0#u16)
    (answers : Usize := 0#usize) (authorities : Usize := 0#usize) (opt : Bool := false)
    (glue : Usize := 0#usize) (extra : Usize := 0#usize) (blocked : Bool := false)
    (staged : Usize := 0#usize) (any : responder.write.AnyAnswer := .All) :
    responder.write.Reply :=
  { rcode, aa, echo, qname_len, qtype, qclass, answers, authorities, opt, glue, extra, blocked,
    staged, any }

/-- Slices as their own arena: `as_ref` is the identity. -/
def sliceRef {T : Type} : core.convert.AsRef (Slice T) (Slice T) := ⟨fun x => ok x⟩

/-- Slices as their own arena, mutably: `as_mut` hands out the slice, and writing
back stores the slice written. -/
def sliceMut {T : Type} : core.convert.AsMut (Slice T) (Slice T) := ⟨fun x => ok (x, fun y => y)⟩

/-- The responder memory whose every arena is a slice: the memory the
witnesses use. -/
def sliceMemory : responder.Memory Unit (Slice responder.ZoneRow) (Slice responder.RecordRow)
    (Slice responder.BlockedRow) (Slice U8) (Slice U8)
    (Slice fictionet_proto_dns.dns_message.Record) :=
  { coreconvertAsRefSelf_ZonesSliceZoneRowInst := sliceRef
    coreconvertAsMutSelf_ZonesSliceZoneRowInst := sliceMut
    coreconvertAsRefSelf_RecordsSliceRecordRowInst := sliceRef
    coreconvertAsMutSelf_RecordsSliceRecordRowInst := sliceMut
    coreconvertAsRefSelf_BlockedSliceBlockedRowInst := sliceRef
    coreconvertAsMutSelf_BlockedSliceBlockedRowInst := sliceMut
    coreconvertAsRefSelf_OctetsSliceU8Inst := sliceRef
    coreconvertAsMutSelf_OctetsSliceU8Inst := sliceMut
    coreconvertAsRefSelf_StageSliceU8Inst := sliceRef
    coreconvertAsMutSelf_StageSliceU8Inst := sliceMut
    coreconvertAsRefSelf_SectionsSliceRecordInst := sliceRef
    coreconvertAsMutSelf_SectionsSliceRecordInst := sliceMut }

end DnsBuild
