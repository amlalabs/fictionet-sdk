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

/-- A question for `name` (type and class `0` unless given). -/
@[simp] def question («name» : names.Name) (qtype : U16 := 0#u16) (qclass : U16 := 0#u16) :
    Question :=
  { «name», qtype, qclass }

/-- A responder configuration offering `udp_payload` octets over UDP, with replies of
at most `udp_reply_bytes`. -/
@[simp] def responderConfig (udp_payload : U16 := 512#u16)
    (udp_reply_bytes : U16 := 1232#u16) : responder.Config :=
  { udp_payload, udp_reply_bytes }

/-- The responder's six arenas. -/
@[simp] def arenas {M Z R B O S X : Type} (zones : Z) (records : R) (blocked : B) (octets : O)
    (stage : S) (sections : X) : responder.Arenas M Z R B O S X :=
  { zones, records, blocked, octets, stage, sections }

/-- A responder over `arenas` with encoder scratch `scratch`: nothing stored
unless given. -/
@[simp] def server {M Z R B O S X : Type} (arenas : responder.Arenas M Z R B O S X)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (config : responder.Config := responderConfig)
    (zones_len : Usize := 0#usize) (records_len : Usize := 0#usize) (blocked_len : Usize := 0#usize)
    (octets_len : Usize := 0#usize) :
    responder.Server M Z R B O S X :=
  { zones_len, records_len, blocked_len, octets_len, config, arenas, scratch }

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
