import DnsEngine.Top.Loaded.Answer

/-! # A small program

It loads the zone `a.` and an address at its origin, and it has a query for the addresses of `a.`. The wrong servers fail it, and the server
that runs passes it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.Example

/-- The first 512 octets of `bytes`, as the program has them. -/
def octets (bytes : Dns.Bytes) : Slice U8 :=
  Slice.from ((bytes.take 512).map fun b => ⟨b.toBitVec⟩) (by rw [List.length_map, List.length_take]; scalar_tac)

theorem wireOf_octets (bytes : Dns.Bytes) : wireOf (octets bytes).val = bytes.take 512 := by
  simp [octets, wireOf, Function.comp_def]

theorem octets_length (bytes : Dns.Bytes) : (octets bytes).length = min 512 bytes.length := by simp [octets]

theorem rustSlice_octets (bytes : Dns.Bytes) : RustSlice (octets bytes) := by
  rw [RustSlice, octets_length]; scalar_tac

/-- A buffer of 512 octets. -/
theorem a_buffer : ∃ buffer : Slice U8, RustSlice buffer ∧ buffer.length = 512 :=
  ⟨octets (List.replicate 512 0), rustSlice_octets _, by rw [octets_length, List.length_replicate, Nat.min_self]⟩

/-- `a.` -/
def origin : names.Name where
  len := 3#u8
  wire := Array.make 255#usize ([1#u8, 97#u8] ++ List.replicate 253 0#u8) (by decide +kernel)

theorem origin_named : IsName origin [[97]] where
  valid := by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength]
  flat := by decide +kernel

theorem origin_ok : NameOk origin := ⟨_, origin_named⟩

/-- `*.a.` -/
def star : names.Name where
  len := 5#u8
  wire := Array.make 255#usize ([1#u8, 42#u8, 1#u8, 97#u8] ++ List.replicate 251 0#u8) (by decide +kernel)

theorem star_ok : NameOk star :=
  ⟨[[42], [97]], by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength], by decide +kernel⟩

def zone : responder.store.Zone where
  origin := origin
  «class» := 1#u16
  soa := { primary := origin, mailbox := origin, serial := 1#u32, refresh_s := 1#u32, retry_s := 1#u32, expire_s := 1#u32,
           minimum_s := 1#u32 }
  soa_ttl_s := 60#u32
  name_server := origin
  name_server_ttl_s := 60#u32

/-- The address 192.0.2.`last` for `a.` -/
def host (ttl_s : U32) (last : U8) : records.Record where
  owner := origin
  ttl_s := ttl_s
  data := .A ⟨Array.make 4#usize [192#u8, 0#u8, 2#u8, last]⟩

/-- Room for this program. -/
def room : responder.Limits where
  zones := 1#usize
  records := 4#usize
  blocked := 1#usize
  octets := 100#usize
  reply_records := 1#usize

/-- The query for the addresses of `a.`, with the ID 7. -/
def question : Dns.Message where
  header := { id := 7, qr := false, opcode := 0, aa := false, tc := false, rd := false, ra := false, z := 0, rcode := 0 }
  question := [{ qname := [[97]], qtype := 1, qclass := 1 }]
  answer := []
  authority := []
  additional := []

theorem question_read : Dns.decodeLenient (wireOf (octets (Dns.Encode.message question)).val) = .ok question := by
  rw [wireOf_octets]
  decide +kernel

theorem addresses_loaded : addressesAt [[97]] [host 60#u32 1#u8] = (addressRecord (host 60#u32 1#u8)).toList := by
  have named : nameOf origin = [[97]] := by decide +kernel
  simp [addressesAt, addressRecord, addressOf, host, named, Dns.Name.Equiv, addOnce]

/-- The reply that the statement asks for. -/
def right : Dns.Bytes := Dns.Encode.message (replyTo question (addressRecord (host 60#u32 1#u8)).toList)

/-- A server that answers what was loaded gives that reply. -/
theorem right_asked {S : Type} {server : Calls S} (meets : AnswersWhatWasLoaded server) {handle : responder.ZoneId} {s : S}
    (loaded : Loaded server 1 zone handle [host 60#u32 1#u8] s) {out : Slice U8} (isOut : RustSlice out) (room : out.length = 512) :
    ∃ length s' out', server.answer s .Udp (octets (Dns.Encode.message question)) out .Never = ok (.Reply length, s', out') ∧
      wireOf (out'.val.take length.val) = right := by
  have short : right.length ≤ 512 := by decide +kernel
  have meets := meets loaded rfl (rustSlice_octets _) isOut (ask := .Never) question_read ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [addresses_loaded] at meets
  exact meets (by decide +kernel) (by decide +kernel) (by simp [Delegated, IsNs, host]) short (room ▸ short)

end DnsLoaded.Example
