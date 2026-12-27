import FictionetLayerLink
import Library
import LinkLayer.Effect.Constants

/-! # The longest frame `arrive` takes and its Ethernet decode

`Link::longest` is the longest frame taken behind a header of a given length:
the envelope capacity (`ENVELOPE`, 1996 octets, IEEE 802.3 clause 3.2.7) or the
header plus the device MTU, whichever is larger (a link receives what it
advertises). `arrive` decodes each Ethernet frame with `ethernet::decode_up_to`:
a frame past the envelope at `Link::longest` of its own header, which is four
octets longer when octets 12 and 13 are 81 00 (a VLAN tag is outside the MTU),
any other at the envelope (`longestAt`), so a frame within the envelope never
reads the device MTU; `decodeAt` names the calls.

* `longest_ok`: on a device MTU of at most 65535 octets the call answers
  `max 1996 (header + device_mtu)`.
* `longest_envelope`: whatever it answers is at least 1996.
* `longestAt_ok`, `longestAt_envelope`: the same of `longestAt`.
* `decodeAt_inv`, `decodeAt_of_at`, `decodeAt_of_within`: `decodeAt` against
  its calls. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The length `arrive` decodes an Ethernet frame up to: for a frame past the
envelope `Link::longest` behind its header, with or without a VLAN tag; the
envelope otherwise. -/
def longestAt {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (bytes : Slice U8) : Result Usize :=
  if Slice.len bytes > ENVELOPE then do
    let first ← Slice.index_usize bytes 12#usize
    let second ← Slice.index_usize bytes 13#usize
    let header ← if (first = 129#u8) && (second = 0#u8) then HEADER + 4#usize else ok HEADER
    Link.longest mem s header
  else ok ENVELOPE

/-- `arrive`'s decode of an Ethernet frame: `decode_up_to` at `longestAt`. -/
def decodeAt {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (bytes : Slice U8) :
    Result (core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error) := do
  let l ← longestAt mem s bytes
  fictionet_proto_link.ethernet.decode_up_to bytes l

theorem longest_ok {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) {header : Usize}
    (short : header.val ≤ 18) (h : s.device_mtu.val ≤ 65535) :
    ∃ l, Link.longest mem s header = ok l ∧ l.val = max 1996 (header.val + s.device_mtu.val) := by
  unfold Link.longest
  have hc : (UScalar.cast .Usize s.device_mtu).val = s.device_mtu.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .Usize s.device_mtu (by scalar_tac)
  have hEnvelope : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
  obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := header) (y := UScalar.cast .Usize s.device_mtu) (by rw [hc]; scalar_tac))
  rw [hc] at hjv
  simp only [lift, Std.bind_ok, hj]
  split
  · rename_i hgt
    have hg : ENVELOPE.val < j.val := hgt
    exact ⟨j, rfl, by omega⟩
  · rename_i hle
    have hg : ¬ ENVELOPE.val < j.val := hle
    exact ⟨ENVELOPE, rfl, by omega⟩

theorem longest_envelope {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) {header l : Usize}
    (h : Link.longest mem s header = ok l) : 1996 ≤ l.val := by
  have hEnvelope : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
  unfold Link.longest at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨j, -, h⟩ := Library.bind_ok_inv h
  split at h
  · rename_i hgt
    have hg : ENVELOPE.val < j.val := hgt
    rw [ok.injEq] at h
    subst h
    omega
  · rw [ok.injEq] at h
    subst h
    omega

theorem longestAt_ok {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (bytes : Slice U8)
    (h : s.device_mtu.val ≤ 65535) : ∃ l, longestAt mem s bytes = ok l := by
  unfold longestAt
  split
  · rename_i long
    have long : ENVELOPE.val < bytes.val.length := long
    rw [LinkEffect.envelope_eq] at long
    obtain ⟨first, hfirst, -⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 12#usize (by scalar_tac))
    obtain ⟨second, hsecond, -⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 13#usize (by scalar_tac))
    rw [hfirst, Std.bind_ok, hsecond, Std.bind_ok]
    split
    · obtain ⟨header, hheader, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := HEADER) (y := 4#usize) (by rw [LinkEffect.header_eq]; scalar_tac))
      rw [LinkEffect.header_eq] at value
      rw [hheader, Std.bind_ok]
      exact (longest_ok mem s (by scalar_tac) h).imp fun _ is => is.1
    · rw [Std.bind_ok]
      exact (longest_ok mem s (by rw [LinkEffect.header_eq]; scalar_tac) h).imp fun _ is => is.1
  · exact ⟨_, rfl⟩

theorem longestAt_envelope {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize} (h : longestAt mem s bytes = ok l) : 1996 ≤ l.val := by
  unfold longestAt at h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    exact longest_envelope mem s h
  · rw [ok.injEq] at h
    subst h
    simp [LinkEffect.envelope_eq]

theorem decodeAt_inv {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (h : decodeAt mem s bytes = ok r) :
    ∃ l, longestAt mem s bytes = ok l ∧ fictionet_proto_link.ethernet.decode_up_to bytes l = ok r :=
  Library.bind_ok_inv h

theorem decodeAt_of_at {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (hl : longestAt mem s bytes = ok l)
    (h : fictionet_proto_link.ethernet.decode_up_to bytes l = ok r) :
    decodeAt mem s bytes = ok r := by
  unfold decodeAt
  rw [hl, Std.bind_ok, h]

/-- A frame within the envelope decodes at the envelope, whatever the device
MTU. -/
theorem decodeAt_of_within {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (within : bytes.val.length ≤ 1996)
    (h : fictionet_proto_link.ethernet.decode_up_to bytes ENVELOPE = ok r) :
    decodeAt mem s bytes = ok r := by
  have hEnvelope : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
  have hb : ¬ Slice.len bytes > ENVELOPE := by
    show ¬ ENVELOPE.val < bytes.val.length
    omega
  unfold decodeAt longestAt
  rw [ite_eq_right hb, Std.bind_ok, h]

end LinkEffect
