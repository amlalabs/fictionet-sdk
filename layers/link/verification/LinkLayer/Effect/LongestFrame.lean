import FictionetLayerLink
import Library
import LinkLayer.Effect.Constants

/-! # `Link::longest_frame` and the Ethernet decode `arrive` runs

`Link::longest_frame` is the longest frame the link takes: the envelope
capacity (`ENVELOPE`, 1996 octets, IEEE 802.3 clause 3.2.7) or the link
header plus the device MTU, whichever is larger (a link receives what
it advertises). `arrive` decodes each Ethernet frame with
`ethernet::decode_up_to`: a frame past the envelope at `longest_frame`, any
other at the envelope (`longestAt`), so a frame within the envelope never
reads the device MTU; `decodeAt` names the calls.

* `longest_frame_ok`: on a device MTU of at most 65535 octets the call
  answers `max 1996 (14 + device_mtu)`.
* `longest_frame_envelope`: whatever it answers is at least 1996.
* `decode_up_to_within`: a frame no longer than either bound decodes the
  same at both.
* `decodeAt_eq`: whenever `longest_frame` answers, `decodeAt` is the decode
  at that length.
* `decodeAt_inv`, `decodeAt_of_at`, `decodeAt_of`, `decodeAt_up_to`,
  `decodeAt_of_within`: `decodeAt` against its calls. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The length `arrive` decodes an Ethernet frame up to: the link's
`longest_frame` for a frame past the envelope, the envelope otherwise. -/
def longestAt {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (bytes : Slice U8) : Result Usize :=
  if Slice.len bytes > ENVELOPE then Link.longest_frame mem s else ok ENVELOPE

/-- `arrive`'s decode of an Ethernet frame: `decode_up_to` at `longestAt`. -/
def decodeAt {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (bytes : Slice U8) :
    Result (core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error) := do
  let l ← longestAt mem s bytes
  fictionet_proto_link.ethernet.decode_up_to bytes l

theorem longest_frame_ok {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (h : s.device_mtu.val ≤ 65535) :
    ∃ l, Link.longest_frame mem s = ok l ∧ l.val = max 1996 (14 + s.device_mtu.val) := by
  unfold Link.longest_frame
  have hc : (UScalar.cast .Usize s.device_mtu).val = s.device_mtu.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .Usize s.device_mtu (by scalar_tac)
  have hHeader : HEADER.val = 14 := by simp [LinkEffect.header_eq]
  have hEnvelope : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
  obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := HEADER) (y := UScalar.cast .Usize s.device_mtu)
      (by rw [hc, hHeader]; scalar_tac))
  rw [hc, hHeader] at hjv
  simp only [lift, Std.bind_ok, hj]
  split
  · rename_i hgt
    have hg : ENVELOPE.val < j.val := hgt
    exact ⟨j, rfl, by omega⟩
  · rename_i hle
    have hg : ¬ ENVELOPE.val < j.val := hle
    exact ⟨ENVELOPE, rfl, by omega⟩

theorem longest_frame_envelope {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) {l : Usize}
    (h : Link.longest_frame mem s = ok l) : 1996 ≤ l.val := by
  have hEnvelope : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
  unfold Link.longest_frame at h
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

theorem decode_up_to_within (bytes : Slice U8) (a b : Usize)
    (ha : bytes.val.length ≤ a.val) (hb : bytes.val.length ≤ b.val) :
    fictionet_proto_link.ethernet.decode_up_to bytes a =
      fictionet_proto_link.ethernet.decode_up_to bytes b := by
  have ha' : ¬ Slice.len bytes > a := by
    show ¬ a.val < bytes.val.length
    omega
  have hb' : ¬ Slice.len bytes > b := by
    show ¬ b.val < bytes.val.length
    omega
  simp only [fictionet_proto_link.ethernet.decode_up_to, ha', hb', ↓reduceIte]

theorem longestAt_envelope {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize} (h : longestAt mem s bytes = ok l) : 1996 ≤ l.val := by
  have hEnvelope : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
  unfold longestAt at h
  split at h
  · exact longest_frame_envelope mem s h
  · rw [ok.injEq] at h
    subst h
    omega

theorem decodeAt_eq {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize} (hl : Link.longest_frame mem s = ok l) :
    decodeAt mem s bytes = fictionet_proto_link.ethernet.decode_up_to bytes l := by
  have hEnvelope : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
  have hlv := longest_frame_envelope mem s hl
  unfold decodeAt longestAt
  by_cases hb : Slice.len bytes > ENVELOPE
  · rw [ite_eq_left hb, hl, Std.bind_ok]
  · rw [ite_eq_right hb, Std.bind_ok]
    have hb' : ¬ ENVELOPE.val < bytes.val.length := hb
    exact decode_up_to_within bytes ENVELOPE l (by omega) (by omega)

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

theorem decodeAt_of {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (hl : Link.longest_frame mem s = ok l)
    (h : fictionet_proto_link.ethernet.decode_up_to bytes l = ok r) :
    decodeAt mem s bytes = ok r := by
  rw [decodeAt_eq hl, h]

theorem decodeAt_up_to {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (hl : Link.longest_frame mem s = ok l) (h : decodeAt mem s bytes = ok r) :
    fictionet_proto_link.ethernet.decode_up_to bytes l = ok r := by
  rw [← decodeAt_eq hl]
  exact h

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
