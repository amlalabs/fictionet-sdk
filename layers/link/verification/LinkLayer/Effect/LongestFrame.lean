import FictionetLayerLink
import Library

/-! # `Link::longest_frame` and the Ethernet decode `arrive` runs

`Link::longest_frame` is the longest frame the link takes: the envelope
capacity (`ENVELOPE`, 1996 octets, IEEE 802.3 clause 3.2.7) or the link
header plus the device MTU, whichever is larger (#439: a link receives what
it advertises). `arrive` decodes each Ethernet frame with
`ethernet::decode_up_to` at that length; `decodeAt` names the two calls.

* `longest_frame_ok`: on a device MTU of at most 65535 octets the call
  answers `max 1996 (14 + device_mtu)`.
* `longest_frame_envelope`: whatever it answers is at least 1996.
* `decodeAt_inv`, `decodeAt_of`, `decodeAt_up_to`: `decodeAt` against its
  two calls. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- `arrive`'s decode of an Ethernet frame: `decode_up_to` at the link's
`longest_frame`. -/
def decodeAt {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (bytes : Slice U8) :
    Result (core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error) := do
  let l ← Link.longest_frame mem s
  fictionet_proto_link.ethernet.decode_up_to bytes l

theorem longest_frame_ok {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (h : s.device_mtu.val ≤ 65535) :
    ∃ l, Link.longest_frame mem s = ok l ∧ l.val = max 1996 (14 + s.device_mtu.val) := by
  unfold Link.longest_frame
  have hc : (UScalar.cast .Usize s.device_mtu).val = s.device_mtu.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .Usize s.device_mtu (by scalar_tac)
  have hHeader : HEADER.val = 14 := by simp [HEADER]
  have hEnvelope : ENVELOPE.val = 1996 := by simp [ENVELOPE]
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
  have hEnvelope : ENVELOPE.val = 1996 := by simp [ENVELOPE]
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

theorem decodeAt_inv {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (h : decodeAt mem s bytes = ok r) :
    ∃ l, Link.longest_frame mem s = ok l ∧ fictionet_proto_link.ethernet.decode_up_to bytes l = ok r :=
  Library.bind_ok_inv h

theorem decodeAt_of {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (hl : Link.longest_frame mem s = ok l)
    (h : fictionet_proto_link.ethernet.decode_up_to bytes l = ok r) :
    decodeAt mem s bytes = ok r := by
  unfold decodeAt
  rw [hl, Std.bind_ok, h]

theorem decodeAt_up_to {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {bytes : Slice U8} {l : Usize}
    {r : core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error}
    (hl : Link.longest_frame mem s = ok l) (h : decodeAt mem s bytes = ok r) :
    fictionet_proto_link.ethernet.decode_up_to bytes l = ok r := by
  obtain ⟨l', hl', hd⟩ := decodeAt_inv h
  rw [hl, ok.injEq] at hl'
  subst hl'
  exact hd

end LinkEffect
