import Library
import FictionetLayerLink

/-! # `Link::header_to`, the one place proofs read it

`header_to` answers the link's one decision (`Link::decide`) for IP's
datagram to its next hop with the destination link address in place of the
header's `Device`; the fused stack plans its Ethernet frame from it. With
the header now and an IPv4 neighbour place read, it remembers the place
(`remember_neighbour`), as `destination_for_send` does; it changes nothing
else.

`header_to_effect` states a run as `HeaderToRun`. It is the only proof that
unfolds `Link.header_to`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- What `header_to` answers. -/
abbrev SendingTo := fictionet_core.layer.Sending (Std.Array U8 6#usize)
  fictionet_interface_datagrams.SendRefusal

/-- The header `hd` with the destination `mac` in place of its `Device`. -/
def headerTo (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (mac : Std.Array U8 6#usize) : fictionet_core.layer.Header (Std.Array U8 6#usize) :=
  { len := hd.len, requested := mac, least := hd.least }

/-- The effect relation of `header_to`. -/
inductive HeaderToRun (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32) :
    SendingTo × Link M A N O N6 R6 D6 Ow OU → Prop
  /-- The header now, no neighbour place read: the link unchanged. -/
  | nowKept {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
      {mac : Std.Array U8 6#usize} {slot : Usize}
      (decide : Link.decide mem s rq = ok (.Now hd, mac, slot))
      (noPlace : slot = core.num.Usize.MAX) :
      HeaderToRun s rq (.Now (headerTo hd mac), s)
  /-- The header now from the IPv4 neighbour place `slot`: remembered. -/
  | nowRemembered {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
      {mac : Std.Array U8 6#usize} {slot : Usize} {s' : Link M A N O N6 R6 D6 Ow OU}
      (decide : Link.decide mem s rq = ok (.Now hd, mac, slot))
      (place : slot ≠ core.num.Usize.MAX)
      (remember : Link.remember_neighbour mem s slot = ok s') :
      HeaderToRun s rq (.Now (headerTo hd mac), s')
  /-- Later: the link unchanged. -/
  | later {mac : Std.Array U8 6#usize} {slot : Usize}
      (decide : Link.decide mem s rq = ok (.Later, mac, slot)) :
      HeaderToRun s rq (.Later, s)
  /-- Never, for `why`: the link unchanged. -/
  | never {why : fictionet_interface_datagrams.SendRefusal} {mac : Std.Array U8 6#usize} {slot : Usize}
      (decide : Link.decide mem s rq = ok (.Never why, mac, slot)) :
      HeaderToRun s rq (.Never why, s)

/-- The body when `decide` answers the header now. -/
private theorem header_to_now {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {mac : Std.Array U8 6#usize} {slot : Usize}
    (decided : Link.decide mem s rq = ok (.Now hd, mac, slot)) :
    Link.header_to mem s rq =
      (if (slot != core.num.Usize.MAX) = true then do
        let s' ← Link.remember_neighbour mem s slot
        ok ((.Now (headerTo hd mac) : SendingTo), s')
      else ok ((.Now (headerTo hd mac) : SendingTo), s)) := by
  unfold Link.header_to
  rw [decided, Std.bind_ok]
  rfl

/-- The body when `decide` answers later. -/
private theorem header_to_later {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {mac : Std.Array U8 6#usize} {slot : Usize}
    (decided : Link.decide mem s rq = ok (.Later, mac, slot)) :
    Link.header_to mem s rq = ok (.Later, s) := by
  unfold Link.header_to
  rw [decided, Std.bind_ok]
  rfl

/-- The body when `decide` answers never. -/
private theorem header_to_never {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {why : fictionet_interface_datagrams.SendRefusal} {mac : Std.Array U8 6#usize} {slot : Usize}
    (decided : Link.decide mem s rq = ok (.Never why, mac, slot)) :
    Link.header_to mem s rq = ok (.Never why, s) := by
  unfold Link.header_to
  rw [decided, Std.bind_ok]
  rfl

theorem header_to_to_run {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {r : SendingTo × Link M A N O N6 R6 D6 Ow OU} (h : Link.header_to mem s rq = ok r) :
    HeaderToRun mem s rq r := by
  have h' := h
  unfold Link.header_to at h'
  obtain ⟨⟨answer, mac, slot⟩, decided, -⟩ := Library.bind_ok_inv h'
  cases answer with
  | Now hd =>
    rw [header_to_now mem decided] at h
    by_cases noPlace : slot = core.num.Usize.MAX
    · have cond : (slot != core.num.Usize.MAX) = false := by simp [noPlace]
      rw [cond] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact .nowKept decided noPlace
    · have cond : (slot != core.num.Usize.MAX) = true := by simpa using noPlace
      rw [cond] at h
      simp only [↓reduceIte] at h
      obtain ⟨s', remember, h⟩ := Library.bind_ok_inv h
      cases Result.ok_injective h
      exact .nowRemembered decided noPlace remember
  | Later =>
    rw [header_to_later mem decided] at h
    cases Result.ok_injective h
    exact .later decided
  | Never why =>
    rw [header_to_never mem decided] at h
    cases Result.ok_injective h
    exact .never decided

theorem header_to_of_run {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {r : SendingTo × Link M A N O N6 R6 D6 Ow OU} (run : HeaderToRun mem s rq r) :
    Link.header_to mem s rq = ok r := by
  cases run with
  | @nowKept _ _ slot decided noPlace =>
    have cond : (slot != core.num.Usize.MAX) = false := by simp [noPlace]
    rw [header_to_now mem decided, cond]
    rfl
  | @nowRemembered _ _ slot _ decided place remember =>
    have cond : (slot != core.num.Usize.MAX) = true := by simpa using place
    rw [header_to_now mem decided, cond]
    simp only [↓reduceIte, remember, Std.bind_ok]
  | later decided => exact header_to_later mem decided
  | never decided => exact header_to_never mem decided

theorem header_to_effect (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (r : SendingTo × Link M A N O N6 R6 D6 Ow OU) :
    Link.header_to mem s rq = ok r ↔ HeaderToRun mem s rq r :=
  ⟨header_to_to_run mem, header_to_of_run mem⟩

end LinkEffect
