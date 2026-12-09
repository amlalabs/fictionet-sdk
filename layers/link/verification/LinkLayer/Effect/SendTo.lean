import Library
import FictionetLayerLink

/-! # `Link::send_to`, the one place proofs read it

`send_to` answers the link's one decision (`Link::decide`) for an Ethernet
frame carrying IP's datagram to its next hop, with the destination link
address under `Now`; the fused stack plans its Ethernet frame from it. With
the header now and an IPv4 neighbour place read, it remembers the place
(`remember_neighbour`), as `destination_for_send` does; it changes nothing
else.

`send_to_effect` states a run as `SendToRun`. It is the only proof that
unfolds `Link.send_to`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `send_to`. -/
inductive SendToRun (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32) :
    SendTo × Link M A N O N6 R6 D6 Ow OU → Prop
  /-- The header now to `mac`, no neighbour place read: the link unchanged. -/
  | nowKept {len least : Usize} {mac : Std.Array U8 6#usize} {slot : Usize}
      (decide : Link.decide mem s rq = ok (.Now { len := len, requested := (mac, slot), least := least }))
      (noPlace : slot = core.num.Usize.MAX) :
      SendToRun s rq (.Now mac, s)
  /-- The header now to `mac` from the IPv4 neighbour place `slot`: remembered. -/
  | nowRemembered {len least : Usize} {mac : Std.Array U8 6#usize} {slot : Usize}
      {s' : Link M A N O N6 R6 D6 Ow OU}
      (decide : Link.decide mem s rq = ok (.Now { len := len, requested := (mac, slot), least := least }))
      (place : slot ≠ core.num.Usize.MAX)
      (remember : Link.remember_neighbour mem s slot = ok s') :
      SendToRun s rq (.Now mac, s')
  /-- Later: the link unchanged. -/
  | later (decide : Link.decide mem s rq = ok .Later) : SendToRun s rq (.Later, s)
  /-- Never, for `why`: the link unchanged. -/
  | never {why : fictionet_interface_datagrams.SendRefusal}
      (decide : Link.decide mem s rq = ok (.Never why)) :
      SendToRun s rq (.Never why, s)

/-- The body when `decide` answers the header now. -/
private theorem send_to_now {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {len least : Usize} {mac : Std.Array U8 6#usize} {slot : Usize}
    (decided : Link.decide mem s rq = ok (.Now { len := len, requested := (mac, slot), least := least })) :
    Link.send_to mem s rq =
      (if (slot != core.num.Usize.MAX) = true then do
        let s' ← Link.remember_neighbour mem s slot
        ok (SendTo.Now mac, s')
      else ok (SendTo.Now mac, s)) := by
  unfold Link.send_to
  rw [decided, Std.bind_ok]
  rfl

/-- The body when `decide` answers later. -/
private theorem send_to_later {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    (decided : Link.decide mem s rq = ok .Later) :
    Link.send_to mem s rq = ok (.Later, s) := by
  unfold Link.send_to
  rw [decided, Std.bind_ok]

/-- The body when `decide` answers never. -/
private theorem send_to_never {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {why : fictionet_interface_datagrams.SendRefusal}
    (decided : Link.decide mem s rq = ok (.Never why)) :
    Link.send_to mem s rq = ok (.Never why, s) := by
  unfold Link.send_to
  rw [decided, Std.bind_ok]

theorem send_to_to_run {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {r : SendTo × Link M A N O N6 R6 D6 Ow OU} (h : Link.send_to mem s rq = ok r) :
    SendToRun mem s rq r := by
  have h' := h
  unfold Link.send_to at h'
  obtain ⟨answer, decided, -⟩ := Library.bind_ok_inv h'
  cases answer with
  | Now hd =>
    obtain ⟨len, ⟨mac, slot⟩, least⟩ := hd
    rw [send_to_now mem decided] at h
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
    rw [send_to_later mem decided] at h
    cases Result.ok_injective h
    exact .later decided
  | Never why =>
    rw [send_to_never mem decided] at h
    cases Result.ok_injective h
    exact .never decided

theorem send_to_of_run {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {r : SendTo × Link M A N O N6 R6 D6 Ow OU} (run : SendToRun mem s rq r) :
    Link.send_to mem s rq = ok r := by
  cases run with
  | @nowKept _ _ _ slot decided noPlace =>
    have cond : (slot != core.num.Usize.MAX) = false := by simp [noPlace]
    rw [send_to_now mem decided, cond]
    rfl
  | @nowRemembered _ _ _ slot _ decided place remember =>
    have cond : (slot != core.num.Usize.MAX) = true := by simpa using place
    rw [send_to_now mem decided, cond]
    simp only [↓reduceIte, remember, Std.bind_ok]
  | later decided => exact send_to_later mem decided
  | never decided => exact send_to_never mem decided

theorem send_to_effect (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (r : SendTo × Link M A N O N6 R6 D6 Ow OU) :
    Link.send_to mem s rq = ok r ↔ SendToRun mem s rq r :=
  ⟨send_to_to_run mem, send_to_of_run mem⟩

end LinkEffect
