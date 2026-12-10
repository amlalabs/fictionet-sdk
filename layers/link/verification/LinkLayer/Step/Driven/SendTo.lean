import LinkLayer.Effect.Decide
import LinkLayer.Effect.Header
import LinkLayer.Effect.SendTo
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved

/-! # `send_to` is the link's `header` with the destination (bridge L2)

The fused stack's Ethernet paths ask the link `send_to` where the joined
stack asks `header`, and write the header with `wrap_resolved` where the
joined stack calls `wrap`. These are the same calls:

* `send_to_header`: `send_to` answers what `header` answers, with the
  destination link address in place of the header under `Now`; under
  `Now` on Ethernet the destination and the link after the call are what
  `destination_for_send` answers (the IPv4 neighbour place remembered), on a
  bare IP link no address and the link unchanged; under `Later` and `Never`
  the link is unchanged;
* `send_to_wrap`: under `Now mac`, `wrap_resolved` on the link after
  `send_to`, to `mac`, is `wrap` on the link before it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkDriven

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- What `send_to` answers and the link after it, against `header`'s
answer `o`. -/
def SendToOf (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (o : LinkEffect.Sending) : SendTo × Link M A N O N6 R6 D6 Ow OU → Prop
  | (.Now mac, s') => (∃ hd, o = .Now hd) ∧
      (s.medium = .Ethernet → Link.destination_for_send mem s rq.next_hop = ok (some mac, s')) ∧
      (s.medium = .Ip → mac = LinkEffect.noMac ∧ s' = s)
  | (.Later, s') => o = .Later ∧ s' = s
  | (.Never why, s') => o = .Never why ∧ s' = s

/-- What `decide` answers is `header`'s, placed with the destination
`destination_slot` reads on Ethernet, and with none on a bare IP link. -/
private structure Placed (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (o : LinkEffect.Sending) (mac : Std.Array U8 6#usize) (slot : Usize) : Prop where
  header : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok o
  decide : Link.decide mem s rq = ok (LinkEffect.placed o mac slot)
  eth : ∀ hd, o = .Now hd → s.medium = .Ethernet →
    Link.destination_slot mem s rq.next_hop = ok (some mac, slot)
  ip : s.medium = .Ip → mac = LinkEffect.noMac ∧ slot = core.num.Usize.MAX

private theorem placed_of_run {s : Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32} {d : LinkEffect.Decision}
    (run : LinkEffect.DecideRun mem s rq d) :
    ∃ o mac slot, d = LinkEffect.placed o mac slot ∧ Placed mem s rq o mac slot := by
  have decided := LinkEffect.decide_of_run mem run
  cases run with
  | @answer o run noDest =>
    refine ⟨o, _, _, rfl, ⟨(LinkEffect.header_effect mem s rq o).mpr run, decided, ?_, ?_⟩⟩
    · intro hd now eth
      rw [noDest hd now] at eth
      cases eth
    · intro _
      exact ⟨rfl, rfl⟩
  | @now mac slot run eth slotted =>
    refine ⟨_, mac, slot, rfl, ⟨(LinkEffect.header_effect mem s rq _).mpr run, decided, ?_, ?_⟩⟩
    · intro _ _ _
      exact slotted
    · intro ip
      rw [ip] at eth
      cases eth

private theorem placed_of_header {s : Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32} {o : LinkEffect.Sending}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok o) :
    ∃ mac slot, Placed mem s rq o mac slot := by
  obtain ⟨mac, slot, run⟩ := LinkEffect.decide_of_header mem ((LinkEffect.header_effect mem s rq o).mp h)
  obtain ⟨o', mac', slot', same, placed⟩ := placed_of_run mem run
  have header := placed.header
  rw [h] at header
  cases Result.ok_injective header
  exact ⟨mac', slot', placed⟩

/-- **L2.** `send_to` is `header` with the destination in place of the
header, the link after it remembering the IPv4 neighbour place as
`destination_for_send` does. -/
theorem send_to_header (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (r : SendTo × Link M A N O N6 R6 D6 Ow OU) :
    Link.send_to mem s rq = ok r ↔
      ∃ o, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok o ∧
        SendToOf mem s rq o r := by
  constructor
  · intro h
    cases LinkEffect.send_to_to_run mem h with
    | @nowKept len least mac slot decided noPlace =>
      obtain ⟨o, mac', slot', same, placed⟩ := placed_of_run mem (LinkEffect.decide_to_run mem decided)
      cases o with
      | Now hd =>
        simp only [LinkEffect.placed, fictionet_core.layer.Sending.Now.injEq,
          fictionet_core.layer.Header.mk.injEq, Prod.mk.injEq] at same
        obtain ⟨-, ⟨rfl, rfl⟩, -⟩ := same
        refine ⟨_, placed.header, ⟨hd, rfl⟩, ?_, ?_⟩
        · intro eth
          exact LinkEffect.destination_for_send_of_run mem (.kept (placed.eth hd rfl eth) noPlace)
        · intro ip
          exact ⟨(placed.ip ip).1, rfl⟩
      | Later => cases same
      | Never _ => cases same
    | @nowRemembered len least mac slot s' decided place remember =>
      obtain ⟨o, mac', slot', same, placed⟩ := placed_of_run mem (LinkEffect.decide_to_run mem decided)
      cases o with
      | Now hd =>
        simp only [LinkEffect.placed, fictionet_core.layer.Sending.Now.injEq,
          fictionet_core.layer.Header.mk.injEq, Prod.mk.injEq] at same
        obtain ⟨-, ⟨rfl, rfl⟩, -⟩ := same
        refine ⟨_, placed.header, ⟨hd, rfl⟩, ?_, ?_⟩
        · intro eth
          exact LinkEffect.destination_for_send_of_run mem (.remembered (placed.eth hd rfl eth) place remember)
        · intro ip
          exact absurd (placed.ip ip).2 place
      | Later => cases same
      | Never _ => cases same
    | later decided =>
      obtain ⟨o, mac', slot', same, placed⟩ := placed_of_run mem (LinkEffect.decide_to_run mem decided)
      cases o with
      | Now _ => cases same
      | Later => exact ⟨_, placed.header, rfl, rfl⟩
      | Never _ => cases same
    | @never why decided =>
      obtain ⟨o, mac', slot', same, placed⟩ := placed_of_run mem (LinkEffect.decide_to_run mem decided)
      cases o with
      | Now _ => cases same
      | Later => cases same
      | Never w =>
        simp only [LinkEffect.placed, fictionet_core.layer.Sending.Never.injEq] at same
        subst same
        exact ⟨_, placed.header, rfl, rfl⟩
  · rintro ⟨o, h, of⟩
    obtain ⟨mac0, slot0, placed⟩ := placed_of_header mem h
    obtain ⟨answer, s'⟩ := r
    cases answer with
    | Now mac =>
      obtain ⟨⟨hd, rfl⟩, ethC, ipC⟩ := of
      cases med : s.medium with
      | Ethernet =>
        have slotted := placed.eth hd rfl med
        cases (LinkEffect.destination_for_send_effect mem s rq.next_hop _).mp (ethC med) with
        | kept slotted' noPlace =>
          rw [slotted] at slotted'
          cases Result.ok_injective slotted'
          exact LinkEffect.send_to_of_run mem (.nowKept placed.decide noPlace)
        | remembered slotted' place remember =>
          rw [slotted] at slotted'
          cases Result.ok_injective slotted'
          exact LinkEffect.send_to_of_run mem (.nowRemembered placed.decide place remember)
      | Ip =>
        obtain ⟨rfl, rfl⟩ := ipC med
        obtain ⟨rfl, rfl⟩ := placed.ip med
        exact LinkEffect.send_to_of_run mem (.nowKept placed.decide rfl)
    | Later =>
      obtain ⟨rfl, rfl⟩ := of
      exact LinkEffect.send_to_of_run mem (.later placed.decide)
    | Never why =>
      obtain ⟨rfl, rfl⟩ := of
      exact LinkEffect.send_to_of_run mem (.never placed.decide)

/-- **L2, the write.** Under `Now mac`, `wrap_resolved` to `mac` on the link
after `send_to` is `wrap` on the link before it. -/
theorem send_to_wrap {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {mac : Std.Array U8 6#usize} (h : Link.send_to mem s rq = ok (.Now mac, s')) (now : U64)
    (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now rq out =
      Link.wrap_resolved mem s' now rq mac out := by
  obtain ⟨o, -, -, ethC, ipC⟩ := (send_to_header mem s rq _).mp h
  cases med : s.medium with
  | Ethernet =>
    rw [LinkEffect.wrap_eq, med]
    simp only [ethC med, Std.bind_ok]
    rfl
  | Ip =>
    obtain ⟨-, same⟩ := ipC med
    rw [LinkEffect.wrap_ip mem s med, same, LinkEffect.wrap_resolved_of_run mem (.bare med)]

end LinkDriven
