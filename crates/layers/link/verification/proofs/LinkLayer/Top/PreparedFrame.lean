import LinkLayer.Effect.EtherType
import LinkLayer.Effect.EmitFrame
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Step.Called
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Top.PreparedReady
import LinkLayer.Top.Told

/-! # Which frames are of IPv4

Where `prepare` offers a frame, `emit` writes it, and its EtherType is that of ARP or of IPv6 (`emit_not_ipv4`). A frame
that `wrap` writes is of IPv4 only for a next hop of IPv4 (`wrap_ipv4`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect LinkNoHangs

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s ready s_ : lm.State} {now : U64} {out out_ : Slice U8}

/-- The frame `emit` writes for a `prepare` that offered one is of ARP or of Neighbor Discovery. -/
private theorem emit_framed {header} (prepared : lm.layer.prepare s now = ok (some header, ready))
    (ran : lm.layer.emit ready now out = ok (s_, out_)) :
    Framed out out_ ready.address ARP ∨ Discovery out out_ ready.address := by
  obtain ⟨clock, frame⟩ := prepared_ready prepared
  have same : advancedLink ready now = ready := by rw [advancedLink, clock, advancedNow_twice, ← clock]
  cases same ▸ emit_frame ran with
  | arp framed => exact .inl framed
  | discovery framed => exact .inr framed
  | nothing _ owes quiet idle =>
    obtain ⟨_, wanted, len⟩ := idle
    obtain ready_ | ⟨_, _, wanted_, len_, found⟩ := frame owes
    · exact absurd quiet ready_
    · exact absurd ((Library.ok_inj (wanted_.symm.trans wanted)).trans (Library.ok_inj (len.symm.trans len_))) found

private theorem framed_word {frame : Slice U8} {source : Std.Array U8 6#usize} {kind : U16}
    (framed : Framed out frame source kind) : word frame.val 12 = word (core.num.U16.to_be_bytes kind).val 0 := by
  have at_ (i : Nat) (low : i < 2) : octet frame.val (12 + i) = octet (core.num.U16.to_be_bytes kind).val i := by
    rw [← framed.kind, octet, octet, List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
  exact congrArg₂ (· * 256 + ·) (at_ 0 (by decide)) (at_ 1 (by decide))

/-- **The frame `emit` writes for a `prepare` that offered one is not of IPv4.** -/
theorem emit_not_ipv4 {header} (prepared : lm.layer.prepare s now = ok (some header, ready))
    (ran : lm.layer.emit ready now out = ok (s_, out_)) : word out_.val 12 ≠ 0x0800 := by
  obtain framed | discovery := emit_framed prepared ran
  · rw [framed_word framed, arp_eq]; decide +kernel
  · rw [framed_word discovery.toFramed, ipv6_eq]; decide +kernel

/-- **A frame of IPv6 that `emit` writes for a `prepare` that offered one does not name TCP in its header.** -/
theorem emit_not_tcp6 {header} (prepared : lm.layer.prepare s now = ok (some header, ready))
    (ran : lm.layer.emit ready now out = ok (s_, out_)) (ipv6 : word out_.val 12 = 0x86DD) :
    octet out_.val 20 ≠ 6 := by
  obtain framed | discovery := emit_framed prepared ran
  · rw [framed_word framed, arp_eq] at ipv6; exact absurd ipv6 (by decide +kernel)
  · intro named
    refine discovery.next ?_
    unfold octet at named
    cases at_ : out_.val[20]? with
    | none => simp [at_] at named
    | some x => rw [at_] at named; exact congrArg some (UScalar.eq_of_val_eq named)

/-- **A frame of IPv4 that `wrap` writes, after `header` answered that it may go, is for a next hop of IPv4.** -/
theorem wrap_ipv4 {config : memory.Config} {defers : Prop} (called : LinkCalled config defers s) (ethernet : s.medium = .Ethernet)
    {request : fictionet_interface_packets.Frame U32} {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (answered : lm.layer.header s request = ok (.Now header, ready))
    (ran : lm.layer.wrap ready now request out = ok (s_, out_)) (ipv4 : word out_.val 12 = 0x0800) :
    ∃ hop, request.next_hop = .V4 hop := by
  obtain ⟨mac, prepared, _⟩ := send_to_of_header lm.mem answered
  obtain ⟨_, chosen, medium⟩ := LinkLayerArp.ethernet_header_destination called.ready.2.1.1 ethernet prepared
  have wrote := (wrap_to_destination lm.mem medium chosen now out).symm.trans ran
  cases (wrap_resolved_effect lm.mem ready now request mac out (s_, out_)).mp wrote with
  | bare ip => rw [medium] at ip; cases ip
  | v4 _ hop _ _ => exact ⟨_, hop⟩
  | v6 _ hop _ kind write =>
    rw [framed_word (write_header_framed write), ← Library.ok_inj ((ether_type_eq _).symm.trans kind), hop] at ipv4
    exact absurd ipv4 (by simp only [etherTypeOf, ipv6_eq]; decide +kernel)

/-- **The frame that `wrap` writes for a next hop of IPv4** is of IPv4. -/
theorem wrap_ipv4_type {config : memory.Config} {defers : Prop} (called : LinkCalled config defers s)
    (ethernet : s.medium = .Ethernet)
    {request : fictionet_interface_packets.Frame U32} {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (answered : lm.layer.header s request = ok (.Now header, ready))
    (ran : lm.layer.wrap ready now request out = ok (s_, out_)) {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop) :
    word out_.val 12 = 0x0800 := by
  obtain ⟨mac, prepared, _⟩ := send_to_of_header lm.mem answered
  obtain ⟨_, chosen, medium⟩ := LinkLayerArp.ethernet_header_destination called.ready.2.1.1 ethernet prepared
  have wrote := (wrap_to_destination lm.mem medium chosen now out).symm.trans ran
  cases (wrap_resolved_effect lm.mem ready now request mac out (s_, out_)).mp wrote with
  | bare ip => rw [medium] at ip; cases ip
  | v4 _ _ kind write =>
    rw [framed_word (write_header_framed write), ← Library.ok_inj ((ether_type_eq _).symm.trans kind), to_]
    simp only [etherTypeOf, ipv4_eq]; decide +kernel
  | v6 _ hop => rw [to_] at hop; cases hop

end LinkLayerTop
