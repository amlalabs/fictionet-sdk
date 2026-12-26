import LinkLayer.Effect.EtherType
import LinkLayer.Effect.FrameType
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Step.Called
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Top.Told

/-! # Which frames are of IPv4

Where `prepare` offers a frame, `emit` writes it, and its EtherType is that of ARP or of IPv6 (`emit_not_ipv4`). A frame
that `wrap` writes is of IPv4 only for a next hop of IPv4 (`wrap_ipv4`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect LinkNoHangs

set_option autoImplicit false

namespace LinkLayerTop

variable {s ready s_ : ArrayLink} {now : U64} {out out_ : Slice U8}

/-- What `prepare` leaves ready for `emit`: a frame owed, one of Neighbor Discovery, or an ARP request. -/
private theorem prepared_ready {header} (ran : linkLayer.prepare s now = ok (some header, ready)) :
    ready.now = advancedNow s.now now ∧ (ready.owed_len = 0#usize →
      discovery.Link.nd_ready_len Mem ready ready.now ≠ ok 0#usize ∨
        ∃ place count, Link.wanted Mem ready ready.now = ok place ∧ Link.neighbours_len Mem ready = ok count ∧
          place ≠ count) := by
  have clock : ready.now = advancedNow s.now now :=
    UScalar.eq_of_val_eq ((prepare_now_eq ran).trans ((advancedNow_val ..).trans (max_comm ..)).symm)
  refine ⟨clock, fun none_ => ?_⟩
  have asked {t : ArrayLink} {until_ : U64} (tail : PrepareArp Mem until_ t (some header) ready) :
      ∃ place count, Link.wanted Mem ready ready.now = ok place ∧ Link.neighbours_len Mem ready = ok count ∧
        place ≠ count := by
    cases tail with | request _ run =>
    cases (request_header_effect Mem _ _ _).mp run with | scanned _ fail scan =>
    obtain ⟨rfl, -, found⟩ := scan.ready_of_some
    rwa [show ready.now = t.now by rw [fail_due_arp_frame Mem fail]]
  cases (prepare_effect Mem s now _ _).mp ran with
  | owed _ _ owed => exact absurd none_ owed
  | nd settle _ _ _ len some_ =>
    refine .inl fun quiet => ?_
    rw [clock, ← show _ = advancedNow s.now now from
      congrArg Link.now (Library.ok_inj (settle.advance.symm.trans (advance_eq Mem s now))), len] at quiet
    rw [Library.ok_inj quiet] at some_
    exact absurd some_ (by decide)
  | due _ _ _ _ _ _ _ tail => exact .inr (asked tail)
  | idle _ _ _ _ tail => exact .inr (asked tail)

/-- The frame `emit` writes for a `prepare` that offered one is of ARP or of Neighbor Discovery. -/
private theorem emit_typed {header} (prepared : linkLayer.prepare s now = ok (some header, ready))
    (ran : linkLayer.emit ready now out = ok (s_, out_)) : Typed out_ ARP ∨ Discovery out_ := by
  obtain ⟨clock, frame⟩ := prepared_ready prepared
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem ready now out = _ at ran
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at ran
  have same : advancedLink ready now = ready := by rw [advancedLink, clock, advancedNow_twice, ← clock]
  rw [advance_eq, Std.bind_ok, same] at ran
  split at ran
  · next none_ =>
    obtain ⟨⟨wrote, _, _⟩, nd, went⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at went
    obtain ⟨rfl, discovery⟩ | ⟨rfl, rfl, rfl, quiet⟩ := write_nd_ready_discovery nd
    · exact .inr ((Library.ok_pair_inj went).2 ▸ discovery)
    · obtain ready_ | ⟨_, _, wanted, len, found⟩ := frame none_
      · exact absurd quiet ready_
      · exact .inl (write_request_typed wanted len found went)
  · obtain ⟨⟨owed, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases owed with
    | Arp _ =>
      obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
      exact .inl ((Library.ok_pair_inj ran).2 ▸ write_arp_typed wrote)
    | Nd _ =>
      obtain ⟨_, header, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, body, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
      exact .inr ((Library.ok_pair_inj ran).2 ▸ discovery_of_write (write_header_typed header) body wrote)

private theorem typed_word {frame : Slice U8} {kind : U16} (typed : Typed frame kind) :
    word frame.val 12 = word (core.num.U16.to_be_bytes kind).val 0 := by
  have at_ (i : Nat) (low : i < 2) : octet frame.val (12 + i) = octet (core.num.U16.to_be_bytes kind).val i := by
    rw [← typed, octet, octet, List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
  exact congrArg₂ (· * 256 + ·) (at_ 0 (by decide)) (at_ 1 (by decide))

/-- **The frame `emit` writes for a `prepare` that offered one is not of IPv4.** -/
theorem emit_not_ipv4 {header} (prepared : linkLayer.prepare s now = ok (some header, ready))
    (ran : linkLayer.emit ready now out = ok (s_, out_)) : word out_.val 12 ≠ 0x0800 := by
  obtain typed | discovery := emit_typed prepared ran
  · rw [typed_word typed, arp_eq]; decide +kernel
  · rw [typed_word discovery.typed, ipv6_eq]; decide +kernel

/-- **A frame of IPv6 that `emit` writes for a `prepare` that offered one does not name TCP in its header.** -/
theorem emit_not_tcp6 {header} (prepared : linkLayer.prepare s now = ok (some header, ready))
    (ran : linkLayer.emit ready now out = ok (s_, out_)) (ipv6 : word out_.val 12 = 0x86DD) :
    octet out_.val 20 ≠ 6 := by
  obtain typed | discovery := emit_typed prepared ran
  · rw [typed_word typed, arp_eq] at ipv6; exact absurd ipv6 (by decide +kernel)
  · intro named
    refine discovery.next ?_
    unfold octet at named
    cases at_ : out_.val[20]? with
    | none => simp [at_] at named
    | some x => rw [at_] at named; exact congrArg some (UScalar.eq_of_val_eq named)

/-- **A frame of IPv4 that `wrap` writes, after `header` answered that it may go, is for a next hop of IPv4.** -/
theorem wrap_ipv4 {config : memory.Config} {defers : Prop} (called : LinkCalled config defers s) (ethernet : s.medium = .Ethernet)
    {request : fictionet_interface_packets.Frame U32} {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (answered : linkLayer.header s request = ok (.Now header, ready))
    (ran : linkLayer.wrap ready now request out = ok (s_, out_)) (ipv4 : word out_.val 12 = 0x0800) :
    ∃ hop, request.next_hop = .V4 hop := by
  obtain ⟨mac, prepared, _⟩ := send_to_of_header Mem answered
  obtain ⟨_, chosen, medium⟩ := LinkLayerArp.ethernet_header_destination called.ready.2.1.1 ethernet prepared
  have wrote := (wrap_to_destination Mem medium chosen now out).symm.trans ran
  cases (wrap_resolved_effect Mem ready now request mac out (s_, out_)).mp wrote with
  | bare ip => rw [medium] at ip; cases ip
  | v4 _ hop _ _ => exact ⟨_, hop⟩
  | v6 _ hop _ kind write =>
    rw [typed_word (write_header_typed write), ← Library.ok_inj ((ether_type_eq _).symm.trans kind), hop] at ipv4
    exact absurd ipv4 (by simp only [etherTypeOf, ipv6_eq]; decide +kernel)

end LinkLayerTop
