import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Top.CacheSteps
import LinkLayer.Top.Hardware
import LinkLayer.Top.NoPlace
import LinkLayer.Top.PulledUp
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.StillAsks6
import LinkLayer.Top.Unresolved4
import LinkLayer.Top.WantRetry

/-! # Calls that keep every lookup

`LookupsKept a b`: what waits for a lookup at `a` waits for it at `b`, and the directed broadcasts, whose addresses
are never looked up, and the medium, are the same. Every call but a new list of broadcasts keeps the lookups but one that
reads an ARP packet, and a pull that hands IP a notice: that one keeps the waits (`WaitsUntil.pull`), but for an IPv6 hop that
the notice ends (`WaitsUntil6.pull`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b c : lm.State} {address : U32} {now t : U64}

/-- Every call but `Link::set_ipv4_broadcasts` leaves the directed broadcasts. -/
theorem broadcastsKeeper {held} : Keeper (lm := lm) fun s => broadcastParts s = held :=
  heldKeeper fun same old => (congrArg (·.2) same).trans old

/-- No call changes the medium. -/
theorem mediumKeeper {held} : Keeper (lm := lm) fun s => s.medium = held :=
  heldKeeper fun same old => (congrArg (·.1.2.2.2.2) same).trans old

/-- A lookup that waits until after a time at `a` does at `b`, and so does one that has no place. One whose end IP hears
of at `a` is so at `b`, and an IPv6 hop that waits at `a` waits at `b`. No notice for IP is taken, and no link address is
learned. -/
structure LookupsKept (a b : lm.State) : Prop where
  waits : ∀ {address t}, WaitsUntil a address t → WaitsUntil b address t
  lacks : ∀ {address t}, NoPlaceUntil a address t → NoPlaceUntil b address t
  owed : ∀ {address}, LookupOwed a address → LookupOwed b address
  waits6 : ∀ {address t}, WaitsUntil6 a address t → WaitsUntil6 b address t
  notices : 0 < a.owed_up_len.val → 0 < b.owed_up_len.val
  learns : NoneLearned a b
  learns4 : ∀ {address}, Unresolved4 a address → Unresolved4 b address
  broadcasts : broadcastParts b = broadcastParts a
  medium : b.medium = a.medium

/-- A pull keeps the waits, whatever it hands up. -/
theorem WaitsUntil.pull {answer} (waits : WaitsUntil a address t) (ran : lm.takes.pull a now = ok (answer, b)) :
    WaitsUntil b address t :=
  pull_preserves waitsKeeper waits ran

/-- A pull that hands up a notice keeps the wait for an IPv6 hop, or the notice is that this hop is unreachable. -/
theorem WaitsUntil6.pull {hop : Std.Array U8 16#usize} {up} (waits : WaitsUntil6 a (core.num.U128.from_be_bytes hop) t)
    (ran : lm.takes.pull a now = ok (.Up up, b)) :
    WaitsUntil6 b (core.num.U128.from_be_bytes hop) t ∨ ∃ failed, up = .Unreachable failed ∧ failed.next_hop = .V6 hop := by
  by_cases quiet : Quiet a now
  · exact nomatch (Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans ran)).1
  obtain ⟨_, _, item, popped, passes, rfl, took, tells, cache, routers, -⟩ := pull_owed_up ((pull_busy lm.mem quiet).symm.trans ran)
  have swept := (swept_advanced waitsUntil6Keeper waits passes).holds
  obtain ⟨parts, told, ready⟩ := took swept.ready
  by_cases failed : ToldFailed (core.num.U128.from_be_bytes hop) item
  · rcases failed with rfl | rfl | rfl <;>
      exact .inr ⟨_, rfl, congrArg _ (AddressOctets.u128_to_from _)⟩
  have kept : WaitsUntil6 popped _ t := ⟨by rw [parts]; exact swept.distinct, ready, fun le => by
    rw [parts] at le ⊢
    refine (swept.waits le).imp (fun owed => ?_) (.imp id (.imp (·.same rfl) (fun none_ => none_.kept le_rfl rfl rfl rfl (fun _ => .inl) none_.source none_.used)))
    obtain ⟨other, here, fails⟩ := owed
    rw [told] at here
    exact ⟨other, parts ▸ (List.mem_cons.mp here).resolve_left fun is => failed (is ▸ fails), fails⟩⟩
  exact .inl (kept.at_.unread tells cache routers).until

/-- A pull learns no link address. -/
theorem NoneLearned.pull {answer} (ran : lm.takes.pull a now = ok (answer, b)) : NoneLearned a b := by
  by_cases quiet : Quiet a now
  · exact (Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans ran)).2 ▸ .refl a
  replace ran := (pull_busy lm.mem quiet).symm.trans ran
  cases (pull_owed_effect lm.mem _ _ _ _).mp ran with
  | nothing passes => exact (swept_advanced noneLearnedKeeper (.refl a) passes).holds
  | up =>
    obtain ⟨_, _, _, _, passes, -, -, -, cache, -, same, -⟩ := pull_owed_up ran
    exact (swept_advanced noneLearnedKeeper (.refl a) passes).holds.trans (.same (cache.trans (congrArg (·.cache) same)))

/-- Nor does the clock. -/
theorem NoneLearned.advance (ran : Link.advance lm.mem a now = ok b) : NoneLearned a b :=
  (noneLearnedKeeper.start (.refl a) ran).holds

/-- What a pull hands up is a notice, never a packet. -/
theorem pull_no_packet {up : fictionet_interface_packets.ToIp (Slice U8)} (ran : lm.takes.pull a now = ok (.Up up, b)) :
    ∀ packet, up ≠ .Packet packet := by
  rintro _ rfl
  exact pull_up_notice _ _ _ ran

namespace LookupsKept

/-- The list of directed broadcasts is the same. -/
theorem broadcast_list (kept : LookupsKept a b) :
    b.ipv4_broadcasts = a.ipv4_broadcasts ∧ b.broadcasts_len = a.broadcasts_len := Prod.mk.inj kept.broadcasts

theorem asks6 (kept : LookupsKept a b) {address} (asks : StillAsks6 a address t) : StillAsks6 b address t :=
  asks.imp kept.notices kept.waits6

theorem refl (a : lm.State) : LookupsKept a a := ⟨id, id, id, id, id, .refl a, id, rfl, rfl⟩

theorem trans (first : LookupsKept a b) (second : LookupsKept b c) : LookupsKept a c :=
  ⟨second.waits ∘ first.waits, second.lacks ∘ first.lacks, second.owed ∘ first.owed, second.waits6 ∘ first.waits6,
    second.notices ∘ first.notices, first.learns.trans second.learns, second.learns4 ∘ first.learns4,
    second.broadcasts.trans first.broadcasts, second.medium.trans first.medium⟩

private theorem of_sending (kept : ∀ {P : lm.State → Prop}, SendKeeper now P → P a → P b) : LookupsKept a b :=
  ⟨kept waitsKeeper.sending, kept noPlaceKeeper.sending, kept lookupOwedKeeper.sending, kept waitsUntil6Keeper,
    kept noticeKeeper, kept noneLearnedKeeper (.refl a), kept unresolved4Keeper.sending, kept broadcastsKeeper.sending rfl,
    kept mediumKeeper.sending rfl⟩

/-- A step that writes none of what the lookups read. -/
theorem step (kept : StepKept a b) (nd : b.nd = a.nd := by rfl) (told : toldUp b = toldUp a := by rfl) :
    LookupsKept a b :=
  ⟨fun held => waitsKeeper.unch held kept.unchanged (kept.mono False.elim), (noPlaceKeeper.step · kept),
    (lookupOwedKeeper.step · kept),
    fun held => (held.at_.of_nd nd (kept.ready held.ready) kept.clock fun _ => by rw [told]; exact id).until,
    (·.trans_le kept.notices), .same (congrArg (·.cache) nd), (unresolved4Keeper.step · kept),
    kept.broadcasts, congrArg (·.1.2.2.2.2) kept.held⟩

theorem prepare {o} (ran : lm.layer.prepare a now = ok (o, b)) : LookupsKept a b :=
  of_sending fun K held => prepare_preserves K held ran

theorem advance (ran : Link.advance lm.mem a now = ok b) : LookupsKept a b :=
  of_sending fun keeper held => (keeper.start held ran).holds

theorem emit {out out' : Slice U8} (ran : lm.layer.emit a now out = ok (b, out')) : LookupsKept a b :=
  of_sending fun K held => emit_preserves K held ran

theorem want {request} (ran : lm.layer.want a now request = ok b) : LookupsKept a b :=
  of_sending fun K held => want_preserves K held ran

theorem want_retry {request answer} (ran : lm.layer.want_retry a now request = ok (answer, b)) : LookupsKept a b :=
  want (want_of_want_retry lm.mem ran)

theorem wrap {request} {out out' : Slice U8} (ran : lm.layer.wrap a now request out = ok (b, out')) :
    LookupsKept a b :=
  of_sending fun K held => wrap_preserves K held ran

theorem wrap_resolved {request mac} {out out' : Slice U8}
    (ran : Link.wrap_resolved lm.mem a now request mac out = ok (b, out')) : LookupsKept a b :=
  of_sending fun K held => wrap_resolved_preserves K held ran

/-- A call that writes the station's address or the hint of the table, and nothing else. -/
private theorem of_frame (frame : b = { a with address := b.address, neighbour_hint := b.neighbour_hint })
    (hint : LinkCoherent a → LinkCoherent b) : LookupsKept a b := by
  refine ⟨fun held => ?_, fun held => ?_, fun held => ?_,
    fun held => (held.at_.of_arp (by rw [frame]) (by rw [frame]; rfl) (by rw [frame]) (by rw [frame])).until,
    (·.trans_eq (by rw [frame])), .same (by rw [frame]),
    fun held => held.same ⟨hint held.table.1, held.table.2.same (by rw [frame])⟩ (by rw [frame]) (by rw [frame]; rfl)
      (by rw [frame]), by rw [frame]; rfl, by rw [frame]⟩ <;> have coherent := hint held.table.1
  · exact ⟨⟨coherent, held.table.2.same (by rw [frame])⟩, by rw [frame]; exact held.cleared,
      fun le => (held.waits (by rwa [frame] at le)).of_rows (by rw [frame])⟩
  · exact ⟨⟨coherent, held.table.2.same (by rw [frame])⟩, by rw [frame]; exact held.cleared,
      fun le => (held.lacks (by rwa [frame] at le)).of_rows (by rw [frame]) (by rw [frame]; rfl) (by rw [frame]) le⟩
  · exact ⟨held.ready.unread (by rw [frame]; rfl), ⟨coherent, held.table.2.same (by rw [frame])⟩,
      by rw [frame]; exact held.addressed, held.owed_of (by rw [frame]) (rowOpen_of_rows (by rw [frame]))⟩

theorem header {request answer} (ran : lm.layer.header a request = ok (answer, b)) : LookupsKept a b :=
  of_frame (by rw [header_frame lm.mem ran]) fun held => (header_preserves_coherent held ran).2

theorem send_to {request answer} (ran : Link.send_to lm.mem a request = ok (answer, b)) : LookupsKept a b :=
  header (header_of_send_to lm.mem _ _ _ _ ran).choose_spec

theorem set_receive_limit {limit} (ran : Link.set_receive_limit lm.mem a limit = ok b) : LookupsKept a b := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem a limit).symm.trans ran)
  exact .step (.kept rfl)

theorem set_hardware_addr {address taken} (ran : Link.set_hardware_addr lm.mem a address = ok (taken, b)) :
    LookupsKept a b := by
  rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
  split at ran
  · split at ran <;> cases ran
    · exact .refl a
    · exact of_frame rfl (LinkCoherent.of_unchanged · ⟨rfl, rfl, rfl⟩)
  all_goals cases ran; exact .refl a

/-- A frame that Link does not take itself. -/
theorem arrive {below answer} (ran : lm.takes.arrive a now below = ok (answer, b)) (more : answer ≠ .Done) :
    LookupsKept a b :=
  ⟨(·.arrive ran more), (arrive_passes_preserves noPlaceKeeper.sending · ran more), (arrive_passes_preserves lookupOwedKeeper.sending · ran more),
    (arrive_passes_preserves waitsUntil6Keeper · ran more), (arrive_passes_preserves noticeKeeper · ran more),
    arrive_passes_preserves noneLearnedKeeper (.refl a) ran more, (arrive_passes_preserves unresolved4Keeper.sending · ran more),
    arrive_preserves broadcastsKeeper rfl ran,
    arrive_preserves mediumKeeper rfl ran⟩

/-- A pull that hands nothing up. -/
theorem pull (ran : lm.takes.pull a now = ok (.Nothing, b)) : LookupsKept a b :=
  ⟨(·.pull ran), (pull_nothing_preserves noPlaceKeeper.sending · ran), (pull_nothing_preserves lookupOwedKeeper.sending · ran),
    (pull_nothing_preserves waitsUntil6Keeper · ran), (pull_nothing_preserves noticeKeeper · ran),
    pull_nothing_preserves noneLearnedKeeper (.refl a) ran, (pull_nothing_preserves unresolved4Keeper.sending · ran),
    pull_preserves broadcastsKeeper rfl ran, pull_preserves mediumKeeper rfl ran⟩

end LookupsKept

end LinkLayerTop
