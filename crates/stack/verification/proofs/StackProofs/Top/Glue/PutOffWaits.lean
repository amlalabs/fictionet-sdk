import LinkLayer.Top.Deps.TopDeps
import IpLayer.Top.Multicast.PutOffReport
import IpLayer.Top.PutOffKept
import LinkLayer.Top.LookupsKept
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls

/-! # What IP put off, Link still waits for

IP offered a message, Link could not send it yet, and IP keeps the hop and when to offer the message again.
`PutOffWaits medium link ip`: as long as IP waits, Link asks no more for that hop, so it would refuse the message again;
for an IPv6 hop Link may owe IP the notice of the end instead.
Where IP waits for progress of Link and names no time, IP hears of the end of the lookup. Only on Ethernet does IP wait,
and for no group: Link needs no lookup for one, so no report of a group waits (`PutOffWaits.message`).

A call that ends no lookup and starts no wait keeps this (`PutOffWaits.link`, `PutOffWaits.ip`). A frame that Link
takes and a notice end what waits. Here are the frames, the pulls and the turns of the transports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerState LinkLayerTop IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {medium : fictionet_layer_link.Medium} {l l' : lm.State} {i i' : StackEffect.StackIp im}

/-- `off`: a lookup is put off. IP hears of it when the lookups have their turn, and until then Link need not know of the hop. -/
structure PutOffWaits (medium : fictionet_layer_link.Medium) (link : lm.State) (ip : StackEffect.StackIp im)
    (off : Prop := False) : Prop where
  named : ¬ PutOffUnnamed ip
  ethernet : ∀ {t hop}, PutOff ip t hop → medium = .Ethernet
  waits : ¬ off → ∀ (hop : Std.Array U8 4#usize) t, PutOff ip t (IpLayerWire.addrOf (.V4 hop)) →
    WaitsUntil link (core.num.U32.from_be_bytes hop) t ∨
      LookupOwed link (core.num.U32.from_be_bytes hop) ∧ ∀ later, PutOff ip later (IpLayerWire.addrOf (.V4 hop))
  single4 : ∀ {t} {hop : Std.Array U8 4#usize}, PutOff ip t (IpLayerWire.addrOf (.V4 hop)) → (hop.val[0]'(by simp)).val / 16 ≠ 14
  single : ∀ {t} {hop : Std.Array U8 16#usize}, PutOff ip t (IpLayerWire.addrOf (.V6 hop)) →
    FictionetSpec.Ip.Host.multicast6 (IpLayerWire.addrOf (.V6 hop)) = false
  waits6 : ¬ off → ∀ (hop : Std.Array U8 16#usize) (t : U64), t.val < U64.max → PutOff ip t (IpLayerWire.addrOf (.V6 hop)) →
    WaitsUntil6 link (core.num.U128.from_be_bytes hop) t ∨
      0 < link.owed_up_len.val ∧ ∀ later, PutOff ip later (IpLayerWire.addrOf (.V6 hop))
  unresolved : ∀ {t} {hop : Std.Array U8 16#usize}, PutOff ip t (IpLayerWire.addrOf (.V6 hop)) →
    Unresolved6 link (core.num.U128.from_be_bytes hop)

/-- IP's calls outside a configuration keep what a call that starts no wait keeps, where it holds once IP waits for nothing. -/
theorem putOffKeeper {P : StackEffect.StackIp im → Prop} (keeps : ∀ {i i'}, PutOffKept i i' → P i → P i')
    (idle : ∀ {i}, NoWait i → P i) : IpKeeper P where
  arrive ran := keeps (.arrive StackDriven.ipMem_laws ran)
  unblocked ran _ := idle (unblocked_no_wait (mem := ipMem im) ran)
  lower_progress ran := keeps (.lower_progress ran)
  set_acquiring4 ran := keeps (.set_acquiring4 ran)
  emit ran := keeps (.emit ran)
  unsent {_ _ now why} ran := keeps (.unsent (now := now) (why := why) ran)
  want ran := keeps (.want ran)
  wrap ran := keeps (.wrap ran)
  inside _ := keeps ⟨id, fun _ _ => .rfl⟩
  prepare ran := keeps (.prepare StackDriven.ipMem_laws ran)
  expire ran := keeps (.expire StackDriven.ipMem_laws ran)
  path_too_big ran := keeps (.path_too_big ran)
  refused ran := keeps (.refused ran)
  release ran := keeps (.release ran)
  take_failed_v6 ran := keeps (.take_failed_v6 (mem := ipMem im) ran)
  path_mtu_clock _ := keeps (.host _)

/-- `PutOffWaits` on the stack in a poll. -/
abbrev PutOffHeld (medium : fictionet_layer_link.Medium) (s : stackOn! lm im) : Prop :=
  PutOffWaits medium s.link s.ip (StackEffect.Tx.putOff s.lookups)

namespace PutOffWaits

variable {off off' : Prop}

theorem mono (held : PutOffWaits medium l i off) (stays : off → off') : PutOffWaits medium l i off' :=
  { held with waits := fun turn => held.waits (turn ∘ stays), waits6 := fun turn => held.waits6 (turn ∘ stays) }

/-- Link's calls that keep the lookups. -/
theorem link (held : PutOffWaits medium l i off) (kept : LookupsKept l l') : PutOffWaits medium l' i off :=
  { held with
    waits := fun turn hop t put => (held.waits turn hop t put).imp kept.waits (·.imp_left kept.owed)
    waits6 := fun turn hop t small put => (held.waits6 turn hop t small put).imp kept.waits6 (·.imp_left kept.notices)
    unresolved := kept.learns.unresolved ∘ held.unresolved }

/-- IP's calls that start no wait. -/
theorem ip (held : PutOffWaits medium l i off) (kept : PutOffKept i i') : PutOffWaits medium l i' off where
  named := kept.named held.named
  ethernet {t _} put := held.ethernet ((kept.same put t).mp put)
  waits turn hop t put := (held.waits turn hop t ((kept.same put t).mp put)).imp_right
    (·.imp_right fun all later => (kept.same put later).mpr (all later))
  single4 {t _} put := held.single4 ((kept.same put t).mp put)
  single {t _} put := held.single ((kept.same put t).mp put)
  waits6 turn hop t small put := (held.waits6 turn hop t small ((kept.same put t).mp put)).imp_right
    (·.imp_right fun all later => (kept.same put later).mpr (all later))
  unresolved {t _} put := held.unresolved ((kept.same put t).mp put)

/-- IP waits for nothing. -/
theorem idle (nothing : NoWait i) : PutOffWaits medium l i off :=
  have none_ {t hop} (put : PutOff i t hop) : False := nothing.not_put_off.1 put
  ⟨(nothing.not_put_off (t := 0#u64) (hop := [])).2, (none_ · |>.elim), fun _ _ _ put => (none_ put).elim, (none_ · |>.elim),
    (none_ · |>.elim), fun _ _ _ _ put => (none_ put).elim, (none_ · |>.elim)⟩

/-- Where IP waits with what goes next, no report of a group is due, and IP waits with the first message it owes. -/
theorem message (held : PutOffWaits medium l i off) {due : List MulticastCall} {owed : List StackBoundary.Frame} {t : U64}
    (reports : ReportsAt i.host due) (put : ∀ hop ∈ (nextHops due owed).head?, PutOff i t hop) :
    i.host.reports.len = 0#usize ∧ ∀ f more, owed = f :: more → PutOff i t f.nextHop :=
  reports.put_off_message put held.single4 held.single

/-- IP waits for nothing once Link took a frame. -/
theorem unblocked (ran : (StackDriven.Prepare.ipTakes im).LayerInst.unblocked i = ok i') : PutOffWaits medium l i' off :=
  .idle (unblocked_no_wait (mem := ipMem im) ran)

/-- A call that ends every wait without a time. -/
theorem timed (held : PutOffWaits medium l i off) (kept : PutOffKept i i')
    (over : ∀ {t hop}, PutOff i' t hop → PutOff i t hop ∧ ∃ later, ¬ PutOff i later hop)
    (waits : ∀ {address t}, WaitsUntil l address t → WaitsUntil l' address t)
    (waits6 : ∀ {hop : Std.Array U8 16#usize} {t}, PutOff i' t (IpLayerWire.addrOf (.V6 hop)) →
      WaitsUntil6 l (core.num.U128.from_be_bytes hop) t → WaitsUntil6 l' (core.num.U128.from_be_bytes hop) t)
    (learns : NoneLearned l l') : PutOffWaits medium l' i' off :=
  { held.ip kept with
    waits := fun turn hop t put =>
      have ⟨before, later, over⟩ := over put
      .inl (waits ((held.waits turn hop t before).resolve_right fun owed => over (owed.2 later)))
    waits6 := fun turn hop t small put =>
      have ⟨before, later, over⟩ := over put
      .inl (waits6 put ((held.waits6 turn hop t small before).resolve_right fun owed => over (owed.2 later)))
    unresolved := learns.unresolved ∘ (held.ip kept).unresolved }

/-- A notice that Link hands up ends a wait without a time. -/
theorem notice (held : PutOffWaits medium l i off) {now : U64} {notice answer}
    (pulled : lm.takes.pull l now = ok (.Up notice, l'))
    (ran : (StackDriven.Prepare.ipTakes im).arrive i now notice = ok (answer, i')) : PutOffWaits medium l' i' off :=
  held.timed (.arrive StackDriven.ipMem_laws ran)
    (notice_put_off StackDriven.ipMem_laws (pull_no_packet pulled) ran) (·.pull pulled) (fun {hop _} put waits =>
      (waits.pull pulled).resolve_right fun ⟨_, is, failed⟩ => by
        subst is
        exact unreachable_put_off ran (failed ▸ put)) (.pull pulled)

theorem ipKeeper : IpKeeper (im := im) (PutOffWaits medium l · off) := putOffKeeper (fun kept held => held.ip kept) .idle

theorem linkKeeps : LinkSendKeeps (lm := lm) fun _ link => PutOffWaits medium link i off where
  send_to held ran := held.link (.send_to ran)
  want held ran := held.link (.want ran)
  wrap_resolved held ran := held.link (.wrap_resolved ran)

section Upper

variable {V : Type} {upper : Upper V} {a b : stackOn! lm im} {u u' : V}

theorem deliver_frame {octets} (held : PutOffWaits medium a.link a.ip off)
    (ran : Stack.deliver_frame lm.mem im.mem upper a u octets = ok (b, u')) : PutOffWaits medium b.link b.ip off := by
  obtain ⟨answer, arrived, _, took⟩ := deliver_frame_link ran
  by_cases done : answer = .Done
  · exact .unblocked (took done)
  · exact (deliver_frame_keeps_ip_property ipKeeper.toIpAnswerKeeper _ (fun _ => ipKeeper.arrive) ran held).link
      (.arrive arrived done)

theorem maintenance {changed} (held : PutOffWaits medium a.link a.ip off)
    (ran : Stack.poll_maintenance_now lm.mem im.mem upper a u = ok (changed, b, u')) : PutOffWaits medium b.link b.ip off := by
  have drain : ∀ {l i w r} {now : U64}, StackEffect.DrainRun (lm := lm) (im := im) upper now l i w r →
      PutOffWaits medium l i off → PutOffWaits medium r.1 r.2.1 off := by
    intro l i w r now run
    induction run with
    | stop pulled => exact (·.link (.pull pulled))
    | taken pulled => exact (LinkLayerTop.pull_ne_taken _ _ _ pulled).elim
    | up pulled told read _ _ _ ih =>
      exact fun held => ih ((held.notice pulled (deliver_link_up_notice_true_to_arrive told)).ip
        (.take_failed_v6 (mem := ipMem im) read))
  obtain ⟨_, _, _, pulled, link, ip, _⟩ := maintenance_now_pulls ran
  rw [link, ip]
  rcases pull_drains pulled with ⟨_, drained⟩ | ⟨rfl, -⟩
  · exact drain (drain_link_up_drains drained).2.choose_spec held
  · exact held

theorem set_acquiring4 {active : Bool} (held : PutOffWaits medium a.link a.ip off)
    (ran : Stack.set_acquiring4 lm.mem im.mem a active = ok b) : PutOffWaits medium b.link b.ip off := by
  rw [acquiring_link ran]
  exact set_acquiring4_keeps_ip_property ipKeeper.toIpQuietKeeper ran held

end Upper

end PutOffWaits

end StackGlue.Poll
