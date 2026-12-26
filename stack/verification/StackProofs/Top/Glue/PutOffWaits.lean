import LinkLayer.Top.Deps.TopDeps
import IpLayer.Top.PutOffKept
import LinkLayer.Top.LookupsKept
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls

/-! # What IP put off, Link still waits for

IP offered a message, Link could not send it yet, and IP keeps the hop and when to offer the message again.
`PutOffWaits medium link ip`: as long as IP waits, Link asks no more for that hop, so it would refuse the message again;
and for an IPv6 hop, which is no group, Link may owe IP the notice of the end instead.
Where IP waits for progress of Link and names no time, IP hears of the end of the lookup. Only on Ethernet does IP wait.

A call that ends no lookup and starts no wait keeps this (`PutOffWaits.link`, `PutOffWaits.ip`). A frame that Link
takes and a notice end what waits. Here are the frames, the pulls and the turns of the transports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState LinkLayerTop IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {medium : fictionet_layer_link.Medium} {l l' : ArrayLink} {i i' : StackEffect.StackIp R MB}

structure PutOffWaits (medium : fictionet_layer_link.Medium) (link : ArrayLink) (ip : StackEffect.StackIp R MB) : Prop where
  named : ¬ PutOffUnnamed ip
  ethernet : ∀ {t hop}, PutOff ip t hop → medium = .Ethernet
  waits : ∀ (hop : Std.Array U8 4#usize) t, PutOff ip t (IpLayerWire.addrOf (.V4 hop)) →
    WaitsUntil link (core.num.U32.from_be_bytes hop) t ∨
      LookupOwed link (core.num.U32.from_be_bytes hop) ∧ ∀ later, PutOff ip later (IpLayerWire.addrOf (.V4 hop))
  single : ∀ {t} {hop : Std.Array U8 16#usize}, PutOff ip t (IpLayerWire.addrOf (.V6 hop)) →
    FictionetSpec.Ip.Host.multicast6 (IpLayerWire.addrOf (.V6 hop)) = false
  waits6 : ∀ (hop : Std.Array U8 16#usize) (t : U64), t.val < U64.max → PutOff ip t (IpLayerWire.addrOf (.V6 hop)) →
    WaitsUntil6 link (core.num.U128.from_be_bytes hop) t ∨
      0 < link.owed_up_len.val ∧ ∀ later, PutOff ip later (IpLayerWire.addrOf (.V6 hop))

/-- `PutOffWaits` on the stack in a poll. A lookup that is put off is not Link's yet: IP hears of it when the lookups
have their turn. -/
def PutOffHeld (medium : fictionet_layer_link.Medium) (s : Stack R MB) : Prop :=
  s.lookups = .PutOff ∨ PutOffWaits medium s.link s.ip

namespace PutOffWaits

/-- Link's calls that keep the lookups. -/
theorem link (held : PutOffWaits medium l i) (kept : LookupsKept l l') : PutOffWaits medium l' i :=
  ⟨held.named, held.ethernet, fun hop t put => (held.waits hop t put).imp kept.waits (·.imp_left kept.owed), held.single,
    fun hop t small put => (held.waits6 hop t small put).imp kept.waits6 (·.imp_left kept.notices)⟩

/-- IP's calls that start no wait. -/
theorem ip (held : PutOffWaits medium l i) (kept : PutOffKept i i') : PutOffWaits medium l i' :=
  ⟨kept.named held.named, fun {t _} put => held.ethernet ((kept.same put t).mp put), fun hop t put =>
    (held.waits hop t ((kept.same put t).mp put)).imp_right (·.imp_right fun all later => (kept.same put later).mpr (all later)),
    fun {t _} put => held.single ((kept.same put t).mp put), fun hop t small put =>
    (held.waits6 hop t small ((kept.same put t).mp put)).imp_right
      (·.imp_right fun all later => (kept.same put later).mpr (all later))⟩

/-- IP waits for nothing. -/
theorem idle (nothing : NoWait i) : PutOffWaits medium l i :=
  ⟨(nothing.not_put_off (t := 0#u64) (hop := [])).2, fun put => (nothing.not_put_off.1 put).elim,
    fun _ _ put => (nothing.not_put_off.1 put).elim, fun put => (nothing.not_put_off.1 put).elim,
    fun _ _ _ put => (nothing.not_put_off.1 put).elim⟩

/-- IP waits for nothing once Link took a frame. -/
theorem unblocked (ran : (StackDriven.Prepare.ipTakes R MB).LayerInst.unblocked i = ok i') : PutOffWaits medium l i' :=
  .idle (unblocked_no_wait (mem := ipMem R MB) ran)

/-- A call that ends every wait without a time. -/
theorem timed (held : PutOffWaits medium l i) (kept : PutOffKept i i')
    (over : ∀ {t hop}, PutOff i' t hop → PutOff i t hop ∧ ∃ later, ¬ PutOff i later hop)
    (waits : ∀ {address t}, WaitsUntil l address t → WaitsUntil l' address t)
    (waits6 : ∀ {hop : Std.Array U8 16#usize} {t}, PutOff i' t (IpLayerWire.addrOf (.V6 hop)) →
      WaitsUntil6 l (core.num.U128.from_be_bytes hop) t → WaitsUntil6 l' (core.num.U128.from_be_bytes hop) t) :
    PutOffWaits medium l' i' :=
  have after := held.ip kept
  ⟨after.named, after.ethernet, fun hop t put =>
    have ⟨before, later, over⟩ := over put
    .inl (waits ((held.waits hop t before).resolve_right fun owed => over (owed.2 later))),
    after.single, fun hop t small put =>
    have ⟨before, later, over⟩ := over put
    .inl (waits6 put ((held.waits6 hop t small before).resolve_right fun owed => over (owed.2 later)))⟩

/-- A notice that Link hands up ends a wait without a time. -/
theorem notice (held : PutOffWaits medium l i) {now : U64} {notice answer}
    (pulled : StackDriven.Prepare.linkTakes.pull l now = ok (.Up notice, l'))
    (ran : (StackDriven.Prepare.ipTakes R MB).arrive i now notice = ok (answer, i')) : PutOffWaits medium l' i' :=
  held.timed (.arrive StackDriven.ipMem_laws ran)
    (notice_put_off StackDriven.ipMem_laws (pull_no_packet pulled) ran) (·.pull pulled) fun {hop _} put waits =>
      (waits.pull pulled).resolve_right fun ⟨_, is, failed⟩ => by
        subst is
        exact unreachable_put_off ran (failed ▸ put)

theorem ipKeeper : IpKeeper (R := R) (MB := MB) (PutOffWaits medium l) where
  arrive ran held := held.ip (.arrive StackDriven.ipMem_laws ran)
  unblocked ran _ := .unblocked ran
  lower_progress ran held := held.ip (.lower_progress ran)
  set_acquiring4 ran held := held.ip (.set_acquiring4 ran)
  emit ran held := held.ip (.emit ran)
  unsent {_ _ now why} ran held := held.ip (.unsent (now := now) (why := why) ran)
  want ran held := held.ip (.want ran)
  wrap ran held := held.ip (.wrap ran)
  prepare ran held := held.ip (.prepare StackDriven.ipMem_laws ran)
  expire ran held := held.ip (.expire StackDriven.ipMem_laws ran)
  path_too_big ran held := held.ip (.path_too_big ran)
  refused ran held := held.ip (.refused ran)
  release ran held := held.ip (.release ran)
  take_failed_v6 ran held := held.ip (.take_failed_v6 (mem := ipMem R MB) ran)
  path_mtu_clock _ held := held.ip (.host _)

theorem linkKeeps : LinkSendKeeps fun _ link => PutOffWaits medium link i where
  send_to held ran := held.link (.send_to ran)
  want held ran := held.link (.want ran)
  wrap_resolved held ran := held.link (.wrap_resolved ran)

section Upper

variable {V : Type} {upper : Upper V} {a b : Stack R MB} {u u' : V}

theorem deliver_frame {octets} (held : PutOffWaits medium a.link a.ip)
    (ran : Stack.deliver_frame upper a u octets = ok (b, u')) : PutOffWaits medium b.link b.ip := by
  obtain ⟨answer, arrived, _, took⟩ := deliver_frame_link ran
  by_cases done : answer = .Done
  · exact .unblocked (took done)
  · exact (deliver_frame_keeps_ip_property ipKeeper.toIpAnswerKeeper _ (fun _ => ipKeeper.arrive) ran held).link
      (.arrive arrived done)

theorem maintenance {changed} (held : PutOffWaits medium a.link a.ip)
    (ran : Stack.poll_maintenance_now upper a u = ok (changed, b, u')) : PutOffWaits medium b.link b.ip := by
  have drain : ∀ {l i w r} {now : U64}, StackEffect.DrainRun (R := R) (MB := MB) upper now l i w r →
      PutOffWaits medium l i → PutOffWaits medium r.1 r.2.1 := by
    intro l i w r now run
    induction run with
    | stop pulled => exact (·.link (.pull pulled))
    | taken pulled => exact (LinkLayerTop.pull_ne_taken _ _ _ pulled).elim
    | up pulled told read _ _ _ ih =>
      exact fun held => ih ((held.notice pulled (deliver_link_up_notice_true_to_arrive told)).ip
        (.take_failed_v6 (mem := ipMem R MB) read))
  obtain ⟨_, _, _, pulled, link, ip, _⟩ := maintenance_now_pulls ran
  rw [link, ip]
  rcases pull_drains pulled with ⟨_, drained⟩ | ⟨rfl, -⟩
  · exact drain (drain_link_up_drains drained).2.choose_spec held
  · exact held

theorem set_acquiring4 {active : Bool} (held : PutOffWaits medium a.link a.ip)
    (ran : Stack.set_acquiring4 a active = ok b) : PutOffWaits medium b.link b.ip := by
  rw [acquiring_link ran]
  exact set_acquiring4_keeps_ip_property ipKeeper.toIpQuietKeeper ran held

end Upper

end PutOffWaits

end StackGlue.Poll
