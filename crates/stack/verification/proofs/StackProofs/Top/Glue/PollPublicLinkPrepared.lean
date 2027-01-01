import LinkLayer.Top.SendAnyLimit
import LinkLayer.Top.EthernetAt
import LinkLayer.Top.NoneDue
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedLink

/-! # Link inside a step below the transports

Before the step Link may be behind the clock its log has come to. Its first `prepare` moves the clock and
answers as a link that stands at the log (`LinkRelated`). On Ethernet Link's invariant holds there. -/

open Aeneas Aeneas.Std Result fictionet_stack
open LinkLayerTop LinkReceiveLimit

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {link next : p.link.State}

/-- Link stands at a log. -/
def LinkRelated (b : PublicBase p) (link : p.link.State) : Prop := ∃ l h, b.link.Rel₁ link l h

namespace LinkRelated

theorem header {request answer} (related : LinkRelated b link)
    (ran : p.link.takes.LayerInst.header link request = ok (answer, next)) : LinkRelated b next := by
  obtain ⟨_, _, rel⟩ := related
  obtain ⟨_, _, run, kept, -⟩ := b.link.m₁.header request rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans ran)
  exact ⟨_, _, kept⟩

/-- A related link has no limit; a header of the link with one leads to its `limited`. -/
theorem header_unlimited {request answer} (related : LinkRelated b (limited core.num.Usize.MAX link))
    (ran : p.link.takes.LayerInst.header link request = ok (answer, next)) :
    LinkRelated b (limited core.num.Usize.MAX next) :=
  related.header ((header_any_limit link _ request).trans ((congrArg (Std.bind · _) ran).trans (Std.bind_ok ..)))

theorem want {request} {now : U64} (related : LinkRelated b link)
    (ran : p.link.takes.LayerInst.want link now request = ok next) : LinkRelated b next := by
  obtain ⟨_, _, rel⟩ := related
  obtain ⟨_, _, run, kept, -⟩ := b.link.m₁.want now request rel
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact ⟨_, _, kept⟩

theorem prepare {o} {now : U64} (related : LinkRelated b link)
    (ran : p.link.takes.LayerInst.prepare link now = ok (o, next)) : LinkRelated b next := by
  obtain ⟨_, _, rel⟩ := related
  obtain ⟨_, _, _, run, kept, -⟩ := b.link.m₁.prepare now rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans ran)
  exact ⟨_, _, kept⟩

private theorem whole (limit : link.receive_limit = core.num.Usize.MAX) : limited core.num.Usize.MAX link = link :=
  limited_same ((receive_limit_eq p.link.mem link).trans (congrArg ok limit))

private theorem read (related : LinkRelated b link) :
    link.medium = b.medium ∧ (b.medium = .Ethernet → EthernetAt link ∧ link.unreachable_ms.val ≤ 3000) := by
  obtain ⟨_, _, rel⟩ := related
  rw [b.linkRel] at rel
  have hold := b.linkHold
  generalize b.medium = medium at rel ⊢
  unfold configuredLinkLogRelForMedium at rel
  split at rel
  · obtain ⟨⟨_, body⟩, -⟩ := rel
    exact ⟨body.inv.medium, nofun⟩
  · split at rel <;> obtain ⟨⟨_, body⟩, limit⟩ := rel
    · exact ⟨body.inv.medium, fun _ => ⟨.inl ⟨_, _, (whole limit).symm ▸ body.inv, (whole limit).symm ▸ body.solicit_at⟩,
        body.inv.unreachable_eq.symm.trans_le hold⟩⟩
    · exact ⟨body.inv.shadow.medium, fun _ => ⟨.inr ⟨_, _, (whole limit).symm ▸ body.inv⟩,
        body.inv.shadow.unreachable_eq.symm.trans_le hold⟩⟩

/-- After a `prepare` that had nothing to send, Link's timers are after its clock. -/
theorem none_due {t : U64} (related : LinkRelated b link) (early : t.val < U64.max / 2) (there : next.now.val ≤ t.val)
    (ran : p.link.takes.LayerInst.prepare link t = ok (none, next)) (never : next.deferred = .Never) :
    LinkLayerForm.NoneDue next t := by
  obtain ⟨_, _, rel⟩ := related
  rw [b.linkRel] at rel
  generalize b.medium = medium at rel
  unfold configuredLinkLogRelForMedium at rel
  split at rel
  · exact rel.1.none_due early there ran
  · split at rel
    · exact rel.1.none_due early there ran never
    · exact rel.1.none_due early there ran never

theorem medium (related : LinkRelated b link) : link.medium = b.medium := related.read.1

theorem ethernet (related : LinkRelated b link) (medium : b.medium = .Ethernet) : EthernetAt link := (related.read.2 medium).1

theorem hold (related : LinkRelated b link) (medium : b.medium = .Ethernet) : link.unreachable_ms.val ≤ 3000 :=
  (related.read.2 medium).2

end LinkRelated

/-- The first `prepare` of a step answers as it would for a link that stands at its log. -/
theorem ColdWildcardStagedLower.prepared {stack : stackOn! p.link p.ip} {cfg e4 g4 g6 six ctor target ll lh il ih}
    (staged : ColdWildcardStagedLower b.link b.linkClock cfg e4 g4 g6 six ctor stack target ll lh il ih) :
    ∃ there, LinkRelated b there ∧
      p.link.takes.LayerInst.prepare stack.link stack.last_now = p.link.takes.LayerInst.prepare there stack.last_now :=
  ⟨_, ⟨_, _, b.linkClock.at_target staged.link⟩, b.linkClock.prepare_bridge staged.link staged.targetTime⟩

end StackGlue.Poll
