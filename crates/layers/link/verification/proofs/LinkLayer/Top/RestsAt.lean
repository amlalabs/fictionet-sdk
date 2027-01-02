import LinkLayer.Top.PullSettles

/-! # A link that is settled once it is told the time

Link's clock may be behind the time of the next call. `RestsAt now`: told that time, the link is settled, so no wait of its for
a neighbor or an address is over then. Every call of the sending side keeps it, and so does a pull. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerForm LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {now : U64}

/-- Link is settled at `now` once it is told that time. -/
def RestsAt (now : U64) (link : lm.State) : Prop := ∃ start, LinkSettled now start (advancedLink link now)

theorem LinkSettled.rests (kept : LinkSettled now a b) : RestsAt now b := ⟨a, keeper.advance kept⟩

namespace RestsAt

/-- A call that may move the hint of the ARP table, and does nothing else. -/
private theorem hint (rests : RestsAt now a) (frame : b = { a with neighbour_hint := b.neighbour_hint })
    (coherent : LinkCoherent a → LinkCoherent b) : RestsAt now b := by
  obtain ⟨start, kept⟩ := rests
  refine ⟨start, kept.of_frame ?_ fun held => (coherent (held.of_unchanged ⟨rfl, rfl, rfl⟩)).of_unchanged ⟨rfl, rfl, rfl⟩⟩
  generalize b.neighbour_hint = hint at frame
  subst frame
  rfl

unseal limited in
theorem any_limit {limit : Usize} (rests : RestsAt now a) : RestsAt now (limited limit a) :=
  have ⟨start, kept⟩ := rests
  ⟨start, kept.of_frame rfl (LinkCoherent.of_unchanged · ⟨rfl, rfl, rfl⟩)⟩

/-- **Every call of the sending side** keeps it. -/
theorem keeper : SendKeeper (lm := lm) now (RestsAt now) where
  advance := fun ⟨start, kept⟩ => ⟨start, LinkSettled.keeper.advance kept⟩
  dfs rests ran := rests.hint (destination_for_send_frame ran) (destination_for_send_preserves_coherent · ran)
  step := fun reached ⟨start, kept⟩ step =>
    ⟨start, LinkSettled.keeper.advance (LinkSettled.keeper.step reached (advancedLink_at reached ▸ kept) step)⟩

theorem header {request answer} (rests : RestsAt now a) (run : lm.layer.header a request = ok (answer, b)) : RestsAt now b :=
  rests.hint (header_frame lm.mem run) fun held => (header_preserves_coherent held run).2

theorem send_to {request answer} (rests : RestsAt now a) (run : Link.send_to lm.mem a request = ok (answer, b)) : RestsAt now b :=
  have ⟨_, header⟩ := header_of_send_to lm.mem _ _ _ _ run
  rests.header header

theorem pull {answer} (rests : RestsAt now a) (run : lm.takes.pull a now = ok (answer, b)) : RestsAt now b :=
  have ⟨start, kept⟩ := rests
  ⟨start, (kept.pull (pull_advanced run)).1⟩

/-- Told the time, the link is settled. -/
theorem advanced (rests : RestsAt now a) (run : Link.advance lm.mem a now = ok b) : ∃ start, LinkSettled now start b :=
  have ⟨start, kept⟩ := rests
  ⟨start, Library.ok_inj ((advance_eq lm.mem a now).symm.trans run) ▸ kept⟩

/-- So it is where its clock is at the time. -/
theorem settled (rests : RestsAt now a) (reached : min now.val (U64.max - 1) ≤ a.now.val) : ∃ start, LinkSettled now start a :=
  have ⟨start, kept⟩ := rests
  ⟨start, advancedLink_at reached ▸ kept⟩

end RestsAt

#print axioms RestsAt.keeper
#print axioms RestsAt.header
#print axioms RestsAt.pull
#print axioms RestsAt.advanced
#print axioms RestsAt.settled

end LinkLayerTop
