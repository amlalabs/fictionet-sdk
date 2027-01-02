import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets

/-! # What the host asks with never fails

From a link that meets its invariant `prepare_ask` answers (`ask_total`, `held_total`). So `prepare` offers a frame while
one is owed: what the host asks with, or the frame owed (`owed_offered`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}

theorem ask_total (inv : StateInv c s q) : ∃ header t, LinkEffect.PrepareAsk lm.mem s header t := by
  have arp {t : lm.State} (inv : StateInv c t q) : ∃ header u, LinkEffect.PrepareArp lm.mem s.now t header u := by
    by_cases early : s.now < t.arp_due
    · exact ⟨_, _, .quiet early⟩
    · obtain ⟨_, _, _, _, post⟩ := request_header_spec inv
      exact ⟨_, _, .request early post.run⟩
  by_cases due : s.now ≥ s.due
  · obtain ⟨len, _, _, _, _, ready⟩ := nd_ready_len_spec s s.now inv.own_len_le
    by_cases some_ : len > 0#usize
    · exact ⟨_, _, .nd due ready.len_run some_⟩
    · obtain ⟨_, next, bound, -⟩ := next_due_spec s inv.own_len_le
      obtain ⟨_, _, tail⟩ := arp (inv.with_due bound)
      exact ⟨_, _, .due due ready.len_run some_ next tail⟩
  · obtain ⟨_, _, tail⟩ := arp inv
    exact ⟨_, _, .idle due tail⟩

theorem held_total (inv : StateInv c s q) : ∃ t, LinkEffect.PrepareHeld lm.mem s t := by
  by_cases due : s.now ≥ s.due
  · obtain ⟨len, _, _, _, _, ready⟩ := nd_ready_len_spec s s.now inv.own_len_le
    by_cases some_ : len > 0#usize
    · exact ⟨_, .nd due ready.len_run some_⟩
    · obtain ⟨_, next, -⟩ := next_due_spec s inv.own_len_le
      exact ⟨_, .due due ready.len_run some_ next⟩
  · exact ⟨_, .idle due⟩

/-- What the host asks nothing with leaves the first frame owed to go. -/
theorem owed_goes {s1 s2 s3 t : lm.State} {now : U64} (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3)
    (free : LinkEffect.deferredAt s3.deferred s3.now = false) (ask : LinkEffect.PrepareAsk lm.mem s3 none t)
    (owed : s3.owed_len ≠ 0#usize) (start : s3.owed_start.val < 8) :
    ∃ header, LinkEffect.PrepareRun lm.mem s now (some header) t := by
  obtain ⟨item, read, -⟩ := Library.ok_of_spec (Slice.index_usize_spec t.owed.to_slice t.owed_start
    (by rw [ask.frame]; simpa [Slice.length, Array.val_to_slice] using start))
  obtain ⟨_, len⟩ := owed_len_of_spec item
  exact ⟨_, .owed settle free ask (by rw [ask.frame]; exact owed) (mem_owed_ref _) read len.run⟩

/-- While a frame is owed and nothing is deferred, `prepare` offers a frame. -/
theorem owed_offered {s1 s2 s3 : lm.State} {now : U64} (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3)
    (free : LinkEffect.deferredAt s3.deferred s3.now = false) (asks : ∃ header t, LinkEffect.PrepareAsk lm.mem s3 header t)
    (owed : s3.owed_len ≠ 0#usize) (start : s3.owed_start.val < 8) :
    ∃ header t, LinkEffect.PrepareRun lm.mem s now (some header) t := by
  obtain ⟨header, t, ask⟩ := asks
  cases header with
  | some => exact ⟨_, _, .asks settle free ask⟩
  | none => exact (owed_goes settle free ask owed start).imp fun _ run => ⟨t, run⟩

end LinkLayerNdBridge
