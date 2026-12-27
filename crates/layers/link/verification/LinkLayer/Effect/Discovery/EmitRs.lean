import CoreProofs.Lemmas.CountedLength
import Library
import LinkLayer.Effect.WhenIs
import FictionetLayerLink

/-! # What `discovery::Link::emit_rs` does, step by step

`LinkLayer.Top.Solicited` says it for the users of the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The steps of an `emit_rs` that returns: the header into `framed`, the solicitation
`message` into its `body`, the count `sent`, the time `next` of the following one. -/
structure EmitRsRun (s s' : Link M A N O N6 R6 D6 Ow OU) (now : U64) (out out' : Slice U8)
    (message : ndwire.NdOut) (framed body packet : Slice U8) (back : Slice U8 → Slice U8)
    (sent : U8) (next due : U64) : Prop where
  source : nd.Nd.assigned_source mem s.nd = ok message.source
  asks : message.header = .RouterSolicitation ∧ message.destination = nd.ALL_ROUTERS ∧
    message.option = if message.source = 0#u128 then .Nothing else .Source
  station : nd.group_link nd.ALL_ROUTERS = ok message.to
  header : write_header out message.to s.address IPV6 = ok framed
  behind : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) framed
    { start := HEADER } = ok (body, back)
  written : ndwire.write message s.address body = ok packet
  frame : out' = back packet
  counted : s.nd.solicitations + 1#u8 = ok sent
  planned : s.nd.last_rs ≠ .At now → sent < nd.MAX_RTR_SOLICITATIONS →
    discovery.active_at (core.num.U64.saturating_add now nd.RTR_SOLICITATION_INTERVAL_MS) = ok next
  last : s.nd.last_rs = .At now ∨ ¬ sent < nd.MAX_RTR_SOLICITATIONS → next = core.num.U64.MAX
  link : s' = { s with
    nd := { s.nd with solicitations := sent, solicit_at := next, last_rs := .At now }
    due := due }

theorem emit_rs_effect {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {out out' : Slice U8}
    (run : discovery.Link.emit_rs mem s now out = ok (s', out')) :
    ∃ message framed body packet back sent next due,
      EmitRsRun mem s s' now out out' message framed body packet back sent next due := by
  unfold discovery.Link.emit_rs at run
  obtain ⟨source, assigned, run⟩ := Library.bind_ok_inv run
  obtain ⟨option, chosen, run⟩ := Library.bind_ok_inv run
  obtain ⟨group, station, run⟩ := Library.bind_ok_inv run
  obtain ⟨framed, header, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨body, back⟩, behind, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨packet, wrote, run⟩ := Library.bind_ok_inv run
  obtain ⟨answered, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨sent, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨whole, next⟩, planned, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨due, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨left, right⟩ := Library.ok_pair_inj run
  have option_eq : option = if source = 0#u128 then .Nothing else .Source := by
    split at chosen <;> simp_all
  have answered_iff : answered = true ↔ s.nd.last_rs = .At now := by
    rw [LinkLayerState.when_is_spec, ok.injEq] at told
    rw [← told]
    cases s.nd.last_rs <;> simp
  have plan : whole = back packet ∧
      (s.nd.last_rs ≠ .At now → sent < nd.MAX_RTR_SOLICITATIONS →
        discovery.active_at (core.num.U64.saturating_add now nd.RTR_SOLICITATION_INTERVAL_MS) = ok next) ∧
      (s.nd.last_rs = .At now ∨ ¬ sent < nd.MAX_RTR_SOLICITATIONS → next = core.num.U64.MAX) := by
    split at planned
    · rename_i more
      simp only [Bool.and_eq_true, decide_eq_true_eq, answered_iff] at more
      simp only [lift, Std.bind_ok] at planned
      obtain ⟨_, at_, planned⟩ := Library.bind_ok_inv planned
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj planned
      exact ⟨rfl, fun _ _ => at_, fun over => absurd over (by tauto)⟩
    · rename_i none_
      simp only [Bool.and_eq_true, decide_eq_true_eq, answered_iff] at none_
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj planned
      exact ⟨rfl, fun fresh few => absurd ⟨fresh, few⟩ none_, fun _ => rfl⟩
  exact ⟨⟨.RouterSolicitation, source, nd.ALL_ROUTERS, group, option, .Never⟩, framed, body, packet, back,
    sent, next, due,
    { source := assigned
      asks := ⟨rfl, rfl, option_eq⟩
      station := station
      header := header
      behind := behind
      written := wrote
      frame := right.symm.trans plan.1
      counted := counted
      planned := plan.2.1
      last := plan.2.2
      link := left.symm }⟩

/-- A header that is written had room. -/
theorem write_header_fits {out framed : Slice U8} {dst src : Std.Array U8 6#usize} {kind : U16}
    (run : write_header out dst src kind = ok framed) : 14 ≤ out.length := by
  unfold write_header at run
  obtain ⟨⟨_, _⟩, first, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨dst', _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, second, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨src', _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, third, run⟩ := Library.bind_ok_inv run
  have fits := (Counted.len_index_mut_range third).2.1
  rw [(Counted.len_index_mut_range second).2.2 src',
    (Counted.len_index_mut_range first).2.2 dst'] at fits
  exact fits

end LinkEffect
