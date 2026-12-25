import LinkLayer.Effect.Discovery.Install
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Lemmas.Arp.EmptySpacedCalls
import LinkLayer.Top.EmptySpaced

/-! # The calls of a configuration, and a taught pair, keep `EmptySpaced`

These calls run at the link's own clock, which may be behind the caller's. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp.EmptySpaced

variable {a b : ArrayLink}

theorem address4 {request : fictionet_interface_packets.Address4Request} (h : EmptySpaced a)
    (ran : Link.address4 Mem a request = ok b) : EmptySpaced b :=
  emptySpacedKeeper.step h (address4_step_kept ran) id

theorem request {now : U64} {request : fictionet_interface_packets.AddressRequest} (h : EmptySpaced a)
    (ran : discovery.Link.request Mem a now request = ok b) : EmptySpaced b :=
  emptySpacedKeeper.step h (request_step_kept ran)

/-- A pair the program teaches the link. -/
theorem taught {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {merged : Bool} (h : EmptySpaced a)
    (ran : Link.learn Mem a address mac now .Yes .No = ok (merged, b)) : EmptySpaced b :=
  EmptySpacedAt.learn h ran

private theorem broadcastsLoop {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem a at_ b) (h : EmptySpaced a) :
    EmptySpaced b := by
  induction run with
  | done _ => exact h
  | @clear cur mid final at_ atNext s sMut back entry row put _ _ _ _ forget asMut write _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut cur.neighbours = ok (sMut, back) at asMut
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds cur.neighbours at_ row put write
    refine ih (EmptySpacedAt.written (rows := cur.neighbours) h (wrote _) fun empty t asked => ?_)
    rcases clearedRow_cases row (forgottenHintLink cur at_).now with ⟨gone, _⟩ | ⟨stays, _⟩
    · rw [gone] at asked; simp [LinkEffect.no_neighbour_eq] at asked
    · rw [stays] at empty; cases empty
  | keep _ _ _ _ _ _ ih => exact ih h

theorem set_ipv4_broadcasts {broadcasts : Slice U32} (h : EmptySpaced a)
    (ran : Link.set_ipv4_broadcasts Mem a broadcasts = ok b) : EmptySpaced b := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect Mem a broadcasts b).mp ran
  have looped := broadcastsLoop run.loopRun h
  have trimmed := (trim_neighbours_effect Mem w.afterLoop w.afterTrim).mp run.trimCall
  rw [run.outEq]
  generalize w.afterTrim = afterTrim at trimmed
  cases trimmed
  exact looped

end LinkLayerArp.EmptySpaced
