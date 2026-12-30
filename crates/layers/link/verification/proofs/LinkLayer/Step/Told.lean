import LinkLayer.Effect.Learn
import LinkLayer.Lemmas.Arp.ArriveHeard
import LinkLayer.Lemmas.Arp.ToldPacket
import LinkLayer.Step.Called

/-! # The rows in date of a link are pairs its calls named -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem LinkTold.called {told : List (Nat × List U8)} {s : lm.State} (h : LinkTold told s) :
    ∃ config, LinkCalled config True s := by
  induction h with
  | new ran => exact ⟨_, .new ran⟩
  | learn _ ran ih => exact ⟨_, ih.choose_spec.learn ran⟩
  | arrive _ ran ih => exact ⟨_, ih.choose_spec.arrive ran⟩
  | other _ call ih =>
    cases call with
    | advance ran => exact ⟨_, ih.choose_spec.advance ran⟩
    | @refused now why _ ran => exact ⟨_, ih.choose_spec.refused (now := now) (why := why) ran⟩
    | pull ran => exact ⟨_, ih.choose_spec.pull ran⟩
    | prepare ran => exact ⟨_, ih.choose_spec.prepare ran⟩
    | emit ran => exact ⟨_, ih.choose_spec.emit ran⟩
    | @unsent now why _ ran => exact ⟨_, ih.choose_spec.unsent (now := now) (why := why) ran⟩
    | deferred ran => exact ⟨_, ih.choose_spec.deferred trivial ran⟩
    | unblocked ran => exact ⟨_, ih.choose_spec.unblocked ran⟩
    | want ran => exact ⟨_, ih.choose_spec.want ran⟩
    | want_retry ran => exact ⟨_, ih.choose_spec.want_retry ran⟩
    | header ran => exact ⟨_, ih.choose_spec.header ran⟩
    | wrap ran => exact ⟨_, ih.choose_spec.wrap ran⟩
    | send_to ran => exact ⟨_, ih.choose_spec.send_to ran⟩
    | wrap_resolved ran => exact ⟨_, ih.choose_spec.wrap_resolved ran⟩
    | call ran => exact ⟨_, ih.choose_spec.call ran⟩
    | address4 ran => exact ⟨_, ih.choose_spec.address4 ran⟩
    | request ran => exact ⟨_, ih.choose_spec.request ran⟩
    | set_ipv4_broadcasts ran => exact ⟨_, ih.choose_spec.set_ipv4_broadcasts ran⟩
    | set_hardware_addr ran => exact ⟨_, ih.choose_spec.set_hardware_addr ran⟩
    | set_receive_limit ran => exact ⟨_, ih.choose_spec.set_receive_limit ran⟩

private theorem toldKeeper (told : List (Nat × List U8)) :
    Keeper (lm := lm) (fun s => (LinkCoherent s ∧ Distinct s) ∧ ToldRows told s) (fun p => packetClaim p.val ∈ told) where
  advance {a now} _ h := ⟨neighbourReadyKeeper.advance trivial h.1,
    h.2.step (le_advancedNow a.now now) rfl fun _ member => .inl member⟩
  unch h same step := ⟨neighbourReadyKeeper.unch h.1 same step,
    h.2.step (congrArg (·.val) step.clock).ge step.broadcasts fun _ member => .inl (same.1 ▸ member)⟩
  dfs h ran := ⟨neighbourReadyKeeper.dfs h.1 ran, h.2.destination ran⟩
  resolve4 h clock ran := ⟨neighbourReadyKeeper.resolve4 h.1 clock ran, h.2.resolve4 ran⟩
  requestHeader h ran := ⟨neighbourReadyKeeper.requestHeader h.1 ran, h.2.requestHeader ran⟩
  writeRequest h ran := ⟨neighbourReadyKeeper.writeRequest h.1 ran, h.2.writeRequest ran⟩
  failDueArp h clock ran := ⟨neighbourReadyKeeper.failDueArp h.1 clock ran, h.2.failDueArp ran⟩
  arp named h ran := ⟨neighbourReadyKeeper.arp trivial h.1 ran, h.2.arp h.1 named ran⟩
  notice _ fewer h := ⟨neighbourReadyKeeper.notice trivial fewer h.1, h.2.same rfl rfl⟩

theorem other_told {told : List (Nat × List U8)} {config : memory.Config} {defers : Prop} {s s_ : lm.State}
    (called : LinkCalled config defers s)
    (h : ToldRows told s) (call : OtherCall s s_) : ToldRows told s_ := by
  have K := toldKeeper (lm := lm) told
  have both := And.intro called.ready.2.1 h
  have hintOnly {request answer} (ran : lm.layer.header s request = ok (answer, s_)) : ToldRows told s_ := by
    have frame := (header_preserves_coherent both.1.1 ran).1
    exact h.same ((congrArg clockParts frame).trans rfl) ((congrArg (·.neighbours) frame).trans rfl)
  cases call with
  | advance ran => exact (K.advanced both ran).2
  | @refused now why _ ran =>
    rw [← Library.ok_inj ((refused_eq lm.mem s now why).symm.trans ran)]
    exact h
  | pull ran => exact (pull_preserves K both ran).2
  | prepare ran => exact (prepare_preserves K.sending both ran).2
  | emit ran => exact (emit_preserves K.sending both ran).2
  | @unsent _ why _ ran => exact (unsent_preserves (why := why) K.sending both ran).2
  | deferred ran => exact (deferred_preserves K both ran).2
  | unblocked ran => exact (unblocked_preserves K both ran).2
  | want ran => exact (want_preserves K.sending both ran).2
  | want_retry ran => exact (want_preserves K.sending both (want_of_want_retry lm.mem ran)).2
  | header ran => exact hintOnly ran
  | wrap ran => exact (wrap_preserves K.sending both ran).2
  | send_to ran => exact hintOnly (header_of_send_to lm.mem _ _ _ _ ran).choose_spec
  | wrap_resolved ran => exact (wrap_resolved_preserves K.sending both ran).2
  | call ran => exact (call_preserves K both ran).2
  | address4 ran => exact (K.step both (address4_step_kept ran) id).2
  | request ran => exact (K.step both (request_step_kept ran)).2
  | set_ipv4_broadcasts ran => exact h.set_ipv4_broadcasts both.1.1 ran
  | set_hardware_addr ran =>
    rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
    split at ran
    · split at ran <;> cases ran
      · exact h
      · exact h
    all_goals cases ran; exact h
  | set_receive_limit ran =>
    have keep := set_receive_limit_keeps_parts lm.mem ran
    exact h.step (by rw [keep.now]) (by simp only [broadcastParts, keep.ipv4_broadcasts, keep.broadcasts_len])
      fun _ member => .inl (by rwa [keep.neighbours] at member)

theorem LinkTold.rows {told : List (Nat × List U8)} {s : lm.State} (h : LinkTold told s) : ToldRows told s := by
  induction h with
  | @new config arenas medium address sources deviceMtu s ran =>
    intro n member live
    rw [link_new_rows config arenas medium address sources deviceMtu s ran] at member
    rw [List.eq_of_mem_replicate member, LinkEffect.no_neighbour_eq] at live
    cases live.1
  | learn before ran ih =>
    exact (ih.more (List.subset_cons_self _ _)).learn before.called.choose_spec.ready.2.1 List.mem_cons_self (merge_of_learn ran)
  | @arrive told s now frame answer s_ before ran ih =>
    refine (arrive_heard (toldKeeper _) ⟨before.called.choose_spec.ready.2.1, ih.more (List.subset_append_right _ _)⟩
      (fun p carries => List.mem_append_left _ ?_) ran).2
    rw [claim_of_carried carries, Option.toList_some, List.mem_singleton]
  | other before call ih => exact other_told before.called.choose_spec ih call

end LinkLayerTop
