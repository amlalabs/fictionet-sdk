import LinkLayer.Lemmas.Arp.ArriveHeard
import LinkLayer.Lemmas.Arp.ToldPacket
import LinkLayer.Step.Called

/-! # The rows in date of a link are pairs its calls named -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

theorem LinkTold.called {told : List (Nat × List U8)} {s : ArrayLink} (h : LinkTold told s) :
    ∃ places, LinkCalled places True s := by
  induction h with
  | new ran => exact ⟨_, .new ran rfl⟩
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

/-- Every link that calls lead to has its list. -/
theorem LinkCalled.told {places : Usize} {defers : Prop} {s : ArrayLink}
    (h : LinkCalled places defers s) : ∃ told, LinkTold told s := by
  induction h with
  | new ran _ => exact ⟨_, .new ran⟩
  | learn _ ran ih => exact ⟨_, ih.choose_spec.learn ran⟩
  | arrive _ ran ih => exact ⟨_, ih.choose_spec.arrive ran⟩
  | advance _ ran ih => exact ⟨_, ih.choose_spec.other (.advance ran)⟩
  | @refused _ now why _ _ ran ih => exact ⟨_, ih.choose_spec.other (.refused (now := now) (why := why) ran)⟩
  | pull _ ran ih => exact ⟨_, ih.choose_spec.other (.pull ran)⟩
  | prepare _ ran ih => exact ⟨_, ih.choose_spec.other (.prepare ran)⟩
  | emit _ ran ih => exact ⟨_, ih.choose_spec.other (.emit ran)⟩
  | @unsent _ now why _ _ ran ih => exact ⟨_, ih.choose_spec.other (.unsent (now := now) (why := why) ran)⟩
  | deferred _ _ ran ih => exact ⟨_, ih.choose_spec.other (.deferred ran)⟩
  | unblocked _ ran ih => exact ⟨_, ih.choose_spec.other (.unblocked ran)⟩
  | want _ ran ih => exact ⟨_, ih.choose_spec.other (.want ran)⟩
  | want_retry _ ran ih => exact ⟨_, ih.choose_spec.other (.want_retry ran)⟩
  | header _ ran ih => exact ⟨_, ih.choose_spec.other (.header ran)⟩
  | wrap _ ran ih => exact ⟨_, ih.choose_spec.other (.wrap ran)⟩
  | send_to _ ran ih => exact ⟨_, ih.choose_spec.other (.send_to ran)⟩
  | wrap_resolved _ ran ih => exact ⟨_, ih.choose_spec.other (.wrap_resolved ran)⟩
  | call _ ran ih => exact ⟨_, ih.choose_spec.other (.call ran)⟩
  | address4 _ ran ih => exact ⟨_, ih.choose_spec.other (.address4 ran)⟩
  | request _ ran ih => exact ⟨_, ih.choose_spec.other (.request ran)⟩
  | set_ipv4_broadcasts _ ran ih => exact ⟨_, ih.choose_spec.other (.set_ipv4_broadcasts ran)⟩
  | set_hardware_addr _ ran ih => exact ⟨_, ih.choose_spec.other (.set_hardware_addr ran)⟩
  | set_receive_limit _ ran ih => exact ⟨_, ih.choose_spec.other (.set_receive_limit ran)⟩

private theorem toldKeeper (told : List (Nat × List U8)) :
    Keeper (fun s => (LinkCoherent s ∧ Distinct s) ∧ ToldRows told s) (fun p => packetClaim p.val ∈ told) where
  unch h same step := ⟨neighbourReadyKeeper.unch h.1 same step,
    h.2.step step.clock.not_back step.broadcasts fun _ member => .inl (same.1 ▸ member)⟩
  dfs h ran := ⟨neighbourReadyKeeper.dfs h.1 ran, h.2.destination ran⟩
  resolve4 h clock ran := ⟨neighbourReadyKeeper.resolve4 h.1 clock ran, h.2.resolve4 ran⟩
  requestHeader h ran := ⟨neighbourReadyKeeper.requestHeader h.1 ran, h.2.requestHeader ran⟩
  writeRequest h ran := ⟨neighbourReadyKeeper.writeRequest h.1 ran, h.2.writeRequest ran⟩
  failDueArp h clock ran := ⟨neighbourReadyKeeper.failDueArp h.1 clock ran, h.2.failDueArp ran⟩
  arp named h ran := ⟨neighbourReadyKeeper.arp trivial h.1 ran, h.2.arp h.1 named ran⟩
  notice _ fewer h := ⟨neighbourReadyKeeper.notice trivial fewer h.1, h.2.same rfl rfl⟩

private theorem other_told {told : List (Nat × List U8)} {places : Usize} {defers : Prop} {s s_ : ArrayLink}
    (called : LinkCalled places defers s)
    (h : ToldRows told s) (call : OtherCall s s_) : ToldRows told s_ := by
  have K := toldKeeper told
  have both := And.intro called.ready.2.1 h
  have hintOnly {request answer} (ran : linkLayer.header s request = ok (answer, s_)) : ToldRows told s_ := by
    have frame := (header_preserves_coherent both.1.1 ran).1
    exact h.same ((congrArg clockParts frame).trans rfl) ((congrArg (·.neighbours) frame).trans rfl)
  cases call with
  | advance ran => exact (K.step both (advance_step_kept ran)).2
  | @refused now why _ ran =>
    rw [← Library.ok_inj ((refused_eq Mem s now why).symm.trans ran)]
    exact h
  | pull ran => exact (pull_preserves K both ran).2
  | prepare ran => exact (prepare_preserves K both ran).2
  | emit ran => exact (emit_preserves K both ran).2
  | @unsent _ why _ ran => exact (unsent_preserves (why := why) K both ran).2
  | deferred ran => exact (deferred_preserves K both ran).2
  | unblocked ran => exact (unblocked_preserves K both ran).2
  | want ran => exact (want_preserves K both ran).2
  | want_retry ran => exact (want_preserves K both (want_of_want_retry Mem ran)).2
  | header ran => exact hintOnly ran
  | wrap ran => exact (wrap_preserves K both ran).2
  | send_to ran => exact hintOnly (header_of_send_to Mem _ _ _ _ ran).choose_spec
  | wrap_resolved ran => exact (wrap_resolved_preserves K both ran).2
  | call ran => exact (call_preserves K both ran).2
  | address4 ran => exact (K.step both (address4_step_kept ran) id).2
  | request ran => exact (K.step both (request_step_kept ran)).2
  | set_ipv4_broadcasts ran => exact h.set_ipv4_broadcasts both.1.1 ran
  | set_hardware_addr ran =>
    rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
    split at ran
    · split at ran <;> cases ran
      · exact h
      · exact (K.step both (.kept rfl)).2
    all_goals cases ran; exact h
  | set_receive_limit ran =>
    have keep := set_receive_limit_keeps_parts Mem ran
    exact h.step (by rw [keep.now]) (by simp only [broadcastParts, keep.ipv4_broadcasts, keep.broadcasts_len])
      fun _ member => .inl (by rwa [keep.neighbours] at member)

theorem LinkTold.rows {told : List (Nat × List U8)} {s : ArrayLink} (h : LinkTold told s) : ToldRows told s := by
  induction h with
  | @new config arenas medium address sources deviceMtu s ran =>
    intro n member live
    rw [link_new_rows config arenas medium address sources deviceMtu s ran] at member
    rw [List.eq_of_mem_replicate member, LinkEffect.no_neighbour_eq] at live
    cases live.1
  | learn before ran ih =>
    exact (ih.more (List.subset_cons_self _ _)).learn before.called.choose_spec.ready.2.1 List.mem_cons_self ran
  | @arrive told s now frame answer s_ before ran ih =>
    refine (arrive_heard (toldKeeper _) ⟨before.called.choose_spec.ready.2.1, ih.more (List.subset_append_right _ _)⟩
      (fun arp p data => List.mem_append_left _ ?_) ran).2
    rw [claim_of_arp arp, Option.toList_some, List.mem_singleton, data]
  | other before call ih => exact other_told before.called.choose_spec ih call

end LinkLayerTop
