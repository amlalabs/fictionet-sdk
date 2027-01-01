import LayerLinkAcceptance.Calls
import LinkLayer.Top.Called

/-! # Every state the stack's calls reach is one calls lead to -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkCalls

variable {lm : _root_.Link.Calls.LinkMemory}

theorem Reached.called {s : lm.State} {t : U64} (reached : Reached (shipped lm) s t) :
    ∃ config, LinkCalled config True s := by
  induction reached with
  | new made => exact ⟨_, .new made⟩
  | later _ _ ih => exact ih
  | advance _ ran ih => exact ⟨_, ih.choose_spec.advance ran⟩
  | arrive _ ran ih => exact ⟨_, ih.choose_spec.arrive ran⟩
  | @refused _ t why _ _ ran ih => exact ⟨_, ih.choose_spec.refused (now := t) (why := why) ran⟩
  | pull _ ran ih => exact ⟨_, ih.choose_spec.pull ran⟩
  | prepare _ ran ih => exact ⟨_, ih.choose_spec.prepare ran⟩
  | emit _ offered _ ran ih => exact ⟨_, (ih.choose_spec.prepare offered).emit ran⟩
  | want _ ran ih => exact ⟨_, ih.choose_spec.want ran⟩
  | want_retry _ ran ih => exact ⟨_, ih.choose_spec.want_retry ran⟩
  | header _ _ ran ih => exact ⟨_, ih.choose_spec.header ran⟩
  | wrap _ _ answered _ ran ih => exact ⟨_, (ih.choose_spec.header answered).wrap ran⟩
  | send_to _ _ ran ih => exact ⟨_, ih.choose_spec.send_to ran⟩
  | wrap_resolved _ _ answered _ ran ih => exact ⟨_, (ih.choose_spec.send_to answered).wrap_resolved ran⟩
  | @learn s t address mac merged s_ _ ran ih =>
    have ran : Link.learn lm.mem s address mac t .Yes .Told = ok (merged, s_) := ran
    exact ⟨_, ih.choose_spec.learn ran⟩
  | address4 _ ran ih => exact ⟨_, ih.choose_spec.address4 ran⟩
  | set_ipv4_broadcasts _ ran ih => exact ⟨_, ih.choose_spec.set_ipv4_broadcasts ran⟩
  | request _ ran ih => exact ⟨_, ih.choose_spec.request ran⟩
  | set_hardware_addr _ ran ih => exact ⟨_, ih.choose_spec.set_hardware_addr ran⟩
  | set_receive_limit _ ran ih => exact ⟨_, ih.choose_spec.set_receive_limit ran⟩

end LinkCalls
