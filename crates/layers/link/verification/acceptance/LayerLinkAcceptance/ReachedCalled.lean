import LinkLayer.Top.Called
import RfcFormLinkCalls.Reached

/-! # A link that public calls lead to is one of `LinkLayerTop.LinkCalled` -/

set_option autoImplicit false

namespace Link.Calls

theorem Reached.called {m : LinkMemory} {s : m.State} (reached : Reached s) :
    ∃ config, LinkLayerTop.LinkCalled config True s := by
  induction reached with
  | new ran => exact ⟨_, .new ran⟩
  | advance _ ran ih => exact ⟨_, ih.choose_spec.advance ran⟩
  | arrive _ ran ih => exact ⟨_, ih.choose_spec.arrive ran⟩
  | @refused s now why s' _ ran ih => exact ⟨_, ih.choose_spec.refused (now := now) (why := why) ran⟩
  | pull _ ran ih => exact ⟨_, ih.choose_spec.pull ran⟩
  | prepare _ ran ih => exact ⟨_, ih.choose_spec.prepare ran⟩
  | emit _ ran ih => exact ⟨_, ih.choose_spec.emit ran⟩
  | @unsent s now why s' _ ran ih => exact ⟨_, ih.choose_spec.unsent (now := now) (why := why) ran⟩
  | deferred _ ran ih => exact ⟨_, ih.choose_spec.deferred trivial ran⟩
  | unblocked _ ran ih => exact ⟨_, ih.choose_spec.unblocked ran⟩
  | want _ ran ih => exact ⟨_, ih.choose_spec.want ran⟩
  | want_retry _ ran ih => exact ⟨_, ih.choose_spec.want_retry ran⟩
  | header _ ran ih => exact ⟨_, ih.choose_spec.header ran⟩
  | wrap _ ran ih => exact ⟨_, ih.choose_spec.wrap ran⟩
  | send_to _ ran ih => exact ⟨_, ih.choose_spec.send_to ran⟩
  | wrap_resolved _ ran ih => exact ⟨_, ih.choose_spec.wrap_resolved ran⟩
  | learn _ ran ih => exact ⟨_, ih.choose_spec.learn ran⟩
  | call _ ran ih => exact ⟨_, ih.choose_spec.call ran⟩
  | address4 _ ran ih => exact ⟨_, ih.choose_spec.address4 ran⟩
  | request _ ran ih => exact ⟨_, ih.choose_spec.request ran⟩
  | set_ipv4_broadcasts _ ran ih => exact ⟨_, ih.choose_spec.set_ipv4_broadcasts ran⟩
  | set_hardware_addr _ ran ih => exact ⟨_, ih.choose_spec.set_hardware_addr ran⟩
  | set_receive_limit _ ran ih => exact ⟨_, ih.choose_spec.set_receive_limit ran⟩

end Link.Calls
