import LayerLinkAcceptance.Calls
import LinkLayer.Top.Called

/-! # Every state the stack's calls reach is one calls lead to -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkCalls

theorem Reached.called {s : ArrayLink} {t : U64} (reached : Reached shipped s t) : LinkCalled s := by
  induction reached with
  | new made => exact .new made
  | later _ _ ih => exact ih
  | advance _ ran ih => exact ih.advance ran
  | arrive _ ran ih => exact ih.arrive ran
  | @refused _ t why _ _ ran ih => exact ih.refused (now := t) (why := why) ran
  | pull _ ran ih => exact ih.pull ran
  | prepare _ ran ih => exact ih.prepare ran
  | emit _ offered _ ran ih => exact (ih.prepare offered).emit ran
  | want _ ran ih => exact ih.want ran
  | want_retry _ ran ih => exact ih.want_retry ran
  | header _ _ ran ih => exact ih.header ran
  | wrap _ _ answered _ ran ih => exact (ih.header answered).wrap ran
  | send_to _ _ ran ih => exact ih.send_to ran
  | wrap_resolved _ _ answered _ ran ih => exact (ih.send_to answered).wrap_resolved ran
  | @learn s t address mac merged s_ _ ran ih =>
    have ran : Link.learn Mem s address mac t .Yes .No = ok (merged, s_) := ran
    exact ih.learn ran
  | address4 _ ran ih => exact ih.address4 ran
  | set_ipv4_broadcasts _ ran ih => exact ih.set_ipv4_broadcasts ran
  | request _ ran ih => exact ih.request ran
  | set_hardware_addr _ ran ih => exact ih.set_hardware_addr ran
  | set_receive_limit _ ran ih => exact ih.set_receive_limit ran

end LinkCalls
