import LinkLayer.Top.Called
import RfcFormLinkCalls.Reached

/-! # A link that public calls lead to is one of `LinkLayerTop.LinkCalled` -/

set_option autoImplicit false

namespace Link.Calls

theorem Reached.called {s : LinkOfArrays} (reached : Reached s) : LinkLayerTop.LinkCalled s := by
  induction reached with
  | new ran => exact .new ran
  | advance _ ran ih => exact ih.advance ran
  | arrive _ ran ih => exact ih.arrive ran
  | @refused s now why s' _ ran ih => exact ih.refused (now := now) (why := why) ran
  | pull _ ran ih => exact ih.pull ran
  | prepare _ ran ih => exact ih.prepare ran
  | emit _ ran ih => exact ih.emit ran
  | @unsent s now why s' _ ran ih => exact ih.unsent (now := now) (why := why) ran
  | deferred _ ran ih => exact ih.deferred ran
  | unblocked _ ran ih => exact ih.unblocked ran
  | want _ ran ih => exact ih.want ran
  | want_retry _ ran ih => exact ih.want_retry ran
  | header _ ran ih => exact ih.header ran
  | wrap _ ran ih => exact ih.wrap ran
  | send_to _ ran ih => exact ih.send_to ran
  | wrap_resolved _ ran ih => exact ih.wrap_resolved ran
  | learn _ ran ih => exact ih.learn ran
  | call _ ran ih => exact ih.call ran
  | address4 _ ran ih => exact ih.address4 ran
  | request _ ran ih => exact ih.request ran
  | set_ipv4_broadcasts _ ran ih => exact ih.set_ipv4_broadcasts ran
  | set_hardware_addr _ ran ih => exact ih.set_hardware_addr ran
  | set_receive_limit _ ran ih => exact ih.set_receive_limit ran

end Link.Calls
