import IpLayer.Top.Fragment.Rule

/-! A packet for another host. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- A packet for another host takes no step but its receipt. -/
theorem recv6_not_ours {cfg : HostConfig} {ch : Choices} {q : State} {p : Bytes} {group : Bool}
    (foreign : ¬ Addressed6 cfg p) : Whole.Step cfg ch q (.recv6 p group .none) q :=
  recv6_silent (fun _ _ upper => absurd upper.2.1 foreign) fun _ input => absurd input.2.1 foreign

end StackGlue.Poll
