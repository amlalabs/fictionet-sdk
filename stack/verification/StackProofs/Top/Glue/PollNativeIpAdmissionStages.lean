import StackProofs.Top.Glue.PollNativeConfigureOwedReached
import StackProofs.Top.Glue.PollNativeIpPlaces
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! The literal stages inside a native call on IP at which its owed messages change: the
writer that ran, with its arguments, and the host that a check of the messages ran on. Both
are tied to the operation, to the two ends of the call and to the one host that the native steps
before them compute. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The whole IPv4 datagram the call works on, at `host`: the one that arrived, or the one that
the arriving fragment completed, read from its slot. -/
def Whole4 (call : IpCallAt R MB) (host : StackDifftest.StackHost R MB) (header : fictionet_proto_ip.ipv4.Header)
    (packet : Slice U8) : Prop :=
  ∃ bytes link answer, call.op = .arrive (.Packet (.Ipv4 bytes link)) answer ∧
    ((packet = bytes ∧ v4.taken_ingress bytes = ok (some header) ∧ Ready4 call host) ∨
      ∃ now entered middle slot, Entered4 call now entered ∧
        Completes4 entered middle now link bytes slot ∧ Unit4 middle.reasm slot packet ∧
        v4.taken packet = ok (some header) ∧ host = middle.host)

/-- What the link reported of the IPv6 addresses or the router, written down by the literal
loops, and whether that changed anything. A report that changes nothing checks nothing. -/
inductive SixReported (six : Configured6) : IpOp → Configured6 → Bool → Prop
  | assigned {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.address6_loop0 address six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Assigned address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | duplicate {address own addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.address6_loop1 address six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Duplicate address own)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | invalid {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.address6_loop2 address six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Invalid address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | deprecated {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.deprecate6_loop address true six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Deprecated address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | preferred {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.deprecate6_loop address false six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Preferred address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | router {parameters answer} (new : six.router ≠ parameters.router) :
      SixReported six (.arrive (.Parameters parameters) answer) { six with router := parameters.router } true

/-- What gives an owed message a new decision after it was made: a check of one family, or a
Redirect. -/
inductive IpOwedCheck where
  | family (of : reasm.Version)
  | redirect (sender : U32) (message : Slice U8)

/-- The checks and Redirects of a call, all of them and in the order the native code makes them.
None can be left out, also where it leaves every message and the host as they were. -/
def IpCallAt.Checks (call : IpCallAt R MB) (checks : List IpOwedCheck) : Prop :=
  match call.op with
  | .setAnyIp _ | .configure _ _ _ _ _ true => checks = [.family .V4, .family .V6]
  | .arrive (.Address _) _ | .arrive (.Parameters _) _ =>
      ((∃ six, SixReported call.before.host.six call.op six true) ∧ checks = [.family .V6]) ∨
        ((¬ ∃ six, SixReported call.before.host.six call.op six true) ∧ checks = [])
  | .arrive (.Packet (.Ipv4 _ _)) _ =>
      (∃ host sender message, Redirected call host sender message ∧ checks = [.redirect sender message]) ∨
        ((¬ ∃ host sender message, Redirected call host sender message) ∧ checks = [])
  | _ => checks = []

end StackGlue.Poll
