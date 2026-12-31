import FictionetLayerIp
import IpLayer.Top.Form.Groups

/-! # The reports of groups a host still has to send, as the calls they tell of -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerTop

set_option autoImplicit false

namespace IpLayerReports

/-- The call a report tells of. -/
def callOf : reports.GroupReport → MulticastCall
  | .Join4 group => .join4 group
  | .Leave4 group => .leave4 group
  | .Join6 group => .join6 group
  | .Leave6 group => .leave6 group

/-- The first `n` reports, as calls. -/
def firstCalls (reports_ : Std.Array reports.GroupReport 32#usize) (n : Nat) : List MulticastCall :=
  (reports_.val.take n).map callOf

/-- The calls whose report the host still has to send. -/
def dueOf (r : reports.GroupReports) : List MulticastCall := firstCalls r.reports r.len.val

/-- The call is about a group whose members a host reports. -/
def _root_.IpLayerTop.MulticastCall.Reportable : MulticastCall → Prop
  | .join4 group | .leave4 group => igmpReportableGroup group.bv
  | .join6 group | .leave6 group => mldReportableGroup group.bv

end IpLayerReports
