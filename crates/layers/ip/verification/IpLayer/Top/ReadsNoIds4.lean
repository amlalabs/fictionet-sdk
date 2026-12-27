import IpLayer.Top.HostSettings
import RfcFormIpHostAnyIds4

/-! Which events of the host read none of the IPv4 datagrams it sent (`Ev.readsIds4`): each event that
takes nothing from above and hands no frame down. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- An event that takes nothing from above and hands nothing down sends no IPv4 datagram. -/
theorem readsIds4_of_silent {H H' : Hosts} {ch ch' : Choices} {e : Ev}
    (above : (wholeAnyIds4 H ch).above e = []) (down : (wholeAnyIds4 H' ch').down e = []) :
    e.readsIds4 = false := by
  cases e with
  | send4 => exact absurd above (List.cons_ne_nil _ _)
  | send4Refused => exact absurd above (List.cons_ne_nil _ _)
  | out => exact absurd down (List.cons_ne_nil _ _)
  | _ => rfl

/-- Close `e.readsIds4 = false`: by the event itself, or because the context says that it takes nothing
from above and hands nothing down. -/
macro "reads_no_ids4" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact FictionetSpec.Ip.Host.Whole.readsIds4_of_silent (by assumption) (by assumption))

end FictionetSpec.Ip.Host.Whole
