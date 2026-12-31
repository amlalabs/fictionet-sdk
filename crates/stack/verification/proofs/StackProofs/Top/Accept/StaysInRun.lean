import IpLayer.Top.Runs.AnyStart
import IpLayer.Top.Runs.OneRoute4
import StackProofs.Acceptance.Refused
import StackProofs.Top.Control.AnyStart

/-! # Which datagrams stay inside the host is the same in every run of IP's record -/

open IpLayerTop

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {r : Records} {now : Nat} {to_ : List UInt8}

theorem StaysHere.in_run (stays : StaysHere s r now to_) {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) :
    st.Keeps s.ip (s.medium = .Ip) now to_ := by
  obtain ⟨_, run', away, self⟩ := stays
  obtain ⟨loopback, same⟩ := same_inside (runs_any_start run'.runs) (runs_any_start run.runs)
  exact ⟨loopback ▸ away, (same _ _).mp self⟩

end StackAccept
