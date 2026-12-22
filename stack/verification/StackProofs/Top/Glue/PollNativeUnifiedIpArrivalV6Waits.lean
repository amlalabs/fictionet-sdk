import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Prelude
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollNativeRoutedStepSettings

/-! An IPv6 control message that waits while the ring is full, at the clock of its arrival. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What the stack left waiting is a control message for the host that accepts it at the clock of that
very arrival: the last time of the log once the arrival has made its clock step. -/
theorem IpNativeUnifiedAt.v6_control_waits
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {now : U64} {p : Bytes} {b : Whole.Below}
    {s1 : StackDriven.IpState R MB} {q1 : Whole.State} {pre : List IpNativeRoutedEv}
    (prelude : UnifiedV6ArrivalPrelude c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ s l st now s1 q1 pre)
    (after : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ pre) { st with q := { q1 with six := st.q.six } })
    (control : Whole.controlOnly (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host p) [] b) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly (l ++ pre) b := by
  refine ipNativeRoutedRfc_controlOnly.2 fun reached runs => ?_
  obtain ⟨_, _, _, sameRoutes, _, _, sameSix⟩ := ipNativeRoutedRuns_det runs after
  have sameAnyIp : reached.anyIp = st.anyIp :=
    (ipNativeRoutedRuns_settings runs).1.trans (ipNativeRoutedRuns_settings after).1.symm
  have taken := (takenAt6_packet (st := { st with q := q1 }) prelude.inv (by rw [atSt.cfgBase])
    atSt.routes6Eq p).of_same (st' := reached) sameAnyIp sameRoutes (by
      rw [sameSix]
      exact atSt.inv.six.held.trans prelude.inv.six.held.symm)
  refine ⟨_, fun d named => ⟨s1.host.now, prelude.clock, (taken.takes d named).1⟩, ?_⟩
  rw [ipNativeRoutedRuns_hostConfig_det runs after,
    show ({ st with q := { q1 with six := st.q.six } } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀
      from IpEvolvedState.hostConfig_of_now (q := st.q) rfl
        (prelude.inv.loopback.trans atSt.inv.shadowRouted.loopback.symm)
        (prelude.inv.timeout4.trans atSt.inv.shadowRouted.timeout4.symm)
        (prelude.inv.gateway4.trans atSt.inv.shadowRouted.gateway4.symm), atSt.hostConfig_eq]
  exact control

#print axioms IpNativeUnifiedAt.v6_control_waits

end StackGlue.Poll
