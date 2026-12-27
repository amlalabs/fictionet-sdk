import StackProofs.Top.Glue.PollAnyIpSendEvent
import StackProofs.Top.Glue.PollEntryIpTakenPaths
import StackProofs.Top.Glue.PollAnyIpSend6Arguments

/-! One event of the relation for an IPv6 send, with the static router the host selected and the
source among its own when the host only takes it in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams IpLayerWire IpLayerHost IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {st : IpEvolvedState} {rq : IpSend U32 Unit}

/-- The state of the relation holds the settings, addresses and routes of the configured host. -/
structure SendView (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (st : IpEvolvedState) : Prop where
  host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6
  anyIp : st.anyIp = c.any_ip
  addresses : st.addrs4 = e4
  rows4 : st.tried4 = r4
  rows6 : st.tried6 = r6
  held : st.q.six.held = e6.held.map cidr6Of

theorem IpNativeEvolvedAt.sendView {e4₀ g4 g6 six₀ ctor s l h}
    (atSt : IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    SendView c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st :=
  ⟨atSt.hostConfig_eq, by rw [atSt.cfgBase], atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq, atSt.inv.six.held⟩

namespace SendView

variable (view : SendView c₀ c e4 e6 r4 r6 g4 g6 st)
include view

theorem taking (clock : U64) : st.Taking c₀ clock (senderOf c e4 e6 r4 r6 clock rq) none :=
  senderOf_taking view.anyIp view.addresses view.rows4 view.rows6 view.held view.host

/-- A step of the sending host under the selected router is one event of the relation. -/
theorem send6_step {ev : Whole.Ev} {q' : Whole.State} {selected : Option U128} {dst : BitVec 128} {clock : U64}
    (steady : ¬ ev.Reconfig) (plain : sendsError6 ev = false) (datagram : arrivingDatagram ev = none)
    (aged : st.q.aged = clock.val)
    (longest : ∀ router, selected = some router →
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst clock.val (some router.bv))
    (step : Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected)
      (senderOf c e4 e6 r4 r6 clock rq)) ipChoices st.q ev q')
    (quiet : ¬ ev.SetsHost := by not_sets_host) (silent : ev.readsIds4 = false := by reads_no_ids4)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    IpEvolvedStep c₀ st (sendEv ev clock (senderOf c e4 e6 r4 r6 clock rq) none selected)
      { st with q := q' } :=
  sendEv_step steady plain aged.symm (view.taking clock) datagram (fun _ h => nomatch h)
    (fun router chosen => ⟨dst, longest6_set (view.rows6 ▸ longest router chosen)⟩)
    (by rw [view.host]; exact .quiet step silent) quiet stays

end SendView

#print axioms SendView.send6_step

end StackGlue.Poll
