import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Suffix

/-! # One event of an IPv4 arrival, with `any_ip` on or off -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerSix IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q q' : Whole.State} {st : IpEvolvedState}

theorem arrivalEv4_preservesSix {ev : Whole.Ev} (ordinary : ¬ ev.Reconfig) (t : U64)
    (address : TakenAddress) (sg4 : Option U32) : (arrivalEv4 ev t address sg4).PreservesSix := by
  unfold arrivalEv4
  cases address.v4 <;> cases sg4 <;> first | exact ordinary | trivial

/-- A step of the host that counts what the stack takes in for `p` as its own is one event of the
relation, at the clock the host stores. -/
theorem RoutedV4Base.arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s q) {ev : Whole.Ev} {p : List UInt8}
    (ordinary : ¬ ev.Reconfig) (long : 20 ≤ p.length) (about : ∀ d, arrivingDatagram ev = some d → d = p)
    (step : TakenStep (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host p)
      (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q ev q')
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (silent : ev.readsIds4 = false := by reads_no_ids4)
    (stays : ({ st with q := q } : IpEvolvedState).after ev q' = { st with q := q' } := by rfl) :
    IpNativeRoutedStep c₀ { st with q := q } (arrivalEv4 ev s.host.now (takenFor4 s.host p) none)
      { st with q := q' } := by
  have host := base.config (q := q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4
  have anyIp : st.anyIp = c.any_ip := by rw [base.cfgBase]
  exact arrivalEv4_step host ordinary (.inl ready.aged.symm) takenFor4_named.2.1
    (takenFor4_taking ready.inv host anyIp base.addrs4Eq base.routes4Eq _ fun d is => ⟨about d is, long⟩)
    (fun _ no => by cases no) step other quiet silent stays

#print axioms RoutedV4Base.arrival

end StackGlue.Poll
