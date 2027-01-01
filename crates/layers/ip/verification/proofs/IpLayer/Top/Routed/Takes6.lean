import IpLayer.Top.Admission.Arrive6
import IpLayer.Top.Error4.EndReply
import IpLayer.Top.Routed.At
import IpLayer.Top.Runs.TakenState

/-! # Which IPv6 packets a host with any static routes takes

`v6::arrive` checks the source and the destination of a packet. `RoutedInv.ends6`: it goes on exactly with the packets
the rules' host accepts, when that counts the address the host takes in as its own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c c₀ : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {st : IpEvolvedState} {p : List UInt8} {destination : U128}

private theorem fits6 (a : U128) : a.val < 256 ^ 16 := by have := u128_lt a; norm_num at *; omega

private theorem same6 (a b : U128) : (natBytes 16 a.val == natBytes 16 b.val) = decide (b = a) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => UScalar.eq_of_val_eq (natBytes_inj 16 _ _ (fits6 _) (fits6 _) h.symm), fun h => by rw [h]⟩

theorem hostView_holds6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (address : U128) :
    (hostView c e4 e6 r4 r6 host).holds6 address = (hostOf c e4 e6 g4 g6).own6 (natBytes 16 address.val) := by
  rw [hostOf_own6]
  simp only [same6]
  rfl

/-- `v6::Host::for_us6` on a host with any static routes. -/
theorem RoutedInv.for_us6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (destination : U128) :
    let wide := hostConfigTaking (hostOf c e4 e6 g4 g6) ((hostView c e4 e6 r4 r6 s.host).taken destination)
    v6.Host.for_us6 mem s.host destination =
      ok ((!interfaceLocal6 (natBytes 16 destination.val) || wide.loopback) &&
        (wide.own6 (natBytes 16 destination.val) || wide.groups6 (natBytes 16 destination.val))) := by
  have off : IpAdmissionReads mem (anyIpOff s.host)
      { hostView c e4 e6 r4 r6 s.host with config := { c with any_ip := false } } :=
    { inv.reads with config := by show _ = { s.host.config with any_ip := false }; rw [inv.cfgEq] }
  obtain ⟨_, run, rfl⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 (anyIpOff s.host)
    (by show s.host.config.loopback = _; rw [inv.cfgEq]) inv.addr6 inv.groups6Len inv.groups6Take
    (fun g member => (inv.cfgOk.groups6_ok g member).1) destination
    ((off.takes6_run destination).trans (by rw [IpAdmissionView.takes6_off rfl])))
  exact for_us6_taking inv.reads (hostView_holds6 _ _) run

/-- What the rules' host accepts, in the words of the two checks. -/
theorem RoutedInv.addressed6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (to_ : destination6 p = natBytes 16 destination.val) :
    let wide := hostConfigTaking (hostOf c e4 e6 g4 g6) ((hostView c e4 e6 r4 r6 s.host).taken destination)
    Addressed6 wide p ↔ (multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false) ∧
      ((!interfaceLocal6 (destination6 p) || wide.loopback) &&
        (wide.own6 (destination6 p) || wide.groups6 (destination6 p))) = true := by
  intro wide
  have apart : ((hostView c e4 e6 r4 r6 s.host).taken destination).names6 (destination6 p) = true →
      interfaceLocal6 (destination6 p) = false := by
    intro named
    cases group : interfaceLocal6 (destination6 p) with
    | false => rfl
    | true =>
      rw [to_] at group
      simp [IpAdmissionView.taken, takes6_interface_local group, TakenAddress.names6] at named
  have plain := addressed6_iff _ e4 e6 g4 g6 (inv.cfgOk.at1280 (any := false)) p
  change Addressed6 (hostOf c e4 e6 g4 g6) p ↔ _ at plain
  have unicast : ∀ d, ((hostView c e4 e6 r4 r6 s.host).taken destination).v6 = some d → unicastSource6 d = true :=
    fun d named => by
      obtain ⟨same, takes, _⟩ := IpAdmissionView.taken_v6 named
      exact same ▸ takes6_unicast takes
  rw [addressed6_taking unicast, plain]
  show (_ ∧ ((!interfaceLocal6 (destination6 p) || (hostOf c e4 e6 g4 g6).loopback) &&
    ((hostOf c e4 e6 g4 g6).own6 (destination6 p) || (hostOf c e4 e6 g4 g6).groups6 (destination6 p))) = true) ∨ _ ↔
    _ ∧ ((!interfaceLocal6 (destination6 p) || (hostOf c e4 e6 g4 g6).loopback) &&
      (((hostOf c e4 e6 g4 g6).own6 (destination6 p) ||
        ((hostView c e4 e6 r4 r6 s.host).taken destination).names6 (destination6 p)) ||
        (hostOf c e4 e6 g4 g6).groups6 (destination6 p))) = true
  revert apart
  cases interfaceLocal6 (destination6 p) <;> cases (hostOf c e4 e6 g4 g6).loopback <;>
    cases (hostOf c e4 e6 g4 g6).own6 (destination6 p) <;>
    cases ((hostView c e4 e6 r4 r6 s.host).taken destination).names6 (destination6 p) <;>
    cases (hostOf c e4 e6 g4 g6).groups6 (destination6 p) <;> simp

/-- The two checks of `v6::arrive` on a packet's ends say whether the rules' host accepts it. -/
theorem RoutedInv.ends6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (long : 40 ≤ p.length) {source : U128}
    (from_ : source.val = v6Src p) (to_ : destination.val = v6Dst p) :
    ∃ good ours, v6.source_ok source = ok good ∧ v6.Host.for_us6 mem s.host destination = ok ours ∧
      (Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) ((hostView c e4 e6 r4 r6 s.host).taken destination)) p ↔
        good = true ∧ ours = true) := by
  obtain ⟨good, run, value⟩ := ok_of_spec (source_ok_spec source)
  have there : destination6 p = natBytes 16 destination.val := by rw [destination6_eq p long, to_]
  refine ⟨good, _, run, inv.for_us6 destination, (inv.addressed6 there).trans ?_⟩
  rw [source6_eq p long, there, ← from_, value]

/-- What the rules take in depends on the host, its IPv6 routes, the addresses of the link and the destination. -/
theorem takenFor6_same {st' : IpEvolvedState} (host : st'.hostConfig c₀ = st.hostConfig c₀) (anyIp : st'.anyIp = st.anyIp)
    (routes : st'.tried6 = st.tried6) (six : st'.q.six = st.q.six) {packet : List UInt8}
    (to_ : destination6 packet = destination6 p) (at_now : U64) :
    st'.takenFor6 c₀ at_now packet = st.takenFor6 c₀ at_now p := by
  unfold IpEvolvedState.takenFor6 IpEvolvedState.takes6
  rw [host, anyIp, routes, six, to_]

/-- What the rules take in for a packet at the clock of the host is what the host takes in. -/
theorem RoutedAt.taken6 (at_ : RoutedAt mem c₀ h s st) {now : U64} (clock : h.routes6 = [] ∨ s.host.now = now)
    (to_ : destination6 p = natBytes 16 destination.val) :
    st.takenFor6 c₀ now p =
      (hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host).taken destination := by
  set view := hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host with viewIs
  have there : (⟨addr6 (destination6 p)⟩ : U128) = destination := by rw [to_, addr6_natBytes]
  have holds : (st.hostConfig c₀).own6 (destination6 p) = view.holds6 destination := by
    rw [at_.host, to_, viewIs, hostView_holds6 (g4 := h.groups4) (g6 := h.groups6)]
  have takes : (view.holds6 destination || st.takes6 now destination) =
      (view.holds6 destination || view.takes6 destination) := by
    rcases clock with none_ | rfl
    · have left : st.takes6 now destination = false := by
        unfold IpEvolvedState.takes6; rw [at_.routes6, none_, selectRoute6_nil]; simp
      have right : view.takes6 destination = false := by
        unfold IpAdmissionView.takes6; rw [viewIs, at_.inv.tried6, none_, selectRoute6_nil]; simp
      rw [left, right]
    · exact congrArg (view.holds6 destination || ·)
        (IpEvolvedState.takes6_view (view := view) at_.anyIp.symm at_.inv.six.held
        at_.marked_duplicate
        ((at_.inv.tried6 _).trans at_.routes6.symm) destination)
  unfold IpEvolvedState.takenFor6 IpAdmissionView.taken
  dsimp only
  rw [there, holds, show (destination6 p).length = 16 by rw [to_]; simp [natBytes]]
  revert takes
  cases view.holds6 destination <;> cases st.takes6 now destination <;> cases view.takes6 destination <;> simp

end IpLayerTop
