import StackProofs.Acceptance.ControlArrivals
import StackProofs.Top.Glue.PollAnyIpV6ArrivalHeld
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps

/-! # The event of an IPv6 arrival at an address held, joined or taken in

With nothing taken in it is the event there was. Else it is `.taken`, which names the address and the
clock at which the routes take it in. Both show the same crossings. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q q' : Whole.State} {st : IpEvolvedState}

/-- The event of the model step `ev` at the clock `t`, with `address` taken in and the static IPv6
router `sg6` selected. -/
def arrivalEv6 (ev : Whole.Ev) (t : U64) (address : Option U128) (sg6 : Option U128) :
    IpNativeRoutedEv :=
  match address with
  | none => match sg6 with
    | none => .evolved (.normal ev)
    | some gw => .evolved (.routed ev t none (some gw))
  | some d => .evolved (.taken ev t { v6 := some d } none sg6)

/-- The event of an arrival names the address taken in, and holds the event of the rules. -/
theorem arrivalEv6_reading (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    StackAccept.wholeEvent (arrivalEv6 ev t address sg6) = some ev ∧
      StackAccept.takenIn (arrivalEv6 ev t address sg6) = { v6 := address } := by
  cases address <;> cases sg6 <;> exact ⟨rfl, rfl⟩

/-- The event shows what the model step shows, whatever was taken in. -/
theorem arrivalEv6_reads (ev : Whole.Ev) (t : U64) (address : Option U128) (sg6 : Option U128) :
    ipNativeRoutedBelow c₀ (arrivalEv6 ev t address sg6) =
        ipNativeRoutedBelow c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedAbove c₀ (arrivalEv6 ev t address sg6) =
        ipNativeRoutedAbove c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedUp c₀ (arrivalEv6 ev t address sg6) =
        ipNativeRoutedUp c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedDown c₀ (arrivalEv6 ev t address sg6) =
        ipNativeRoutedDown c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedTime c₀ (arrivalEv6 ev t address sg6) =
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) := by
  cases address <;> cases sg6 <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem arrivalEv6_below (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    ipNativeRoutedBelow c₀ (arrivalEv6 ev t address sg6) =
      ipNativeRoutedBelow c₀ (.evolved (.normal ev)) := (arrivalEv6_reads ev t address sg6).1

theorem arrivalEv6_above (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    ipNativeRoutedAbove c₀ (arrivalEv6 ev t address sg6) =
      ipNativeRoutedAbove c₀ (.evolved (.normal ev)) := (arrivalEv6_reads ev t address sg6).2.1

theorem arrivalEv6_up (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    ipNativeRoutedUp c₀ (arrivalEv6 ev t address sg6) =
      ipNativeRoutedUp c₀ (.evolved (.normal ev)) := (arrivalEv6_reads ev t address sg6).2.2.1

theorem arrivalEv6_down (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    ipNativeRoutedDown c₀ (arrivalEv6 ev t address sg6) =
      ipNativeRoutedDown c₀ (.evolved (.normal ev)) := (arrivalEv6_reads ev t address sg6).2.2.2.1

theorem arrivalEv6_time (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    ipNativeRoutedTime c₀ (arrivalEv6 ev t address sg6) =
      ipNativeRoutedTime c₀ (.evolved (.normal ev)) := (arrivalEv6_reads ev t address sg6).2.2.2.2

theorem arrivalEv6_preservesSix {ev : Whole.Ev} (ordinary : ¬ ev.Reconfig) (t : U64)
    (address : Option U128) (sg6 : Option U128) : (arrivalEv6 ev t address sg6).PreservesSix := by
  cases address with
  | some _ => trivial
  | none => cases sg6 <;> first | exact ordinary | trivial

/-- What the stack takes in for a packet, the state of the relation takes in at the same clock. -/
theorem takenFor6_taking (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (anyIp : st.anyIp = c.any_ip) (routes : st.routes6 = r6) {p : Bytes} {d : U128}
    (named : (takenFor6 s.host p).v6 = some d) :
    ({ st with q := q } : IpEvolvedState).takes6 s.host.now d = true ∧
      (hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) = false := by
  obtain ⟨rfl, takes, free⟩ := IpAdmissionView.taken_v6 named
  obtain ⟨addrs, readAddrs, _, taken⟩ := inv.addr6
  have whole : addrs = s.host.v6.to_slice := (Library.ok_inj readAddrs).symm
  subst whole
  have held : (ipAdmissionView s.host).addresses6 = e6 := by simpa [ipAdmissionView] using taken
  have config : (ipAdmissionView s.host).config.any_ip = st.anyIp := by
    rw [anyIp]; show s.host.config.any_ip = _; rw [inv.cfgEq]
  have listed : (ipAdmissionView s.host).routes6 = st.routes6 := routes ▸ inv.routes6Take
  have sends := IpEvolvedState.takes6_view (st := { st with q := q }) config
    (by rw [held]; exact inv.six.held) listed (packetTo6 p)
  have viewSends : (ipAdmissionView s.host).sends6 (packetTo6 p) = true := by
    unfold IpAdmissionView.sends6
    unfold IpAdmissionView.takes6 at takes
    rw [takes, Bool.or_true]
  rw [free, Bool.false_or, viewSends] at sends
  refine ⟨sends, ?_⟩
  have own : (hostOf c e4 e6 g4 g6).own6 (natBytes 16 (packetTo6 p).val) =
      (ipAdmissionView s.host).holds6 (packetTo6 p) := by
    unfold IpAdmissionView.holds6
    rw [held]
    show (e6.map fun e => (e.address, e.«prefix»)).any
      (fun e => natBytes 16 (packetTo6 p).val == natBytes 16 e.1.val) = _
    rw [List.any_map]
    congr 1
    funext cidr
    show (natBytes 16 (packetTo6 p).val == natBytes 16 cidr.address.val) =
      decide (cidr.address = packetTo6 p)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) h.symm),
      fun h => by rw [h]⟩
  rw [own]; exact free

/-- Only a host with IPv6 routes takes an address in. -/
theorem takenFor6_routes {p : Bytes} (some_ : (takenFor6 s.host p).v6.isSome = true) :
    s.host.routes6_len ≠ 0#usize := by
  intro none
  obtain ⟨d, named⟩ := Option.isSome_iff_exists.mp some_
  obtain ⟨rfl, takes, _⟩ := IpAdmissionView.taken_v6 named
  have nothing : (ipAdmissionView s.host).routes6 = [] := by simp [ipAdmissionView, none]
  unfold IpAdmissionView.takes6 at takes
  rw [nothing] at takes
  simp [selectRoute6] at takes

/-- With IPv6 routes, an arrival has moved the clock to the call's before it looks at the packet. -/
theorem v6_arrival_clock_of_routes (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (admitted : r6 = [] ∨ s.host.now.val ≤ (callNow now).val) {host : StackDifftest.StackHost R MB}
    (moved : (if s.host.routes6_len != 0#usize then Host.set_now (StackEffect.Tx.ipMem R MB) s.host (callNow now)
      else ok s.host) = ok host) (some_ : host.routes6_len ≠ 0#usize) : host.now = callNow now := by
  by_cases empty : s.host.routes6_len = 0#usize
  · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at moved
    rw [← moved] at some_
    exact absurd empty some_
  · have twice : callNow (callNow now) = callNow now :=
      UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
    have routes : r6 ≠ [] := by
      intro none
      have taken := inv.routes6Take
      rw [none] at taken
      have length := congrArg List.length taken
      have most := inv.routes6Len
      unfold liveRoutes6 at length
      rw [List.length_take, List.length_nil] at length
      have eight : s.host.routes6.val.length = 8 := by simp
      exact empty (UScalar.eq_of_val_eq (by
        change s.host.routes6_len.val = 0
        omega))
    have set : Host.set_now (StackEffect.Tx.ipMem R MB) s.host (callNow now) = ok host := by
      simpa [empty] using moved
    obtain ⟨h0, run, time, _⟩ := inv.with_set_now (callNow now)
      (by rw [twice]; exact admitted.resolve_left routes)
    rw [← Library.ok_inj (run.symm.trans set), time, twice]

/-- A step of the wider host is this event of the relation. -/
theorem arrivalEv6_step {ev : Whole.Ev} {t : U64} {address sg6 : Option U128}
    (host : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (ordinary : ¬ ev.Reconfig)
    (clock : t.val = q.aged ∨ ipEvolvedTime c₀ (.normal ev) = some t.val)
    (routed : sg6 ≠ none → ipEvolvedTime c₀ (.normal ev) = some t.val)
    (taking : ∀ d, address = some d → ({ st with q := q } : IpEvolvedState).takes6 t d = true ∧
      (hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) = false)
    (selected : ∀ gw, sg6 = some gw →
      ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst t.val (some gw.bv))
    (step : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address })
        none sg6) (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q ev q')
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host) :
    IpNativeRoutedStep c₀ { st with q := q } (arrivalEv6 ev t address sg6) { st with q := q' } := by
  cases address with
  | some d =>
    refine ⟨⟨quiet, ordinary, clock, ⟨(fun _ none => by cases none), fun a named => ?_, (fun none => by cases none)⟩,
      (fun _ none => by cases none), selected, q', ?_, rfl⟩, IpEvolvedEv.noEnd4 other⟩
    · cases named
      rw [host]; exact taking d rfl
    · rw [host]; exact step
  | none =>
    rw [hostConfigTaking_none, takenStep_self] at step
    cases sg6 with
    | none =>
      refine ⟨(IpEvolvedStep.normal quiet q' ordinary ?_), IpEvolvedEv.noEnd4 other⟩
      change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q ev q'
      rw [host]; exact step
    | some gw =>
      refine ⟨⟨quiet, ordinary, .inr (routed (by simp)), (fun _ none => by cases none), selected, q', ?_, rfl⟩, IpEvolvedEv.noEnd4 other⟩
      rw [host]; exact step

/-- At the clock `t` the state `st` takes in `address`, if it is one, and does not hold it. -/
structure TakenAt6 (st : IpEvolvedState) (cfg : HostConfig) (e6 : List Cidr6) (t : U64)
    (address : Option U128) : Prop where
  fits : ({ v6 := address } : TakenAddress).Fits6 e6
  takes : ∀ d, address = some d → st.takes6 t d = true ∧ cfg.own6 (natBytes 16 d.val) = false

/-- It depends on the setting, the routes and the addresses held, and nothing else of the state. -/
theorem TakenAt6.of_same {st st' : IpEvolvedState} {cfg : HostConfig} {t : U64} {address : Option U128}
    (taken : TakenAt6 st cfg e6 t address) (anyIp : st'.anyIp = st.anyIp)
    (routes : st'.routes6 = st.routes6) (held : st'.q.six.held = st.q.six.held) :
    TakenAt6 st' cfg e6 t address where
  fits := taken.fits
  takes := fun d named => by
    obtain ⟨takes, free⟩ := taken.takes d named
    refine ⟨?_, free⟩
    unfold IpEvolvedState.takes6 at takes ⊢
    rw [anyIp, routes, held]; exact takes

/-- What the stack takes in for a packet. -/
theorem takenAt6_packet (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (anyIp : st.anyIp = c.any_ip) (routes : st.routes6 = r6) (p : Bytes) :
    TakenAt6 { st with q := q } (hostOf c e4 e6 g4 g6) e6 s.host.now (takenFor6 s.host p).v6 :=
  ⟨takenFor6_fits inv p, fun _ named => takenFor6_taking inv anyIp routes named⟩

#print axioms takenAt6_packet
#print axioms takenFor6_taking
#print axioms arrivalEv6_step

end StackGlue.Poll
