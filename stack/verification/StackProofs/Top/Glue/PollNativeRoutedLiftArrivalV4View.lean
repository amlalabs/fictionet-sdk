import StackProofs.Top.Control.History
import StackProofs.Top.Control.LeftOnly
import StackProofs.Top.Control.Refused4
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeNoRedirectArrival
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! One native IPv4 arrival, described once at the local routed state, gives
the full arrival clause on every state relation that reads that state.

A native IPv4 arrival first sets the host clock when IPv4 routes are installed. This reads
that step at a local routed state and puts its event in front of the arrival's own.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A delivery of `host` the upper layer can hand back to IPv4 in the call at `now`. -/
def V4Returnable (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (host : StackDifftest.StackHost R MB) (now : U64) (u : V4Up) : Prop :=
  (∃ pr err, u = .Upward (.Error pr err)) ∨
  ∃ pr dg, u = .Upward (.Transport pr dg) ∧ 0 < dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 4 ∧
    HandedUp4 c e4 e6 g4 g6 host now (wire dg.packet.val)

/-- A datagram handed up has the sender and the Identification of the packet `p` that came. -/
def SentBy4 (p : List UInt8) (u : V4Up) : Prop :=
  ∀ pr dg, u = .Upward (.Transport pr dg) →
    source4 p = source4 (wire dg.packet.val) ∧ v4Identification p = v4Identification (wire dg.packet.val)

/-- As the whole datagram that came has. -/
theorem SentBy4.of_whole {p : List UInt8} {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (well : WellFormed4 p) (packet : wire dg.packet.val = datagram4 p) : SentBy4 p (.Upward (.Transport pr dg)) := by
  intro _ _ same
  cases same
  have parts := datagram4_header_eq p well
  rw [packet]
  exact ⟨parts.source_bytes.symm, (datagram4_identification parts.well_formed.1).symm⟩

/-- The exact result of one native IPv4 arrival at a local routed state. -/
inductive RoutedV4Arrival (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (t : Nat) (now : U64)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    layer.Arrival V4Up fictionet_interface_packets.Taken → StackDriven.IpState R MB → Prop
  | done {s' es q} (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [])
      (ready : RoutedV4Ready c e4 e6 r4 r6 g4 g6 s' q) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link .Done s'
  | up {u up s' es q} (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [up])
      (ready : RoutedV4Ready c e4 e6 r4 r6 g4 g6 s' q) (reads : ReadUp4 u up) (returnable : V4Returnable c e4 e6 g4 g6 s'.host now u)
      (sender : SentBy4 (wire p.val) u) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link (.Up u) s'
  | waiting {s' es q} (control : v4Protocol (wire p.val) = 1)
      (left : LeftOwed (ipMem R MB) s.host (callNow now))
      (reason : (byteAt (payload4 (wire p.val)) 0 = 8 ∧ s'.host.icmp.count.val ≤ s'.host.icmp.len.val) ∨
        (byteAt (payload4 (wire p.val)) 0 = 5 ∧ 0 < s'.host.icmp.len.val))
      (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q)
      (obs : RoutedV4Obs c₀ es [] [] []) (ready : RoutedV4Ready c e4 e6 r4 r6 g4 g6 s' q) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link .Done s'
  | held {s' es q u up} (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [])
      (atClock : s'.host.now.val = t)
      (read : RoutedV4HeldRead c₀ c e4 e6 r4 r6 g4 g6 s' st q t now u up) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link .Held s'

/-- The arrival clause of `IpNativeRoutedArrives`, over any state relation. -/
def V4ArrivesOn (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
        ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
      ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
        Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

/-- How a state relation reads a local routed state: `Reads` is what the relation keeps of the state
beside the local invariant, and every call of an arrival keeps it. When `counts` holds, the limit on
the rate of IPv4 errors has counted those the log owes, every event of the log is explained while no IPv6
packet has come, each packet left alone had its reason, and after a log that took no Redirect none is in force and
`DefaultHops4` holds. The events after `l₀` in a log are quiet. -/
structure RoutedV4View (c₀ c : Config) (e4₀ e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (st : IpEvolvedState) (counts : Prop)
    (l₀ : List IpNativeRoutedEv)
    (Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop)
    (Reads : StackDriven.IpState R MB → Prop) : Prop where
  arrive : ∀ {a now p link a' b}, Reads a →
    (ipTakes R MB).arrive a now (.Packet (.Ipv4 p link)) = ok (a', b) → Reads b
  refused : ∀ {a now why b}, Reads a → (ipTakes R MB).refused a now why = ok b → Reads b
  release : ∀ {a now o b}, Reads a → (ipTakes R MB).HoldsInst.release a now o = ok b → Reads b
  close : ∀ {a q l h}, Reads a →
    RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 a q →
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l { st with q := q } →
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h →
    a.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l →
    (counts → ErrorsCounted a.host.limit4 a.host.now.val (errorTimes4 l)) →
    (counts → Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l { st with q := q }) →
    (counts → IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l h) →
    (counts → (∀ ev ∈ l, TakesNoRedirect c₀ ev) → redirOf b.host = none ∧ DefaultHops4 c₀ l { st with q := q }) →
    EventTailFrom IpEvQuiet l₀ l → Rel a l h

/-- A reached log whose local state is `q`. -/
structure RoutedV4Log (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (st : IpEvolvedState) (counts : Prop)
    (l₀ l : List IpNativeRoutedEv) (h : List IpEv) (limit : icmp.Limit)
    (redirect : Option (U32 × U32 × U8 × U32)) (clock : Nat) (q : Whole.State) : Prop where
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l { st with q := q }
  kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  latest : clock = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l
  sound : ∀ k r, (k, r) ∈ q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r
  errors : counts → ErrorsCounted limit clock (errorTimes4 l)
  control : counts → Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l { st with q := q }
  left : counts → IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l h
  plain : counts → (∀ ev ∈ l, TakesNoRedirect c₀ ev) → redirect = none ∧ DefaultHops4 c₀ l { st with q := q }
  tail : EventTailFrom IpEvQuiet l₀ l

section

variable {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {st : IpEvolvedState} {counts : Prop}
  {Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop}
  {Reads : StackDriven.IpState R MB → Prop}
  {l₀ l es : List IpNativeRoutedEv} {h xs : List IpEv} {n n' t : Nat} {q q' : Whole.State}
  {limit limit' : icmp.Limit} {redirect redirect' : Option (U32 × U32 × U8 × U32)}
  {below : List Whole.Below} {above : List Whole.FromTransport} {up : List Whole.Up}

theorem RoutedV4Log.runsInit (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ l h limit redirect n q) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l { st with q := q } :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) log.runs

/-- Append one call's events to a reached log. The call left no packet alone. -/
theorem RoutedV4Log.append
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ l h limit redirect n q)
    (suffix : RoutedV4Suffix c₀ { st with q := q } n t es n' q') (le : n ≤ t)
    (obs : RoutedV4Obs c₀ es below above up)
    (belowEq : below = tookBelow RfcFormIpReading.ipReading h xs)
    (aboveEq : above = tookAbove RfcFormIpReading.ipReading h xs)
    (upEq : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) up)
    (downEq : downs xs = [])
    (sound : ∀ k r, (k, r) ∈ q'.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (counted : ∀ past, ErrorsCounted limit n past → ErrorsCounted limit' n' (past ++ errorTimes4 es))
    (control : ErrorsCounted limit n (errorTimes4 l) →
<<<<<<< HEAD
      real.held = q.six.held → real.defaultRouter = q.six.defaultRouter →
      AccountedLog c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l { st with q := { q with six := real } } →
      AccountedLog c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es)
        { st with q := { q' with six := real } })
    (plain : ErrorsCounted limit n (errorTimes4 l) → (∀ ev ∈ es, TakesNoRedirect c₀ ev) → redirect = none →
      DefaultHops4 c₀ l { st with q := q } → redirect' = none ∧ DefaultHops4 c₀ (l ++ es) { st with q := q' })
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      real.held = q.six.held → real.defaultRouter = q.six.defaultRouter →
      StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l { st with q := { q with six := real } } →
      StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es)
        { st with q := { q' with six := real } })
=======
      StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l { st with q := q } →
      StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es) { st with q := q' })
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    (taken : ∀ b, .offered b ∉ xs := by simp) :
    RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ (l ++ es) (h ++ xs) limit' redirect' n' q' := by
  have runs := runs_append_list log.runs suffix.runs
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) _ :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  exact {
    runs := runs
    kept := kept_native_routed_append init log.kept (obs.below.trans belowEq) (obs.above.trans aboveEq)
      (by rw [obs.up]; exact upEq) (by rw [obs.down, downEq]; exact .nil)
    latest := suffix.latest log.latest le
    sound := sound
    errors := fun counts => by rw [errorTimes4_append]; exact counted _ (log.errors counts)
    control := fun counts => (log.control counts).longer (control (log.errors counts))
    left := fun counts => (log.left counts).append taken
    plain := fun counts taken =>
      have ⟨old, new⟩ := List.forall_mem_append.mp taken
      have ⟨unset, hops⟩ := log.plain counts old
      plain (log.errors counts) new unset hops
    tail := log.tail.append fun e he => ipEvQuiet_of_preservesSix (suffix.keepsSix e he) }

/-- One packet more is left alone, and the state reached has the reason. -/
theorem RoutedV4Log.leave {b : fictionet_interface_packets.ToIp (Slice U8)}
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ l h limit redirect n q)
    (control : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly l
      (RfcFormIpReading.ipReading.below (downs h) (.record b)))
    (busy : StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l { st with q := q } →
      StackAccept.IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l
        (RfcFormIpReading.ipReading.below (downs h) (.record b))) :
    RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ l (h ++ [.offered b]) limit redirect n q :=
  { log with
    kept := log.kept.offered b
    left := fun counts => (log.left counts).leave log.kept control fun covered => busy (log.control counts covered).control }

/-- Every appended event is at the call clock. -/
theorem RoutedV4Suffix.at_call (suffix : RoutedV4Suffix c₀ st n t es n' q) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es := by
  intro e member time when
  change ipNativeRoutedTime c₀ e = some time at when
  rcases suffix.timed e member with quiet | atCall
  · rw [quiet] at when; cases when
  · rw [atCall] at when; exact (Option.some.inj when).symm

theorem RoutedV4Suffix.fits (suffix : RoutedV4Suffix c₀ st n t es n' q) (small : t < 2 ^ 64) : ∀ e ∈ es, FitsClock c₀ e :=
  fun e inside _ when => (suffix.timed e inside).elim (fun none_ => by cases none_.symm.trans when)
    fun some_ => Option.some.inj (some_.symm.trans when) ▸ small

/-- The appended events keep the log finishable on time. -/
theorem RoutedV4Log.onTime
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ l h limit redirect n q)
    (next : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ (l ++ es) (h ++ xs) limit' redirect' n' q')
    (heldNone : q'.held = none) (owed : ∀ f ∈ q'.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t :=
  ipNativeRouted_onTime_of_runs log.runsInit log.sound next.runsInit heldNone owed timed

/-- One more silent timely event after `es` shows `es` itself is timely. -/
theorem routed_onTime_of_own {evD : IpNativeRoutedEv}
    (below : ipNativeRoutedBelow c₀ evD = []) (above : ipNativeRoutedAbove c₀ evD = [])
    (time : ipNativeRoutedTime c₀ evD = none ∨ ipNativeRoutedTime c₀ evD = some t)
    (onTime : OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l (es ++ [evD]) t t) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  intro recoverable
  obtain ⟨ext, own, later, finished⟩ := onTime recoverable
  refine ⟨evD :: ext, ?_, ?_, ?_⟩
  · intro e member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨below, above⟩
    · exact own e rest
  · intro e member te when
    rcases List.mem_cons.mp member with rfl | rest
    · change ipNativeRoutedTime c₀ e = some te at when
      rcases time with quiet | atCall
      · rw [quiet] at when; cases when
      · rw [atCall] at when; exact le_of_eq (Option.some.inj when)
    · exact later e rest te when
  · simpa [List.append_assoc] using finished

/-- A returned call only reads the base of its state. -/
theorem RoutedV4Returned.rebase {b : StackDriven.IpState R MB} {q0 : Whole.State}
    (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 { st with q := q0 } limit n t q above up b es q') :
    RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st limit n t q above up b es q' :=
  ⟨returned.suffix, returned.obs, returned.ready, returned.counted, returned.answered⟩

/-- Read one returned call back on the relation, on time. -/
theorem RoutedV4Returned.reached {b : StackDriven.IpState R MB}
    (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st counts l₀ Rel Reads)
    (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ l h limit redirect n q) (le : n ≤ t)
    (small : t < 2 ^ 64) (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st limit n t q above up b es q') (reads : Reads b)
    (same : redirOf b.host = redirect)
    (belowEq : [] = tookBelow RfcFormIpReading.ipReading h xs)
    (aboveEq : above = tookAbove RfcFormIpReading.ipReading h xs)
    (upEq : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) up) (downEq : downs xs = [])
    (taken : ∀ b, .offered b ∉ xs := by simp)
    (came : ∀ p link why, .handBack p link why ∈ above → SenderCame4 (l.flatMap (ipNativeRoutedBelow c₀)) p := by simp) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    Rel b (l ++ es) (h ++ xs) ∧ r.At t es ∧ OnTime r l es t t := by
  have inv := returned.ready.inv
  have next := log.append returned.suffix le returned.obs belowEq aboveEq upEq downEq
    (fun k r member _ => inv.sound k r member) returned.counted
<<<<<<< HEAD
    (fun counted held router run => returned.control (by rw [errors4_eq]; exact counted) came real held router run)
    (fun counted _ unset before => ⟨same.trans unset, returned.hops4 counted (returned.suffix.fits small) before⟩) taken
  exact ⟨view.close reads returned.ready next.six next.runs next.kept next.latest next.errors next.control next.left next.plain next.tail, returned.suffix.at_call,
    log.onTime next inv.heldNone (inv.owedFits base.mtu)
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    (fun counted held router run => returned.control (by rw [errors4_eq]; exact counted) real held router run) taken
  exact ⟨view.close reads returned.ready next.six next.runs next.kept next.latest next.errors next.control next.left next.tail, returned.suffix.at_call,
    log.onTime next inv.heldNone (fun f member => by rw [← base.mtu]; exact inv.owedWire f member)
=======
    (fun counted run => returned.control (by rw [errors4_eq]; exact counted) run) taken
  exact ⟨view.close reads returned.ready next.runs next.kept next.latest next.errors next.control next.left next.tail, returned.suffix.at_call,
    log.onTime next inv.heldNone (fun f member => by rw [← base.mtu]; exact inv.owedWire f member)
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      returned.suffix.at_call⟩

/-- A local native arrival is the full arrival clause on the relation. -/
theorem RoutedV4Arrival.arrives {s s' : StackDriven.IpState R MB}
    {now : U64} {p : Slice U8} {link : fictionet_interface_packets.LinkCast}
    {a : layer.Arrival V4Up fictionet_interface_packets.Taken}
<<<<<<< HEAD
    (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st real local6 counts l₀ Rel Reads)
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (before : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 local_ q)
    (reads : Reads s local_)
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st real local6 counts l₀ l h local_.host.limit4 (redirOf local_.host) local_.host.now.val q)
    (waits : LeftOwed (ipMem R MB) local_.host (callNow now) →
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st real local6 counts l₀ Rel Reads)
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (reads : Reads s local_)
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st real local6 counts l₀ l h local_.host.limit4 local_.host.now.val q)
    (waits : LeftOwed (ipMem R MB) local_.host (callNow now) →
=======
    (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st counts l₀ Rel Reads)
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (reads : Reads s)
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st counts l₀ l h s.host.limit4 s.host.now.val q)
    (waits : LeftOwed (ipMem R MB) s.host (callNow now) →
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now)
    (run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s'))
    (arrival : RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s { st with q := q }
      (max (callTime now) s.host.now.val) now p link a s') :
    V4ArrivesOn c₀ e4₀ g4 g6 six₀ Rel s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := max (callTime now) s.host.now.val
  have clock : r.clock l now = t := by simp only [r, t, Machines.Rfc.clock, log.latest]
<<<<<<< HEAD
  have le : local_.host.now.val ≤ t := Nat.le_max_right _ _
  have small : t < 2 ^ 64 := Nat.max_lt.mpr ⟨(callNow_val now).symm.trans_lt (callNow now).hBounds, local_.host.now.hBounds⟩
  obtain ⟨real', ran, reads'⟩ := view.arrive reads run
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
  have le : local_.host.now.val ≤ t := Nat.le_max_right _ _
  obtain ⟨real', ran, reads'⟩ := view.arrive reads run
=======
  have le : s.host.now.val ≤ t := Nat.le_max_right _ _
  have reads' := view.arrive reads run
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
  have quiet {es : List IpNativeRoutedEv} {q' : Whole.State} {b u}
      (suffix : RoutedV4Suffix c₀ { st with q := q } s.host.now.val t es s'.host.now.val q')
      (obs : RoutedV4Obs c₀ es b [] u) :=
<<<<<<< HEAD
    suffix.counts_none obs le (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws run)).limit4_eq (fun _ _ _ no => by cases no)
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    suffix.counts_none obs le (ip_arrive_keeps_six_fit run).limit4_eq (fun _ _ _ no => by cases no)
=======
    suffix.counts_none obs le (IpLayerTop.arrive_limit4 StackDriven.ipMem_laws run) (fun _ _ _ no => by cases no)
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
  have control {es : List IpNativeRoutedEv} {q' : Whole.State} {b u}
<<<<<<< HEAD
      (suffix : RoutedV4Suffix c₀ { st with q := q } local_.host.now.val t es s'.host.now.val q')
      (obs : RoutedV4Obs c₀ es b [] u) (_ : ErrorsCounted local_.host.limit4 local_.host.now.val (errorTimes4 l))
      (held : real.held = q.six.held) (router : real.defaultRouter = q.six.defaultRouter)
      (before : AccountedLog c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l
        { st with q := { q with six := real } }) :=
    (RunsAnswered4.control (st := { st with q := q }) suffix.answered suffix.keepsSix obs.none_back real held router
      before).2
  have routes {es : List IpNativeRoutedEv} {q' : Whole.State} {b u}
      (suffix : RoutedV4Suffix c₀ { st with q := q } local_.host.now.val t es s'.host.now.val q')
      (obs : RoutedV4Obs c₀ es b [] u) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
      (_ : ErrorsCounted local_.host.limit4 local_.host.now.val (errorTimes4 l))
      (plain : ∀ ev ∈ es, TakesNoRedirect c₀ ev) (unset : redirOf local_.host = none)
      (hops : DefaultHops4 c₀ l { st with q := q }) :=
    And.intro (before.no_redirect run hops.stored suffix.runs (obs.sends_nothing (by simp) suffix.keepsSix) plain ready rfl unset)
      (suffix.answered.hops4 obs.none_back plain (suffix.fits small) hops)
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      (suffix : RoutedV4Suffix c₀ { st with q := q } local_.host.now.val t es s'.host.now.val q')
      (obs : RoutedV4Obs c₀ es b [] u) (_ : ErrorsCounted local_.host.limit4 local_.host.now.val (errorTimes4 l))
      (held : real.held = q.six.held) (router : real.defaultRouter = q.six.defaultRouter)
      (before : StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l
        { st with q := { q with six := real } }) :=
    (RunsAnswered4.control (st := { st with q := q }) suffix.answered suffix.keepsSix obs.none_back real held router
      before).2
=======
      (suffix : RoutedV4Suffix c₀ { st with q := q } s.host.now.val t es s'.host.now.val q')
      (obs : RoutedV4Obs c₀ es b [] u) (_ : ErrorsCounted s.host.limit4 s.host.now.val (errorTimes4 l))
      (before : StackAccept.ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l { st with q := q }) :=
    suffix.answered.control obs.none_back before
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
  have owedWire {b : StackDriven.IpState R MB} {q' : Whole.State}
      (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 b q') :
      ∀ f ∈ q'.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 :=
    ready.inv.owedFits base.mtu
  have clockAfter {es : List IpNativeRoutedEv} {n' : Nat} (latest : n' = r.latest (l ++ es)) (bound : n' ≤ t)
      (called : callTime now ≤ t) (reached : n' = s.host.now.val ∨ n' = t) : max (callTime now) n' = t := by
    rcases reached with same | same
    · rw [same]
    · rw [same]; exact Nat.max_eq_right called
  unfold V4ArrivesOn
  dsimp only
  rw [clock]
  cases arrival with
  | @done _ es q1 suffix obs ready =>
    have next := log.append (xs := [.below (.Packet (.Ipv4 p link))]) suffix le obs
      (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [tookAbove]) .nil rfl (fun k r member _ => ready.inv.sound k r member)
      (quiet suffix obs) (control suffix obs)
      (routes suffix obs ready)
    exact ⟨.Done, s', run, trivial, Or.inl ⟨_, fun _ => view.close reads' ready next.runs next.kept next.latest next.errors next.control next.left next.plain next.tail,
      suffix.at_call, log.onTime next ready.inv.heldNone (owedWire ready) suffix.at_call,
      (fun no => by cases no), (fun _ no => by cases no)⟩⟩
  | @waiting _ es _ icmp left reason suffix obs ready =>
    have settled := log.append (xs := []) suffix le obs rfl rfl .nil rfl
      (fun k r member _ => ready.inv.sound k r member) (quiet suffix obs) (control suffix obs) (routes suffix obs ready)
    rw [List.append_nil] at settled
    have allowed : r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record (.Packet (.Ipv4 p link)))) :=
      fun _ _ => IpEvolvedState.controlOnlyAt_held icmp
    have next := settled.leave allowed fun run => ⟨_, run, by
      have owed := ready.inv.owed.frames_len
      exact reason.imp (.imp_right fun full => by rwa [ready.inv.ringFrozen, owed])
        (.imp_right fun some_ none_ => by rw [none_] at owed; exact some_.ne owed)⟩
    exact ⟨.Done, s', run, trivial, Or.inr ⟨rfl, waits left, _, allowed,
      view.close reads' ready next.runs next.kept next.latest next.errors next.control next.left next.plain next.tail,
      suffix.at_call, log.onTime next ready.inv.heldNone (owedWire ready) suffix.at_call⟩⟩
  | @up u up _ es q1 suffix obs ready readUp returnable sender =>
    have next := log.append (xs := [.below (.Packet (.Ipv4 p link)), .up (.record u)]) suffix le obs
      (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [tookAbove]) (.cons (readUp4_to_reading _ _ readUp) .nil) rfl
      (fun k r member _ => ready.inv.sound k r member) (quiet suffix obs) (control suffix obs)
      (routes suffix obs ready)
    have clock' : r.clock (l ++ es) now = t := by
      simp only [Machines.Rfc.clock]
      rw [← next.latest]
      exact clockAfter next.latest (suffix.after_le le) (Nat.le_max_left _ _) (suffix.clock.imp (·.1) (·.1))
    refine ⟨.Up u, s', run, trivial, Or.inl ⟨es, fun _ => view.close reads' ready next.runs next.kept next.latest next.errors next.control next.left next.plain next.tail,
      suffix.at_call, log.onTime next ready.inv.heldNone (owedWire ready) suffix.at_call,
      (fun no => by cases no), ?_⟩⟩
    intro u' same why back
    obtain rfl : u = u' := layer.Arrival.Up.inj same
    rw [clock']
    have atCall : max (callTime now) s'.host.now.val = t :=
      clockAfter next.latest (suffix.after_le le) (Nat.le_max_left _ _) (suffix.clock.imp (·.1) (·.1))
    have finish {b' es' q'' above} (call : (ipTakes R MB).refused s' now why = ok b')
        (readWhy : V4RefusalRead why above)
        (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st s'.host.limit4 s'.host.now.val t q1 above [] b' es' q'') :
        ∃ s'' es', (ipTakes R MB).refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below (.Packet (.Ipv4 p link)) :: answer (.Up u) ++ [.above (.refusal why)]) ∧
          r.At t es' ∧ OnTime r (l ++ es) es' t t := by
<<<<<<< HEAD
      obtain ⟨s'', ranWhy, reads''⟩ := view.refused reads' call
      exact ⟨s'', es', ranWhy, returned.reached view base next (suffix.after_le le) small reads'' (congrArg Prod.snd (refused_held4 call))
        (xs := [.above (.refusal why)]) (by simp [tookBelow]) (readWhy _).symm .nil rfl (came := fun _ _ _ shown => by
          obtain ⟨pr, dg, unit, rfl⟩ := readWhy.handed back shown
          refine ⟨wire p.val, ⟨castOf link, ?_⟩, sender pr dg unit⟩
          rw [List.flatMap_append, obs.below]
          exact List.mem_append_right _ (List.mem_singleton_self _))⟩
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      obtain ⟨s'', ranWhy, reads''⟩ := view.refused reads' call
      exact ⟨s'', es', ranWhy, returned.reached view base next (suffix.after_le le) reads''
        (xs := [.above (.refusal why)]) (by simp [tookBelow]) (readWhy _).symm .nil rfl⟩
=======
      exact ⟨b', es', call, returned.reached view base next (suffix.after_le le) (view.refused reads' call)
        (xs := [.above (.refusal why)]) (by simp [tookBelow]) (readWhy _).symm .nil rfl⟩
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    rcases returnable with ⟨pr, err, rfl⟩ | ⟨pr, dg, rfl, nonempty, version, handed⟩
    · rcases back with rfl | ⟨_, _, no, _⟩
      · obtain ⟨call, returned⟩ := routed_v4_refused_error base ready now t pr err
        exact finish call (fun h => by simp [tookAbove, RfcFormIpReading.ipReading]) returned
      · cases no
    · rcases back with rfl | ⟨_, d, same, rfl⟩
      · obtain ⟨b', es', q'', call, returned⟩ := routed_v4_refused_datagram base ready now dg .Protocol
          (.Neither (.Upward (.Transport pr dg))) nonempty version rfl handed
        rw [atCall] at returned
        exact finish call (fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) returned
      · obtain rfl : dg = d := by injection same with same; injection same
        obtain ⟨b', es', q'', call, returned⟩ := routed_v4_refused_datagram base ready now dg .Port
          (.Refused ⟨dg⟩) nonempty version rfl handed
        rw [atCall] at returned
        exact finish call (fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) returned
  | @held _ es q1 u up suffix obs atClock read =>
    have next := log.append (xs := [.below (.Packet (.Ipv4 p link))]) suffix le obs
      (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [tookAbove]) .nil rfl read.sound (quiet suffix obs) (control suffix obs)
      (fun _ plain unset hops => ⟨by
        obtain ⟨_, _, _, released, rest⟩ := read.drop
        exact before.no_redirect run hops.stored (suffix.append rest.suffix).runs
          ((obs.append rest.obs).sends_nothing (by simp) (suffix.append rest.suffix).keepsSix)
          (fun ev member => (List.mem_append.mp member).elim (plain ev) (rest.obs.takes_nothing ev))
          rest.ready (congrArg Prod.snd (release_held4 (now := now) (why := none) released)) unset,
        suffix.answered.hops4 obs.none_back plain (suffix.fits small) hops⟩)
    have clock' : r.clock (l ++ es) now = t := by
      simp only [Machines.Rfc.clock]
      rw [← next.latest, atClock]
      exact Nat.max_eq_right (Nat.le_max_left _ _)
    have leAfter : s'.host.now.val ≤ t := le_of_eq atClock
    obtain ⟨onTime, came⟩ : OnTime r l es t t ∧ ∀ pr dg, u = .Upward (.Transport pr dg) →
        SenderCame4 ((l ++ es).flatMap (ipNativeRoutedBelow c₀)) (wire dg.packet.val) := by
      obtain ⟨evC, qC, step, below, above, time, six, heldNone, owed, rule, hands⟩ := read.completes
      have one : RoutedV4Suffix c₀ { st with q := q1 } s'.host.now.val t [evC] t qC := by
        rw [atClock]; exact .one (st := { st with q := q1 }) step six time rule
<<<<<<< HEAD
      obtain ⟨_, lifted⟩ := ipNativeRoutedRuns_lift_six (realSix := real) one.keepsSix
        (by rw [view.sixHeld]; exact congrArg _ next.six.symm)
        (by rw [view.sixDefault]; exact congrArg _ next.six.symm) one.runs
      have runs := runs_append_list next.runsInit lifted
      refine ⟨?_, fun pr dg unit => ?_⟩
      swap
      · obtain ⟨ev, address, is_, up⟩ := hands pr dg unit
        have came := ipNativeRoutedRuns_handsUp4 runs (List.mem_append_right _ (List.mem_singleton_self _)) is_ up
        rwa [List.flatMap_append, List.flatMap_singleton, below, List.append_nil] at came
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      obtain ⟨_, lifted⟩ := ipNativeRoutedRuns_lift_six (realSix := real) one.keepsSix
        (by rw [view.sixHeld]; exact congrArg _ next.six.symm)
        (by rw [view.sixDefault]; exact congrArg _ next.six.symm) one.runs
      have runs := runs_append_list next.runsInit lifted
=======
      have runs := runs_append_list next.runsInit one.runs
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      rw [List.append_assoc] at runs
      exact routed_onTime_of_own below above time
        (ipNativeRouted_onTime_of_runs log.runsInit log.sound runs heldNone owed (by
          intro e member te when
          rcases List.mem_append.mp member with first | last
          · exact suffix.at_call e first te when
          · exact one.at_call e last te when))
    refine ⟨.Held, s', run, trivial, Or.inl ⟨es, (fun no => absurd rfl no), suffix.at_call, onTime,
      (fun _ => ?_), (fun _ no => by cases no)⟩⟩
    refine ⟨?_, some u, read.held, fun x same => ?_⟩
    · obtain ⟨b', es', q'', call, returned⟩ := read.drop
      rw [clock']
<<<<<<< HEAD
      exact ⟨s'', es', ranWhy, returned.rebase.reached view base next leAfter small reads'' (congrArg Prod.snd (release_held4 (now := now) (why := none) call))
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      exact ⟨s'', es', ranWhy, returned.rebase.reached view base next leAfter reads''
=======
      exact ⟨b', es', call, returned.rebase.reached view base next leAfter (view.release reads' call)
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
        (xs := [.released]) rfl rfl .nil rfl⟩
    · obtain rfl : u = x := Option.some.inj same
      rw [clock']
      refine ⟨?_, fun why back => ?_⟩
      · obtain ⟨b', es', q'', call, returned⟩ := read.accept
<<<<<<< HEAD
        obtain ⟨s'', ranWhy, reads''⟩ := view.release reads' call
        exact ⟨s'', es', ranWhy, returned.rebase.reached view base next leAfter small reads'' (congrArg Prod.snd (release_held4 (now := now) (why := none) call))
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
        obtain ⟨s'', ranWhy, reads''⟩ := view.release reads' call
        exact ⟨s'', es', ranWhy, returned.rebase.reached view base next leAfter reads''
=======
        exact ⟨b', es', call, returned.rebase.reached view base next leAfter (view.release reads' call)
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
          (xs := [.up (.record u)]) (by simp [tookBelow]) (by simp [tookAbove])
          (.cons (readUp4_to_reading _ _ read.reads) .nil) rfl⟩
      · obtain ⟨k, above, refusedCall, readWhy, b', es', q'', call, returned⟩ := read.refuse why back
<<<<<<< HEAD
        obtain ⟨s'', ranWhy, reads''⟩ := view.release reads' call
        exact ⟨k, view.heldRefused reads' refusedCall, s'', es', ranWhy, returned.rebase.reached view base next leAfter small reads'' (congrArg Prod.snd (release_held4 (now := now) (why := some k) call))
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
        obtain ⟨s'', ranWhy, reads''⟩ := view.release reads' call
        exact ⟨k, view.heldRefused reads' refusedCall, s'', es', ranWhy, returned.rebase.reached view base next leAfter reads''
=======
        exact ⟨k, refusedCall, b', es', call, returned.rebase.reached view base next leAfter (view.release reads' call)
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
          (xs := [.up (.record u), .above (.refusal why)]) (by simp [tookBelow])
          (by
            rw [← readWhy (h ++ [.below (.Packet (.Ipv4 p link))] ++ [.up (.record u)])]
            simp [tookAbove])
          (.cons (readUp4_to_reading _ _ read.reads) .nil) rfl (came := fun _ _ _ shown => by
            obtain ⟨pr, dg, unit, rfl⟩ := readWhy.handed back shown
            exact came pr dg unit)⟩

end

/-- `Host.set_now` changes only the clock and the two route caches. -/
theorem set_now_clock_and_caches {h h' : StackDifftest.StackHost R MB} {now : U64}
    (hs : Host.set_now (ipMem R MB) h now = ok h') :
    h' = { h with
      now := h'.now
      last4 := h'.last4
      last4_until := h'.last4_until
      last6 := h'.last6
      last6_until := h'.last6_until } := by
  unfold Host.set_now at hs; rw [call_time_eq, bind_ok] at hs
  split_ifs at hs <;> (simp only [bind_ok] at hs; have := Result.ok_injective hs; subst this; rfl)

/-- The native IPv4 arrival: with IPv4 routes it first sets the clock, then reads the packet. -/
theorem routed_v4_call {s : StackDriven.IpState R MB} {hE : StackDifftest.StackHost R MB} {now : U64}
    {p : Slice U8} {link : fictionet_interface_packets.LinkCast}
    {a : layer.Arrival V4Up fictionet_interface_packets.Taken} {s' : StackDriven.IpState R MB}
    (entered : (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now)
      else ok s.host) = ok hE)
    (run : v4.arrive (ipMem R MB) { s with host := hE } (callNow now) link p = ok (a, s')) :
    (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]
  dsimp only
  rw [entered, bind_ok]
  exact run

/-- The routed state a native IPv4 arrival reads the packet at. Without IPv4 routes it is the
state the call found; with them the clock is the later of itself and the call's time, which the
spec runs as one `.age` event at that clock. -/
theorem routed_v4_enter
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) (now : U64) :
    ∃ (hE : StackDifftest.StackHost R MB) (q1 : Whole.State) (pre : List IpNativeRoutedEv),
      (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now)
        else ok s.host) = ok hE ∧
      RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := hE } q1 ∧
      q1.reasm = st.q.reasm ∧
      RoutedV4Suffix c₀ st s.host.now.val (max (callTime now) s.host.now.val) pre hE.now.val q1 ∧
      RoutedV4Obs c₀ pre [] [] [] ∧
      max (callTime now) hE.now.val = max (callTime now) s.host.now.val ∧
      (LeftOwed (ipMem R MB) hE (callNow now) → LeftOwed (ipMem R MB) s.host (callNow now)) ∧
      (r4 = [] ∨ (callNow now).val ≤ hE.now.val) := by
  by_cases empty : s.host.routes4_len = 0#usize
  · exact ⟨s.host, st.q, [], by simp [empty], ready, rfl, .nil, .nil, rfl, id,
      .inl (by rw [← ready.inv.routes4Take]; simp [liveRoutes4, empty])⟩
  · have tick : (callNow now).val = callTime now := callNow_val now
    have limit : (callNow now).val < U64.max := by
      rw [callNow_val]
      have positive : 0 < U64.max := by rw [U64.max_eq]; decide
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    obtain ⟨h0, set, clock0, _, _, inv0⟩ := ready.inv.with_set_now_later (callNow now)
    have twice : (callNow (callNow now)).val = (callNow now).val := by rw [callNow_val, callNow_val]; omega
    have clock : h0.now.val = max (callTime now) s.host.now.val := by rw [clock0, twice, tick]
    obtain ⟨k4, k6, q1, step, inv1, shape⟩ :=
      inv0.age_step (max (callTime now) s.host.now.val) (by rw [ready.aged]; exact Nat.le_max_right _ _)
        (by show _ ≤ h0.now.val; rw [clock])
    have redirect : redirOf ({ s with host := h0 } : StackDriven.IpState R MB).host = redirOf s.host := by
      show redirOf h0 = redirOf s.host
      rw [set_now_clock_and_caches set]; rfl
    have ready1 : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := h0 } q1 :=
      { inv := inv1
        v6_entries := by rw [shape]; exact ready.v6_entries
        noStale := by
          rcases ready.noStale with none | clean
          · exact Or.inl none
          · right; unfold NoStaleRoute4 at clean ⊢; rw [redirect, shape]; exact clean
        clean6 := by intro some e member; rw [shape] at member; exact ready.clean6 some e member
        aged := by rw [shape]; exact clock.symm }
    have native : IpNativeRoutedStep c₀ st
        (.evolved (.normal (.age (max (callTime now) s.host.now.val) k4 k6))) { st with q := q1 } :=
      base.normal (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4 (by simp [Whole.Ev.Reconfig]) step
    have used : (s.host.routes4_len != 0#usize) = true := by simpa using empty
    refine ⟨h0, q1, _, by simp only [used, ↓reduceIte]; exact set, ready1, by rw [shape], ?_,
      .one (ev := .evolved (.normal (.age (max (callTime now) s.host.now.val) k4 k6))) rfl rfl rfl rfl, by rw [clock, ← Nat.max_assoc, Nat.max_self],
      fun left => native_leftOwed_of_set_now set limit left,
      .inr (by rw [clock, tick]; exact Nat.le_max_left _ _)⟩
    rw [clock]
    exact .at_clock native rfl

/-- A held read does not look at the model state stored with the settings. -/
theorem RoutedV4HeldRead.any_q
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {q q' : Whole.State} {t : Nat} {now : U64}
    {u : V4Up} {up : Whole.Up}
    (read : RoutedV4HeldRead c₀ c e4 e6 r4 r6 g4 g6 s { st with q := q' } q t now u up) :
    RoutedV4HeldRead c₀ c e4 e6 r4 r6 g4 g6 s st q t now u up where
  held := read.held
  reads := read.reads
  completes := read.completes
  sound := read.sound
  drop := by
    obtain ⟨s', es, q'', run, back⟩ := read.drop
    exact ⟨s', es, q'', run, ⟨back.suffix, back.obs, back.ready, back.counted, back.answered⟩⟩
  accept := by
    obtain ⟨s', es, q'', run, back⟩ := read.accept
    exact ⟨s', es, q'', run, ⟨back.suffix, back.obs, back.ready, back.counted, back.answered⟩⟩
  refuse := fun why reads => by
    obtain ⟨k, above, refused, readAbove, s', es, q'', run, back⟩ := read.refuse why reads
    exact ⟨k, above, refused, readAbove, s', es, q'', run, ⟨back.suffix, back.obs, back.ready, back.counted, back.answered⟩⟩

/-- An arrival read at the entered state is one at the state the call found, with the entering
events in front. -/
theorem RoutedV4Arrival.entered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {hE : StackDifftest.StackHost R MB}
    {q1 : Whole.State} {pre : List IpNativeRoutedEv} {t : Nat} {now : U64} {p : Slice U8}
    {link : fictionet_interface_packets.LinkCast}
    {a : layer.Arrival V4Up fictionet_interface_packets.Taken} {s' : StackDriven.IpState R MB}
    (suffix : RoutedV4Suffix c₀ st s.host.now.val t pre hE.now.val q1)
    (obs : RoutedV4Obs c₀ pre [] [] [])
    (left : LeftOwed (ipMem R MB) hE (callNow now) → LeftOwed (ipMem R MB) s.host (callNow now))
    (arrival : RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 { s with host := hE } { st with q := q1 } t now p link a s') :
    RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link a s' := by
  cases arrival with
  | done suffix' obs' ready => exact .done (suffix.append suffix') (obs.after obs') ready
  | up suffix' obs' ready reads returnable sender =>
    exact .up (suffix.append suffix') (obs.after obs') ready reads returnable sender
  | waiting control owed reason suffix' obs' ready =>
    exact .waiting control (left owed) reason (suffix.append suffix') (obs.after obs') ready
  | held suffix' obs' atClock read => exact .held (suffix.append suffix') (obs.after obs') atClock read.any_q

#print axioms set_now_clock_and_caches
#print axioms routed_v4_call
#print axioms routed_v4_enter
#print axioms RoutedV4HeldRead.any_q
#print axioms RoutedV4Arrival.entered
#print axioms RoutedV4Log.runsInit
#print axioms RoutedV4Log.append
#print axioms RoutedV4Suffix.at_call
#print axioms RoutedV4Log.onTime
#print axioms routed_onTime_of_own
#print axioms RoutedV4Returned.rebase
#print axioms RoutedV4Returned.reached
#print axioms RoutedV4Arrival.arrives

end StackGlue.Poll
