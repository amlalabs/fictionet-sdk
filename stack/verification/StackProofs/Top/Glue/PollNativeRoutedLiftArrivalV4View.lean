import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4HeldRead

/-! One native IPv4 arrival, described once at the local routed state, gives
the full arrival clause on every state relation that reads that state. The
routed relation reads it directly. The capacity-bearing relation reads it
through its IPv6 address shadow.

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

/-- A delivery the upper layer can hand back to IPv4. -/
def V4Returnable (u : V4Up) : Prop :=
  (∃ pr err, u = .Upward (.Error pr err)) ∨
  ∃ pr dg, u = .Upward (.Transport pr dg) ∧ 0 < dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 4

/-- The exact result of one native IPv4 arrival at a local routed state. -/
inductive RoutedV4Arrival (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (t : Nat) (now : U64)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    layer.Arrival V4Up fictionet_interface_packets.Taken → StackDriven.IpState R MB → Prop
  | done {s' es q kept} (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q kept)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [])
      (ready : RoutedV4Ready (times := ({ st with kept4 := kept } : IpEvolvedState).times) c e4 e6 r4 r6 g4 g6 s' q) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link .Done s'
  | up {u up s' es q} (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [up])
      (ready : RoutedV4Ready (times := st.times) c e4 e6 r4 r6 g4 g6 s' q) (reads : ReadUp4 u up) (returnable : V4Returnable u) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link (.Up u) s'
  | waiting {s' es q} (control : v4Protocol (wire p.val) = 1)
      (left : LeftOwed (ipMem R MB) s.host (callNow now))
      (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q)
      (obs : RoutedV4Obs c₀ es [] [] []) (ready : RoutedV4Ready (times := st.times) c e4 e6 r4 r6 g4 g6 s' q) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link .Done s'
  | held {s' es q u up kept} (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q kept)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [])
      (atClock : s'.host.now.val = t)
      (read : RoutedV4HeldRead c₀ c e4 e6 r4 r6 g4 g6 s' { st with kept4 := kept } q t now u up) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link .Held s'

/-- The arrival clause of `IpNativeRoutedArrives`, over any state relation. -/
def V4ArrivesOn (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : Whole.Six)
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

/-- How a state relation reads a local routed state. `Reads a b` says the
relation's state `a` is read as the local state `b`. The log keeps the real
IPv6 cursor `real`, and the local model state carries `local6`. -/
structure RoutedV4View (c₀ c : Config) (e4₀ e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) (st : IpEvolvedState) (real local6 : Whole.Six)
    (Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop)
    (Reads : StackDriven.IpState R MB → StackDriven.IpState R MB → Prop) : Prop where
  sixHeld : real.held = local6.held
  sixDefault : real.defaultRouter = local6.defaultRouter
  arrive : ∀ {a b now p a' b'}, Reads a b → (ipTakes R MB).arrive b now (.Packet p) = ok (a', b') →
    ∃ s', (ipTakes R MB).arrive a now (.Packet p) = ok (a', s') ∧ Reads s' b'
  refused : ∀ {a b now why b'}, Reads a b → (ipTakes R MB).refused b now why = ok b' →
    ∃ s', (ipTakes R MB).refused a now why = ok s' ∧ Reads s' b'
  held : ∀ {a b o}, Reads a b → (ipTakes R MB).held b = ok o → (ipTakes R MB).held a = ok o
  heldRefused : ∀ {a b why o}, Reads a b → (ipTakes R MB).held_refused b why = ok o →
    (ipTakes R MB).held_refused a why = ok o
  release : ∀ {a b now o b'}, Reads a b → (ipTakes R MB).HoldsInst.release b now o = ok b' →
    ∃ s', (ipTakes R MB).HoldsInst.release a now o = ok s' ∧ Reads s' b'
  close : ∀ {a b q l h kept}, Reads a b →
    RoutedV4Ready (times := ({ st with kept4 := kept } : IpEvolvedState).times) c e4 e6 r4 r6 st.groups4 st.groups6 b q → q.six = local6 →
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l
      { st with q := { q with six := real }, kept4 := kept } →
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h →
    b.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l → Rel a l h

/-- A reached log, over the real IPv6 cursor, whose local state is `q`. -/
structure RoutedV4Log (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) (st : IpEvolvedState) (real local6 : Whole.Six)
    (l : List IpNativeRoutedEv) (h : List IpEv) (clock : Nat) (q : Whole.State) : Prop where
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l
    { st with q := { q with six := real } }
  kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  latest : clock = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l
  six : q.six = local6
  sound : ∀ k r, (k, r) ∈ q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r

section

variable {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {six₀ : Whole.Six} {ctor : Whole.State → Prop} {st : IpEvolvedState} {real local6 : Whole.Six}
  {Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop}
  {Reads : StackDriven.IpState R MB → StackDriven.IpState R MB → Prop}
  {l es : List IpNativeRoutedEv} {h xs : List IpEv} {n n' t : Nat} {q q' : Whole.State}
  {below : List Whole.Below} {above : List Whole.FromTransport} {up : List Whole.Up}

theorem RoutedV4Log.runsInit (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st real local6 l h n q) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l { st with q := { q with six := real } } :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) log.runs

/-- The view of a state with other older timeouts. -/
theorem RoutedV4View.keep (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st real local6 Rel Reads)
    (kept : List (Key × Nat × U64)) :
    RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor { st with kept4 := kept } real local6 Rel Reads :=
  { view with close := fun {_ _ _ _ _ _} => view.close }

/-- Append one call's events to a reached log. -/
theorem RoutedV4Log.append (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st real local6 Rel Reads)
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st real local6 l h n q)
    {kept : List (Key × Nat × U64)} (suffix : RoutedV4Suffix c₀ { st with q := q } n t es n' q' kept) (le : n ≤ t)
    (obs : RoutedV4Obs c₀ es below above up)
    (belowEq : below = tookBelow RfcFormIpReading.ipReading h xs)
    (aboveEq : above = tookAbove RfcFormIpReading.ipReading h xs)
    (upEq : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) up)
    (downEq : downs xs = [])
    (sound : ∀ k r, (k, r) ∈ q'.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r) :
    RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor { st with kept4 := kept } real local6 (l ++ es) (h ++ xs) n' q' := by
  obtain ⟨sixEq, lifted⟩ := ipNativeRoutedRuns_lift_six (realSix := real) suffix.keepsSix
    (by rw [view.sixHeld]; exact congrArg _ log.six.symm) (by rw [view.sixDefault]; exact congrArg _ log.six.symm)
    suffix.runs
  have runs := runs_append_list log.runs lifted
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) _ :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  exact {
    runs := runs
    kept := kept_native_routed_append init log.kept (obs.below.trans belowEq) (obs.above.trans aboveEq)
      (by rw [obs.up]; exact upEq) (by rw [obs.down, downEq]; exact .nil)
    latest := suffix.latest log.latest le
    six := sixEq.trans log.six
    sound := sound }

/-- Every appended event is at the call clock. -/
theorem RoutedV4Suffix.at_call {kept : List (Key × Nat × U64)} (suffix : RoutedV4Suffix c₀ st n t es n' q kept) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es := by
  intro e member time when
  change ipNativeRoutedTime c₀ e = some time at when
  rcases suffix.timed e member with quiet | atCall
  · rw [quiet] at when; cases when
  · rw [atCall] at when; exact (Option.some.inj when).symm

/-- The appended events keep the log finishable on time. -/
theorem RoutedV4Log.onTime
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st real local6 l h n q)
    {kept : List (Key × Nat × U64)} (next : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor { st with kept4 := kept } real local6 (l ++ es) (h ++ xs) n' q')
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
    (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 { st with q := q0 } n t q above up b es q') :
    RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st n t q above up b es q' :=
  ⟨returned.suffix, returned.obs, returned.ready⟩

/-- Read one returned call back on the relation, on time. -/
theorem RoutedV4Returned.reached {a b : StackDriven.IpState R MB}
    (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st real local6 Rel Reads)
    (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st real local6 l h n q) (le : n ≤ t)
    (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st n t q above up b es q') (reads : Reads a b)
    (belowEq : [] = tookBelow RfcFormIpReading.ipReading h xs)
    (aboveEq : above = tookAbove RfcFormIpReading.ipReading h xs)
    (upEq : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) up) (downEq : downs xs = []) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    Rel a (l ++ es) (h ++ xs) ∧ r.At t es ∧ OnTime r l es t t := by
  have inv := returned.ready.inv
  have next := log.append view returned.suffix le returned.obs belowEq aboveEq upEq downEq
    (fun k r member _ => inv.sound k r member)
  exact ⟨view.close reads returned.ready next.six next.runs next.kept next.latest, returned.suffix.at_call,
    log.onTime next inv.heldNone (fun f member => by rw [← base.mtu]; exact inv.owedWire f member)
      returned.suffix.at_call⟩

/-- The times of a state are no part of its open reassemblies. -/
theorem RoutedV4Ready.reads {s' : StackDriven.IpState R MB} {times times' : IpTimes}
    (ready : RoutedV4Ready (times := times) c e4 e6 r4 r6 g4 g6 s' q) (same : times = times') :
    RoutedV4Ready (times := times') c e4 e6 r4 r6 g4 g6 s' q := same ▸ ready

/-- A local native arrival is the full arrival clause on the relation. -/
theorem RoutedV4Arrival.arrives {s local_ s' : StackDriven.IpState R MB}
    {now : U64} {p : Slice U8} {link : fictionet_interface_packets.LinkCast}
    {a : layer.Arrival V4Up fictionet_interface_packets.Taken}
    (view : RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st real local6 Rel Reads)
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (reads : Reads s local_)
    (log : RoutedV4Log c₀ e4₀ g4 g6 six₀ ctor st real local6 l h local_.host.now.val q)
    (waits : LeftOwed (ipMem R MB) local_.host (callNow now) →
      OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now)
    (run : (ipTakes R MB).arrive local_ now (.Packet (.Ipv4 p link)) = ok (a, s'))
    (arrival : RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 local_ { st with q := q }
      (max (callTime now) local_.host.now.val) now p link a s') :
    V4ArrivesOn c₀ e4₀ g4 g6 six₀ Rel s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := max (callTime now) local_.host.now.val
  have clock : r.clock l now = t := by simp only [r, t, Machines.Rfc.clock, log.latest]
  have le : local_.host.now.val ≤ t := Nat.le_max_right _ _
  obtain ⟨real', ran, reads'⟩ := view.arrive reads run
  have owedWire {times : IpTimes} {b : StackDriven.IpState R MB} {q' : Whole.State}
      (ready : RoutedV4Ready (times := times) c e4 e6 r4 r6 st.groups4 st.groups6 b q') :
      ∀ f ∈ q'.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 := fun f member => by
    rw [← base.mtu]; exact ready.inv.owedWire f member
  have clockAfter {es : List IpNativeRoutedEv} {n' : Nat} (latest : n' = r.latest (l ++ es)) (bound : n' ≤ t)
      (called : callTime now ≤ t) (reached : n' = local_.host.now.val ∨ n' = t) : max (callTime now) n' = t := by
    rcases reached with same | same
    · rw [same]
    · rw [same]; exact Nat.max_eq_right called
  unfold V4ArrivesOn
  dsimp only
  rw [clock]
  cases arrival with
  | @done _ es q1 kept suffix obs ready =>
    have ready : RoutedV4Ready (times := ({ st with kept4 := kept } : IpEvolvedState).times) c e4 e6 r4 r6
      st.groups4 st.groups6 s' q1 := ready.reads rfl
    have next := log.append view (xs := [.below (.Packet (.Ipv4 p link))]) suffix le obs
      (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [tookAbove]) .nil rfl (fun k r member _ => ready.inv.sound k r member)
    exact ⟨.Done, real', ran, trivial, Or.inl ⟨_, fun _ => view.close reads' ready next.six next.runs next.kept next.latest,
      suffix.at_call, log.onTime next ready.inv.heldNone (owedWire ready) suffix.at_call,
      (fun no => by cases no), (fun _ no => by cases no)⟩⟩
  | waiting control left suffix obs ready =>
    have next := log.append view (xs := [.offered (.Packet (.Ipv4 p link))]) suffix le obs
      (by simp [tookBelow]) (by simp [tookAbove]) .nil rfl (fun k r member _ => ready.inv.sound k r member)
    exact ⟨.Done, real', ran, trivial, Or.inr ⟨rfl, waits left, _, (fun _ _ => IpEvolvedState.controlOnlyAt_held control),
      view.close reads' ready next.six next.runs next.kept next.latest,
      suffix.at_call, log.onTime next ready.inv.heldNone (owedWire ready) suffix.at_call⟩⟩
  | @up u up _ es q1 suffix obs ready readUp returnable =>
    have next := log.append view (xs := [.below (.Packet (.Ipv4 p link)), .up (.record u)]) suffix le obs
      (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [tookAbove]) (.cons (readUp4_to_reading _ _ readUp) .nil) rfl
      (fun k r member _ => ready.inv.sound k r member)
    have clock' : r.clock (l ++ es) now = t := by
      simp only [Machines.Rfc.clock]
      rw [← next.latest]
      exact clockAfter next.latest (suffix.after_le le) (Nat.le_max_left _ _) (suffix.clock.imp (·.1) (·.1))
    refine ⟨.Up u, real', ran, trivial, Or.inl ⟨es, fun _ => view.close reads' ready next.six next.runs next.kept next.latest,
      suffix.at_call, log.onTime next ready.inv.heldNone (owedWire ready) suffix.at_call,
      (fun no => by cases no), ?_⟩⟩
    intro u' same why back
    obtain rfl : u = u' := layer.Arrival.Up.inj same
    rw [clock']
    have atCall : max (callTime now) s'.host.now.val = t :=
      clockAfter next.latest (suffix.after_le le) (Nat.le_max_left _ _) (suffix.clock.imp (·.1) (·.1))
    have finish {b' es' q'' above} (call : (ipTakes R MB).refused s' now why = ok b')
        (readWhy : V4RefusalRead why above)
        (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st s'.host.now.val t q1 above [] b' es' q'') :
        ∃ s'' es', (ipTakes R MB).refused real' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below (.Packet (.Ipv4 p link)) :: answer (.Up u) ++ [.above (.refusal why)]) ∧
          r.At t es' ∧ OnTime r (l ++ es) es' t t := by
      obtain ⟨s'', ranWhy, reads''⟩ := view.refused reads' call
      exact ⟨s'', es', ranWhy, returned.reached view base next (suffix.after_le le) reads''
        (xs := [.above (.refusal why)]) (by simp [tookBelow]) (readWhy _).symm .nil rfl⟩
    rcases returnable with ⟨pr, err, rfl⟩ | ⟨pr, dg, rfl, nonempty, version⟩
    · rcases back with rfl | ⟨_, _, no, _⟩
      · obtain ⟨call, returned⟩ := routed_v4_refused_error base ready now t pr err
        exact finish call (fun h => by simp [tookAbove, RfcFormIpReading.ipReading]) returned
      · cases no
    · rcases back with rfl | ⟨_, d, same, rfl⟩
      · obtain ⟨b', es', q'', call, returned⟩ := routed_v4_refused_datagram base ready now dg .Protocol
          (.Neither (.Upward (.Transport pr dg))) nonempty version rfl
        rw [atCall] at returned
        exact finish call (fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) returned
      · obtain rfl : dg = d := by injection same with same; injection same
        obtain ⟨b', es', q'', call, returned⟩ := routed_v4_refused_datagram base ready now dg .Port
          (.Refused ⟨dg⟩) nonempty version rfl
        rw [atCall] at returned
        exact finish call (fun h => by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) returned
  | @held _ es q1 u up kept suffix obs atClock read =>
    have next := log.append view (xs := [.below (.Packet (.Ipv4 p link))]) suffix le obs
      (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [tookAbove]) .nil rfl read.sound
    have clock' : r.clock (l ++ es) now = t := by
      simp only [Machines.Rfc.clock]
      rw [← next.latest, atClock]
      exact Nat.max_eq_right (Nat.le_max_left _ _)
    have leAfter : s'.host.now.val ≤ t := le_of_eq atClock
    have onTime : OnTime r l es t t := by
      obtain ⟨evC, qC, step, below, above, time, six, heldNone, owed⟩ := read.completes
      have one : RoutedV4Suffix c₀ { st with q := q1, kept4 := kept } s'.host.now.val t [evC] t qC := by
        rw [atClock]; exact .one (st := { st with q := q1, kept4 := kept }) step six time
      obtain ⟨_, lifted⟩ := ipNativeRoutedRuns_lift_six (realSix := real) one.keepsSix
        (by rw [view.sixHeld]; exact congrArg _ next.six.symm)
        (by rw [view.sixDefault]; exact congrArg _ next.six.symm) one.runs
      have runs := runs_append_list next.runsInit lifted
      rw [List.append_assoc] at runs
      exact routed_onTime_of_own below above time
        (ipNativeRouted_onTime_of_runs log.runsInit log.sound runs heldNone owed (by
          intro e member te when
          rcases List.mem_append.mp member with first | last
          · exact suffix.at_call e first te when
          · exact one.at_call e last te when))
    refine ⟨.Held, real', ran, trivial, Or.inl ⟨es, (fun no => absurd rfl no), suffix.at_call, onTime,
      (fun _ => ?_), (fun _ no => by cases no)⟩⟩
    refine ⟨?_, some u, view.held reads' read.held, fun x same => ?_⟩
    · obtain ⟨b', es', q'', call, returned⟩ := read.drop
      obtain ⟨s'', ranWhy, reads''⟩ := view.release reads' call
      rw [clock']
      exact ⟨s'', es', ranWhy, returned.rebase.reached (view.keep kept) (base.keep kept) next leAfter reads''
        (xs := [.released]) rfl rfl .nil rfl⟩
    · obtain rfl : u = x := Option.some.inj same
      rw [clock']
      refine ⟨?_, fun why back => ?_⟩
      · obtain ⟨b', es', q'', call, returned⟩ := read.accept
        obtain ⟨s'', ranWhy, reads''⟩ := view.release reads' call
        exact ⟨s'', es', ranWhy, returned.rebase.reached (view.keep kept) (base.keep kept) next leAfter reads''
          (xs := [.up (.record u)]) (by simp [tookBelow]) (by simp [tookAbove])
          (.cons (readUp4_to_reading _ _ read.reads) .nil) rfl⟩
      · obtain ⟨k, above, refusedCall, readWhy, b', es', q'', call, returned⟩ := read.refuse why back
        obtain ⟨s'', ranWhy, reads''⟩ := view.release reads' call
        exact ⟨k, view.heldRefused reads' refusedCall, s'', es', ranWhy, returned.rebase.reached (view.keep kept) (base.keep kept) next leAfter reads''
          (xs := [.up (.record u), .above (.refusal why)]) (by simp [tookBelow])
          (by
            rw [← readWhy (h ++ [.below (.Packet (.Ipv4 p link))] ++ [.up (.record u)])]
            simp [tookAbove])
          (.cons (readUp4_to_reading _ _ read.reads) .nil) rfl⟩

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
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready (times := st.times) c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) (now : U64) :
    ∃ (hE : StackDifftest.StackHost R MB) (q1 : Whole.State) (pre : List IpNativeRoutedEv),
      (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now)
        else ok s.host) = ok hE ∧
      RoutedV4Ready (times := st.times) c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := hE } q1 ∧
      q1.reasm = st.q.reasm ∧
      RoutedV4Suffix c₀ st s.host.now.val (max (callTime now) s.host.now.val) pre hE.now.val q1 ∧
      RoutedV4Obs c₀ pre [] [] [] ∧
      max (callTime now) hE.now.val = max (callTime now) s.host.now.val ∧
      (LeftOwed (ipMem R MB) hE (callNow now) → LeftOwed (ipMem R MB) s.host (callNow now)) := by
  by_cases empty : s.host.routes4_len = 0#usize
  · exact ⟨s.host, st.q, [], by simp [empty], ready, rfl, .nil, .nil, rfl, id⟩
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
    have ready1 : RoutedV4Ready (times := st.times) c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := h0 } q1 :=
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
      base.normal (q := st.q) ready.inv.six (by simp [Whole.Ev.Reconfig]) step
    have used : (s.host.routes4_len != 0#usize) = true := by simpa using empty
    refine ⟨h0, q1, _, by simp only [used, ↓reduceIte]; exact set, ready1, by rw [shape], ?_,
      .one (ev := .evolved (.normal (.age (max (callTime now) s.host.now.val) k4 k6))) rfl rfl rfl rfl, by rw [clock, ← Nat.max_assoc, Nat.max_self],
      fun left => native_leftOwed_of_set_now set limit left⟩
    rw [clock]
    exact .at_clock native (fun reconfig => by cases reconfig) rfl

/-- A held read does not look at the model state stored with the settings. -/
theorem RoutedV4HeldRead.any_q
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
    exact ⟨s', es, q'', run, ⟨back.suffix, back.obs, back.ready⟩⟩
  accept := by
    obtain ⟨s', es, q'', run, back⟩ := read.accept
    exact ⟨s', es, q'', run, ⟨back.suffix, back.obs, back.ready⟩⟩
  refuse := fun why reads => by
    obtain ⟨k, above, refused, readAbove, s', es, q'', run, back⟩ := read.refuse why reads
    exact ⟨k, above, refused, readAbove, s', es, q'', run, ⟨back.suffix, back.obs, back.ready⟩⟩

/-- An arrival read at the entered state is one at the state the call found, with the entering
events in front. -/
theorem RoutedV4Arrival.entered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
  | up suffix' obs' ready reads returnable =>
    exact .up (suffix.append suffix') (obs.after obs') ready reads returnable
  | waiting control owed suffix' obs' ready =>
    exact .waiting control (left owed) (suffix.append suffix') (obs.after obs') ready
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
