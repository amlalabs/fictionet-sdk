import StackProofs.Acceptance.AskedEach

/-! # The ARP requests that a program saw on the device

`Replay.asks` reads Link's lists of its requests off the frames that went out, for a program with the one address 192.0.2.1/24
to which no frame came and whose device refused none. `run_addresses` says that the IPv4 addresses of IP's record are those it
was given last, whichever run of its rules is looked at. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

noncomputable section

/-! ## The frames -/

def wentOf : Passed → Option (List U8)
  | .went frame => some frame
  | .came _ => none

/-- The address that a frame on the device asks for. -/
def asksFor (frame : List U8) : Option _root_.Link.Bytes := asksOf (.frame (frame.map _root_.Link.ofWire))

/-- The frames of Link that went out are those the device was given. -/
theorem Replay.went {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r) :
    (framesPassed r.linkEvents).filterMap wentOf = g.sent.map Prod.snd ∧ g.sent.map Prod.snd = (steps.map Step.wrote).flatten := by
  induction replay with
  | nil => exact ⟨rfl, rfl⟩
  | @next steps g r before step more told _ hold shown tells _ ih =>
    have split : framesPassed (r.linkEvents ++ more.linkEvents) = framesPassed r.linkEvents ++ framesPassed more.linkEvents :=
      List.filterMap_append
    have sent : (told.sent ++ step.wrote.map (step.now, ·)).map Prod.snd = g.sent.map Prod.snd ++ step.wrote := by
      rw [tells.sent, List.map_append, List.map_map]; simp [Function.comp_def]
    constructor
    · show (framesPassed (r.linkEvents ++ more.linkEvents)).filterMap wentOf = (told.sent ++ step.wrote.map (step.now, ·)).map Prod.snd
      rw [split, shown.frames, sent, List.filterMap_append, ih.1, List.filterMap_append, List.filterMap_map, List.filterMap_map]
      simp [Function.comp_def, wentOf]
    · show (told.sent ++ step.wrote.map (step.now, ·)).map Prod.snd = _
      rw [sent, ih.2, List.map_append, List.flatten_append]; simp

/-- What Link made down asks for what the frames ask for. -/
theorem down_asks {events : List LinkEv} {made : List _root_.Link.Calls.Down}
    (down : List.Forall₂ _root_.Link.Calls.linkReading.down (downs events) made) :
    made.filterMap asksOf = ((framesPassed events).filterMap wentOf).filterMap asksFor := by
  have same : (framesPassed events).filterMap wentOf = (downs events).filterMap fun
      | .unit _ frame => some frame
      | _ => none := by
    unfold framesPassed downs
    rw [List.filterMap_filterMap, List.filterMap_filterMap]
    refine congrArg (List.filterMap · events) (funext fun e => ?_)
    cases e <;> try rfl
    case down item => cases item <;> rfl
  rw [same]
  generalize downs events = items at down
  induction down with
  | nil => rfl
  | @cons item out _ _ is _ ih =>
    cases item with
    | unit rq frame =>
      cases is
      rw [List.filterMap_cons, List.filterMap_cons, ih]
      simp only [List.filterMap_cons, asksFor]
    | request rq => cases is; exact ih
    | refusal => exact is.elim

/-- A frame that Link took is one that came. -/
theorem below_came {events : List LinkEv} {done : List LinkEv} {octets : _root_.Link.Bytes}
    (mem : _root_.Link.Calls.Below.frame octets ∈ tookBelow _root_.Link.Calls.linkReading done events) :
    ∃ frame, .came frame ∈ framesPassed events := by
  induction events generalizing done with
  | nil => cases mem
  | cons e es ih =>
    unfold tookBelow at mem
    rcases List.mem_append.mp mem with mem | mem
    · cases e <;> simp [_root_.Link.Calls.linkReading] at mem
      exact ⟨_, List.mem_filterMap.mpr ⟨_, List.mem_cons_self, rfl⟩⟩
    · obtain ⟨frame, mem⟩ := ih mem
      exact ⟨frame, by
        obtain ⟨e, mem, is⟩ := List.mem_filterMap.mp mem
        exact List.mem_filterMap.mpr ⟨e, List.mem_cons_of_mem _ mem, is⟩⟩

theorem Replay.none_came {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r)
    (quiet : ∀ step ∈ steps, step.read = []) (frame : List U8) : .came frame ∉ framesPassed r.linkEvents := by
  induction replay with
  | nil => exact fun no => nomatch no
  | @next steps g r before step more told _ hold shown _ _ ih =>
    intro mem
    have mem : Passed.came frame ∈ framesPassed r.linkEvents ++ framesPassed more.linkEvents := by
      rw [show framesPassed r.linkEvents ++ framesPassed more.linkEvents = framesPassed (r.linkEvents ++ more.linkEvents) from
        List.filterMap_append.symm]
      exact mem
    refine (List.mem_append.mp mem).elim (ih fun step mem => quiet step (List.mem_append_left _ mem)) fun mem => ?_
    rw [shown.frames, quiet step (List.mem_append_right _ (List.mem_singleton.mpr rfl))] at mem
    simp at mem

/-! ## A program with one address -/

/-- The program gives the interface 192.0.2.1/24 and no other address, teaches it no neighbour, and polls in the first three seconds. -/
def Calm : ProgramCall → Prop
  | .poll asked _ => asked.micros.val ≤ 3000000
  | .pollEgress .. | .pollOne .. | .maintenance _ | .learn4 .. => False
  | .addresses asked _ => askedOf asked false = [(3221225985, 24)]
  | _ => True

/-- What is so of the program and of Link's record all the while. -/
structure Steady (g : Program) (r : Records) : Prop where
  now : g.now ≤ 3000000
  held : g.addrs false = [] ∨ g.addrs false = [(3221225985, 24)]
  broadcasts : ∀ all, .broadcasts all ∈ r.linkLog → ∀ a ∈ all, a = [192, 0, 2, 255]
  untaught : ∀ address mac, .neighbour address mac ∉ r.linkLog

theorem Replay.steady {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r)
    (started : s.started ≤ 3000000) (calm : ∀ step ∈ steps, Calm step.call) : Steady g r := by
  induction replay with
  | nil => exact ⟨started, .inl rfl, fun _ no => (nomatch no), fun _ _ no => nomatch no⟩
  | @next steps g r before step more told _ hold shown _ _ ih =>
    have ih := ih fun step mem => calm step (List.mem_append_left _ mem)
    have calm := calm step (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have held : heldBy step.addressing false = [] ∨ heldBy step.addressing false = [(3221225985, 24)] := by
      rw [shown.settings.addresses false]
      generalize step.call = call at calm
      cases call with
      | addresses asked answer => cases answer; exacts [ih.held, .inr calm]
      | _ => exact ih.held
    refine ⟨?_, held, fun all mem a here => ?_, fun address mac mem => ?_⟩
    · show step.now ≤ 3000000
      have clock := shown.clock
      unfold Clocked at clock
      rw [clock]
      have now := ih.now
      generalize step.call = call at calm
      cases call with
      | poll asked _ => exact max_le now calm
      | pollEgress | pollOne | maintenance | learn4 => exact calm.elim
      | _ => exact now
    · rcases List.mem_append.mp (show _ ∈ r.linkLog ++ more.linkLog from mem) with mem | mem
      · exact ih.broadcasts all mem a here
      · have here := ((shown.settings.broadcasts all mem).2 a).mp here
        unfold broadcasts4 at here
        rcases held with held | held <;> rw [held] at here
        · cases here
        · exact (List.mem_singleton.mp here).trans (by decide)
    · rcases List.mem_append.mp (show _ ∈ r.linkLog ++ more.linkLog from mem) with mem | mem
      · exact ih.untaught address mac mem
      · obtain ⟨_, _, is, -⟩ := shown.settings.learned address mac mem
        rw [is] at calm
        exact calm

/-- Link's lists hold the address of each ARP request that went out, in order, when no frame came, the device refused none, and
no request was for a broadcast address. -/
theorem Replay.asks {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r)
    (some_ : steps ≠ []) (steady : Steady g r) (ether : s.link.bareIp = false) (long : s.link.unreachableMs = 3000)
    (quiet : ∀ step ∈ steps, step.read = []) (taken : ∀ step ∈ steps, step.refused = [])
    (four : ∀ frame ∈ g.sent.map Prod.snd, OfArp (frame.map _root_.Link.ofWire) → ForIpv4 (frame.map _root_.Link.ofWire))
    (single : ∀ a ∈ (g.sent.map Prod.snd).filterMap asksFor,
      a ≠ [192, 0, 2, 255] ∧ a ≠ [255, 255, 255, 255] ∧ a ≠ [169, 254, 255, 255])
    {x : LinkHost} (runs : Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) r.linkLog x) :
    Asks x ((g.sent.map Prod.snd).filterMap asksFor) := by
  have kept : Kept (linkRules s) _root_.Link.Calls.linkReading r.linkLog r.linkEvents := by
    cases replay with
    | nil => exact (some_ rfl).elim
    | next _ _ _ _ _ hold => exact hold.crossed.lower.lower
  have is : (g.sent.map Prod.snd).filterMap asksFor = ((linkForm s.link).madeDown r.linkLog).filterMap asksOf := by
    rw [← replay.went.1]; exact (down_asks kept.down).symm
  rw [is] at single ⊢
  refine asks_each runs ether long (fun b f t chk p mem => ?_) (replay.linkMade.2 taken) steady.untaught (fun wire made arp => ?_)
    fun all mem a asked => ⟨fun here => (single a asked).1 (steady.broadcasts all mem a here), (single a asked).2⟩
  · have mem : _root_.Link.Calls.Below.frame b ∈ r.linkLog.flatMap (linkRules s).below :=
      List.mem_flatMap.mpr ⟨_, mem, List.mem_singleton.mpr rfl⟩
    rw [kept.below] at mem
    obtain ⟨frame, came⟩ := below_came mem
    exact replay.none_came quiet frame came
  · obtain ⟨n, lt, at_⟩ := List.getElem_of_mem made
    have lt_ : n < (downs r.linkEvents).length := kept.down.length_eq ▸ lt
    have down : _root_.Link.Calls.linkReading.down (downs r.linkEvents)[n] ((linkForm s.link).madeDown r.linkLog)[n] :=
      kept.down.get (i := n) lt_ lt
    rw [at_] at down
    have here := List.getElem_mem lt_
    generalize (downs r.linkEvents)[n] = out at down here
    cases out with
    | unit request body =>
      cases down
      obtain ⟨e, mem, at_⟩ := List.mem_filterMap.mp here
      refine four body (replay.linkMade.1 body (List.mem_filterMap.mpr ⟨e, mem, ?_⟩)) arp
      cases e <;> cases at_
      rfl
    | request => cases down
    | refusal => exact down.elim

/-! ## The addresses of IP -/

/-- The IPv4 addresses that IP was given last. -/
def givenLast (log : List IpNativeRoutedEv) : List fictionet_layer_ip.Cidr4 :=
  ((log.filterMap fun
    | .evolved (.commit change) => some change.addrs4
    | _ => none).getLast?).getD []

theorem move_addresses {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpEvolvedEv} (step : IpEvolvedMove c₀ st e st') :
    st'.addrs4 = match e with | .commit change => change.addrs4 | _ => st.addrs4 := by
  cases e with
  | normal => obtain ⟨-, _, -, rfl⟩ := step; rfl
  | routed => obtain ⟨-, -, -, -, -, _, -, rfl⟩ := step; rfl
  | taken => obtain ⟨-, -, -, -, -, -, _, -, rfl⟩ := step; rfl
  | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ := step; rfl
  | routedWrap6 => obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := step; rfl
  | commit => obtain ⟨-, rfl⟩ := step; rfl
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨-, rfl⟩ := step; rfl
    | group => obtain ⟨-, -, -, rfl⟩ := step; rfl
    | timeout => obtain ⟨_, -, rfl⟩ := step; rfl
  | configuredOut => obtain ⟨_, -, -, -, -, rfl⟩ := step; rfl
  | configuredOutUnsent => obtain ⟨_, -, -, -, rfl⟩ := step; rfl
  | configuredExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; rfl
  | configuredReconfig6 => obtain ⟨-, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩ := step <;> rfl

theorem run_addresses {s : Settings} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : ControlRun s.ip (ipStart s) log st) : st.addrs4 = givenLast log := by
  induction run with
  | nil made => exact made.2.1
  | @next log held after e _ step _ _ _ ih =>
    unfold givenLast at ih ⊢
    rw [List.filterMap_append]
    cases e with
    | evolved ev =>
      have moved : IpEvolvedMove s.ip held ev after := by
        have step := step.1
        cases ev <;> first | exact step.1 | exact step.2 | exact step
      rw [move_addresses moved]
      cases ev <;> first | (simp; done) | simpa using ih
    | orderedExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; simpa using ih
    | routedRedirect4 now k =>
      cases k with
      | none => obtain ⟨-, -, -, -, -, _, _, -, -, -, rfl⟩ := step; simpa using ih
      | some k => obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step; simpa using ih

end

end StackAccept
