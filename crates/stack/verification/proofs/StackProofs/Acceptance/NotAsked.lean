import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollInterfaceConstructor

/-! # A host that asked for no link address

Link's rules put an IPv4 address on the list of those asked for only with the ARP request for it, which is on the device
unless the device refused it (`asks_nothing`). So on bare IP, and over IPv4 on an Ethernet device that carried no ARP frame
and refused none, no packet waits because a request for its next hop may not go yet (`bare_never_spaced`, `never_spaced`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The frame's type is that of ARP (RFC 826). -/
def OfArp (wire : _root_.Link.Bytes) : Prop := (wire.drop 12).take 2 = [8, 6]

instance (wire : _root_.Link.Bytes) : Decidable (OfArp wire) := by unfold OfArp; infer_instance

theorem ofArp_encodes {src : _root_.Link.Bytes} {p : _root_.Link.Arp.Packet} {toHw : Option _root_.Link.Bytes}
    {r : _root_.Link.Eth.Request} {wire : _root_.Link.Bytes} (frame : _root_.Link.Arp.EthFrameFor src p toHw r)
    (encodes : _root_.Link.Eth.Encodes r wire) : OfArp wire := by
  obtain ⟨-, body, -, tag⟩ := frame
  obtain ⟨-, -, -, -, -, -, pad, -, rfl⟩ := encodes
  have twelve : (r.dst.toList ++ r.src.toList).length = 12 := by simp
  unfold OfArp _root_.Link.Eth.header
  rw [tag, body]
  simp only [List.append_assoc, List.nil_append]
  rw [← List.append_assoc, List.drop_left' twelve]
  simp only [_root_.Link.Eth.Client.lengthType, _root_.Link.Eth.etherTypeArp]
  exact List.take_left' (show ([8, 6] : _root_.Link.Bytes).length = 2 from rfl)

/-- What puts an address on the list. -/
theorem step_asked {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (step : _root_.Link.Calls.Step c q e q') : q'.arp.asked = q.arp.asked ∨ c.bareIp = false ∧
      ((∃ wire, .frame wire ∈ (_root_.Link.Calls.rfc c).down e ∧ OfArp wire) ∨ ∃ why dropped, e = .deviceRefusedOwn why dropped) := by
  cases e
  case station e =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨arp, m, own, -, rfl, -, sole⟩ := step
    cases e
    case request t target p r w =>
      refine .inr ⟨sole.1.resolve_left (by rintro ⟨⟩), .inl ⟨w, List.mem_singleton.mpr rfl, ?_⟩⟩
      obtain ⟨-, -, -, ⟨-, -, frame, encodes⟩ | ⟨-, -, -, ⟨_, -, -, -, frame⟩, encodes⟩, -, -⟩ := own
      · exact ofArp_encodes frame encodes
      · exact ofArp_encodes frame encodes
    all_goals left; simp only [_root_.Link.Station.Step] at own; grind
  case evict claim _ =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, m, -, gone⟩ := step
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes, _root_.Link.Calls.State.at] at gone <;> grind
  case deviceRefusedOwn why dropped =>
    simp only [_root_.Link.Calls.Step] at step
    cases dropped
    case request => obtain ⟨_, _, -, -, -, ether⟩ := step; exact .inr ⟨ether.1, .inr ⟨_, _, rfl⟩⟩
    all_goals left; simp only [_root_.Link.Calls.StepOwn, _root_.Link.Calls.State.at, _root_.Link.Station.Step] at step; grind
  all_goals left; simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind

/-- With no ARP frame made and none refused, or on bare IP, the list is empty. -/
theorem asks_nothing {c : _root_.Link.Calls.Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (none_ : c.bareIp = true ∨ (∀ wire, .frame wire ∈ (linkForm c).madeDown log → ¬ OfArp wire) ∧
      ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) : x.state.arp.asked = [] := by
  induction runs with
  | nil first => cases first; rfl
  | @snoc log q q' e _ step ih =>
    have ih := ih (none_.imp_right fun ⟨made, refused⟩ =>
      ⟨fun wire mem => made wire (by unfold Machines.Rfc.madeDown at mem ⊢; rw [List.flatMap_append]; exact List.mem_append_left _ mem),
        fun why dropped mem => refused why dropped (List.mem_append_left _ mem)⟩)
    cases e with
    | rule e =>
      obtain ⟨-, state, step, rfl⟩ := step
      rcases step_asked step with same | ⟨ether, new⟩
      · exact same.trans ih
      · rcases none_ with bare | ⟨made, refused⟩
        · exact absurd (bare.symm.trans ether) (by decide)
        · rcases new with ⟨wire, down, arp⟩ | ⟨why, dropped, rfl⟩
          · refine absurd arp (made wire ?_)
            unfold Machines.Rfc.madeDown
            rw [List.flatMap_append]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_singleton.mpr rfl, down⟩)
          · exact absurd (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (refused why dropped)
    | address4 asked =>
      obtain ⟨_, step, rfl⟩ := step
      rcases step_asked step with same | ⟨-, ⟨_, no, -⟩ | ⟨_, _, no⟩⟩
      · exact same.trans ih
      · exact absurd no List.not_mem_nil
      · cases no
    | address6 t asked own reports =>
      obtain ⟨_, step, rfl⟩ := step
      rcases step_asked step with same | ⟨-, ⟨_, no, -⟩ | ⟨_, _, no⟩⟩
      · exact same.trans ih
      · exact absurd no List.not_mem_nil
      · cases no
    | broadcasts all => cases step; simp [noBroadcast, ih]
    | station new => cases step; exact ih
    | neighbour address mac => cases step; exact ih
    | dropped address => obtain ⟨-, rfl⟩ := step; exact ih

/-- A network that was made has a place for a neighbour. -/
theorem MadeAsAsked.has_places {p : StackGlue.Poll.PublicProfile} {state : p.State} {o : Offsets}
    {start : StackGlue.Poll.PublicNetStart p state} {s : Settings} (made : MadeAsAsked o start s) : 0 < s.neighbours :=
  made.neighbours ▸ (StackGlue.Poll.interface_new_some start.ifaceNew).1.neighbours

theorem not_spaced {s : Settings} {r : Records} (places : 0 < s.neighbours) {now : Nat} {hop : List UInt8} (four : s.medium = .Ethernet → hop.length = 4)
    (none_ : ∀ x, Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) r.linkLog x → x.state.arp.asked = []) :
    ¬ NoRequestYet s r now hop := by
  rintro (⟨-, q, runs, -, some_⟩ | ⟨ether, _, -, ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩⟩)
  case inr.inl | inr.inr => exact absurd (four ether) (by simp)
  simp only [none_ q runs, List.filter_nil, List.map_nil, List.not_mem_nil, false_or, List.eraseDups_nil, List.length_nil] at some_
  omega

theorem bare_never_spaced {s : Settings} {r : Records} (medium : s.medium = .Ip) (bare : s.link.bareIp = true)
    (places : 0 < s.neighbours) {now : Nat} {hop : List UInt8} : ¬ NoRequestYet s r now hop :=
  not_spaced places (fun no => by rw [medium] at no; cases no) fun _ runs => asks_nothing runs (.inl bare)

/-! ## On an Ethernet device -/

/-- What a call tells changes nothing of what was sent. -/
theorem Tells.sent {o : Offsets} {s : Settings} {r more : Records} {g g' : Program} {step : Step}
    (tells : Tells o s r more g g' step) : g'.sent = g.sent := by
  obtain ⟨tcp, udp, own⟩ := tells
  generalize step.call = call at tcp udp own
  cases call
  case tcpAdd a | tcpListen _ _ a | tcpConnect _ _ _ a | tcpAbort _ a | tcpRelease _ a | tcpRemove _ a | tcpOptions _ _ a |
      tcpSend _ _ a | tcpRoom _ a | tcpWritten _ _ a | tcpShown _ _ a | tcpTaken _ _ a | tcpConsume _ _ a | tcpError _ a |
      tcpAbandoned _ a =>
    clear udp own
    rcases a with a | a <;> try cases a
    all_goals simp only [TellsTcp] at tcp; grind [Program.opened, Program.withoutTcp, Program.ending]
  case tcpAccept _ a _ =>
    clear udp own
    rcases a with (_ | _) | _ <;> simp only [TellsTcp] at tcp <;> grind [NextRow, Relisted, Program.opened]
  case tcpClose _ a => clear udp own; cases a <;> simp only [TellsTcp] at tcp <;> grind [Program.ending]
  case udpAdd a | udpBind _ _ a | udpClose _ a | udpOptions _ _ a | udpSend _ _ _ a | udpRoom _ _ _ a | udpWritten _ a |
      udpRoomGivenUp _ a | udpShown _ _ a | udpOptionsShown _ a | udpTaken _ _ a | udpError _ a |
      udpPermission _ _ a =>
    clear tcp own
    rcases a with a | a <;> try cases a
    all_goals simp only [TellsUdp] at udp; grind [Program.withoutUdp]
  all_goals exact congrArg Program.sent (own rfl)

/-- What Link made went out, and when the device refused nothing Link's record has no frame of its own as refused. -/
theorem Replay.linkMade {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r) :
    (∀ frame, .went frame ∈ framesPassed r.linkEvents → frame ∈ g.sent.map Prod.snd) ∧
      ((∀ step ∈ steps, step.refused = []) → ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ r.linkLog) := by
  induction replay with
  | nil => exact ⟨fun _ no => (nomatch no), fun _ _ _ no => (nomatch no)⟩
  | @next steps g r before step more told _ hold shown tells _ ih =>
    refine ⟨fun frame mem => ?_, fun none_ why dropped mem => ?_⟩
    · have mem : Passed.went frame ∈ framesPassed (r.linkEvents ++ more.linkEvents) := mem
      show frame ∈ (told.sent ++ step.wrote.map (step.now, ·)).map Prod.snd
      rw [tells.sent, List.map_append]
      unfold framesPassed at mem
      rw [List.filterMap_append] at mem
      refine List.mem_append.mpr ((List.mem_append.mp mem).imp (ih.1 frame) fun mem => ?_)
      have mem : Passed.went frame ∈ framesPassed more.linkEvents := mem
      rw [shown.frames] at mem
      simpa using mem
    · refine (List.mem_append.mp (show _ ∈ r.linkLog ++ more.linkLog from mem)).elim
        (ih.2 (fun step mem => none_ step (List.mem_append_left _ mem)) why dropped)
        (shown.refusedOwn (none_ step (List.mem_append_right _ (List.mem_singleton.mpr rfl))) why dropped)

/-- No ARP frame went out and the device refused nothing, so no IPv4 hop has to wait for its turn to be asked for. -/
theorem Replay.never_spaced {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r)
    (places : 0 < s.neighbours) (some_ : steps ≠ []) (none_ : ∀ step ∈ steps, step.refused = [])
    (noArp : ∀ sent ∈ g.sent, ¬ OfArp (sent.2.map _root_.Link.ofWire)) {now : Nat} {hop : List UInt8}
    (four : hop.length = 4) : ¬ NoRequestYet s r now hop := by
  refine not_spaced places (fun _ => four) fun _ runs => asks_nothing runs (.inr ⟨fun wire made arp => ?_, replay.linkMade.2 none_⟩)
  have kept : Machines.Calls.Kept (linkRules s) _root_.Link.Calls.linkReading r.linkLog r.linkEvents := by
    cases replay with
    | nil => exact (some_ rfl).elim
    | next _ _ _ _ _ hold => exact hold.crossed.lower.lower
  obtain ⟨out, down, is⟩ : ∃ out ∈ Machines.Calls.downs r.linkEvents, _root_.Link.Calls.linkReading.down out (.frame wire) := by
    obtain ⟨n, lt, at_⟩ := List.getElem_of_mem made
    have lt' : n < (Machines.Calls.downs r.linkEvents).length := kept.down.length_eq ▸ lt
    exact ⟨_, List.getElem_mem lt', at_ ▸ kept.down.get (i := n) lt' lt⟩
  cases out with
  | unit request body =>
    cases is
    obtain ⟨e, mem, at_⟩ := List.mem_filterMap.mp down
    have went : Passed.went body ∈ framesPassed r.linkEvents := by
      refine List.mem_filterMap.mpr ⟨e, mem, ?_⟩
      cases e <;> cases at_
      rfl
    obtain ⟨sent, mem, rfl⟩ := List.mem_map.mp (replay.linkMade.1 body went)
    exact noArp sent mem arp
  | request => cases is
  | refusal => exact is

end StackAccept
