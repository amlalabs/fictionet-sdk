import LinkLayer.Top.Mtu.Ipv6Up
import Link.Facts.NoVlan
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Accept.CarriedRead

/-! # An IPv4 packet that Link handed up is in a frame that a program read

`packetIn` reads it there when Link carries what the settings say and the type of the frame is that of IPv4, right behind the
addresses (`Replay.packet_read`). In a frame with a priority tag it stands four octets later. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

noncomputable section

/-- Link is set up for what the device carries, and IP for no address by its routes. -/
structure PlainHost (s : Settings) : Prop where
  fits : s.link.bareIp = true ↔ s.medium = .Ip
  off : s.ip.any_ip = false

/-- No IP packet waits in Link to go up: it goes in the event of its frame. -/
private theorem no_ip_owed {c : _root_.Link.Calls.Config} {log : List LinkEvent} {q : LinkHost}
    (runs : Rfc.Runs (· = LinkHost.first c) (LinkStep c) log q) : ∀ u ∈ q.state.nd.owedUp, ∀ x, u ≠ .ip x := by
  induction runs with
  | nil start => rw [start]; exact fun _ => nofun
  | @snoc _ before _ e _ step ih =>
    have ruled {c e next} (step : _root_.Link.Calls.Step c before.state e next) : ∀ u ∈ next.nd.owedUp, ∀ x, u ≠ .ip x :=
      fun u owed => ((LinkMtu.step_keeps step).owed u owed).elim (ih u) (·.no_packet)
    cases e with
    | rule => obtain ⟨_, _, step, rfl⟩ := step; exact ruled step
    | address4 | address6 => obtain ⟨_, step, rfl⟩ := step; exact ruled step
    | dropped => obtain ⟨-, rfl⟩ := step; exact ih
    | _ => rw [step]; exact ih

/-- The type field of a frame says what it carries. -/
private theorem payload_of_type {bytes : List U8} {f : _root_.Link.Eth.Frame} {data : _root_.Link.Bytes}
    {cast : StackBoundary.LinkCast}
    {r : _root_.Link.Eth.Recognition} (type : word bytes 12 = 2048)
    (received : _root_.Link.Eth.Receives (bytes.map _root_.Link.ofWire) (.ok f))
    (up : _root_.Link.Eth.HandsUp r f (some (.ipv4 data cast))) : data = (bytes.drop 14).map _root_.Link.ofWire := by
  have octet_ (i : Nat) : _root_.Link.byteAt (bytes.map _root_.Link.ofWire) i = octet bytes i := by
    unfold _root_.Link.byteAt octet
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases bytes[i]? <;> rfl
  have typed : _root_.Link.be16At (bytes.map _root_.Link.ofWire) 12 = 2048 := by
    rw [_root_.Link.be16At, octet_, octet_]; exact type
  have long : 14 ≤ (bytes.map _root_.Link.ofWire).length := by
    obtain ⟨_, _, read | read⟩ := received <;> [unfold _root_.Link.Eth.decodeFor at read; skip] <;>
      unfold _root_.Link.Eth.decodeLeast at read <;> grind [_root_.Link.Eth.headerSize, _root_.Link.Eth.minFrameNoFcs]
  have carried := _root_.Link.Eth.carried_untagged long (typed ▸ by decide) (typed ▸ by decide)
  obtain ⟨_, received_, -, payload, -⟩ := _root_.Link.Eth.carried_iff.mp carried
  obtain rfl := received.ok_unique received_
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient at up
  simp only [payload, ← List.map_drop] at up
  grind

/-- **An IPv4 packet that Link handed up is in a frame that it was given.** -/
private theorem ipv4_up {s : Settings} {log : List LinkEvent} {events : List LinkEv} (plain : PlainHost s)
    (kept : Kept (linkRules s) _root_.Link.Calls.linkReading log events) {packet : Slice U8} {cast}
    (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ events) :
    ∃ frame, .came frame ∈ framesPassed events ∧ (typeIs s.medium frame 2048 → packet.val = packetIn s.medium frame) := by
  have took {raw} (there : _root_.Link.Calls.Below.frame raw ∈ log.flatMap (linkRules s).below) :
      ∃ frame, .came frame ∈ framesPassed events ∧ raw = frame.map _root_.Link.ofWire := by
    obtain ⟨_, came, _, is⟩ | ⟨_, no | no | no⟩ := mem_tookBelow (kept.below ▸ there)
    · obtain ⟨e, inside, same⟩ := List.mem_filterMap.mp came
      cases e <;> cases same <;> cases is <;> exact ⟨_, List.mem_filterMap.mpr ⟨_, inside, rfl⟩, rfl⟩
    all_goals cases no
  obtain ⟨u, made, is⟩ := LinkMtu.forall₂_mem_left kept.up (List.mem_filterMap.mpr ⟨_, up, rfl⟩)
  cases (show u = .ip (.ipv4 (packet.val.map _root_.Link.ofWire) _) from is)
  obtain ⟨e, logged, made⟩ := List.mem_flatMap.mp made
  obtain ⟨_, runs⟩ := kept.allowed
  obtain ⟨_, before, _, reached, step⟩ := LinkMtu.runs_mem runs logged
  cases e with
  | rule e =>
    obtain ⟨-, _, step, -⟩ := step
    cases e with
    | station e =>
      cases e with
      | ip wire f out =>
        obtain ⟨_, there, same⟩ := List.mem_map.mp made
        cases same
        cases Option.mem_toList.mp there
        obtain ⟨_, _, ⟨received, _, up, _⟩, _, _, _, medium, _⟩ := step
        have ethernet : s.medium = .Ethernet := by
          have := medium.resolve_left nofun
          cases is : s.medium with
          | Ethernet => rfl
          | Ip => exact absurd (plain.fits.mpr is) (by simpa [LinkHost.settings] using this)
        obtain ⟨frame, crossed, rfl⟩ := took (List.mem_flatMap_of_mem logged List.mem_cons_self)
        exact ⟨frame, crossed, fun type => List.map_injective_iff.mpr ofWire_injective
          (by rw [ethernet] at type ⊢; exact payload_of_type type received up)⟩
      | _ => cases made
    | bareIpIn wire out =>
      obtain ⟨_, there, same⟩ := List.mem_map.mp made
      cases same
      cases Option.mem_toList.mp there
      obtain ⟨bare, -, up⟩ := step
      have whole : packet.val.map _root_.Link.ofWire = wire := by grind
      obtain ⟨frame, crossed, rfl⟩ := took (List.mem_flatMap_of_mem logged List.mem_cons_self)
      exact ⟨frame, crossed, fun _ => by rw [plain.fits.mp bare]; exact List.map_injective_iff.mpr ofWire_injective whole⟩
    | up _ _ =>
      cases List.mem_singleton.mp made
      obtain ⟨_, _, owed, _⟩ := step
      exact absurd rfl (no_ip_owed reached _ (owed ▸ List.mem_append_right _ List.mem_cons_self) _)
    | _ => first | (cases made; done) | cases List.mem_singleton.mp made
  | _ => cases made

variable {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}

/-- Each frame that came is one that the program read. -/
theorem Replay.frame_read (replay : Replay o s steps g r) {frame : List U8} (came : .came frame ∈ framesPassed r.linkEvents) :
    ∃ step ∈ steps, frame ∈ step.read := by
  induction replay with
  | nil => cases came
  | @next steps _ r _ step more _ _ _ shown _ _ ih =>
    rw [show framesPassed (r.and more).linkEvents = framesPassed r.linkEvents ++ framesPassed more.linkEvents from
      List.filterMap_append, shown.frames] at came
    rcases List.mem_append.mp came with old | new
    · obtain ⟨step, inside, there⟩ := ih old
      exact ⟨step, List.mem_append_left _ inside, there⟩
    · refine ⟨step, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      rcases List.mem_append.mp new with read | wrote
      · obtain ⟨_, there, same⟩ := List.mem_map.mp read
        cases same
        exact (List.mem_filter.mp there).1
      · obtain ⟨_, -, no⟩ := List.mem_map.mp wrote; cases no

/-- **An IPv4 packet that Link handed up is in a frame that the program read.** -/
theorem Replay.packet_read (replay : Replay o s steps g r) (plain : PlainHost s) {packet : Slice U8} {cast}
    (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ r.linkEvents) :
    ∃ step ∈ steps, ∃ frame ∈ step.read, typeIs s.medium frame 2048 → packet.val = packetIn s.medium frame := by
  cases replay with
  | nil => cases up
  | next before step more told n hold shown tells does =>
    obtain ⟨frame, came, is⟩ := ipv4_up plain hold.crossed.lower.lower up
    obtain ⟨step, inside, there⟩ := (Replay.next before step more told n hold shown tells does).frame_read came
    exact ⟨step, inside, frame, there, is⟩

end

end StackAccept
