import StackProofs.Acceptance.NotAsked

/-! # An IPv4 hop that Link waits for was asked for in a frame that Link made

Link's rules count an ARP request as unanswered in the step that makes its frame, or in the step in which the device
refuses it for good. The stack never tells Link of such a refusal, so each request that is unanswered on Link's record has
its frame among those Link made (`unanswered_made`), and that frame asks for the hop (`RequestFor.asksFor`).

This is so of IPv4 alone. Over IPv6 a hop waits from the moment its entry is made, and its first solicitation may go up to a
second later.

`step_unanswered` takes a step of Link's rules apart as `step_asked` of `NotAsked` does. Lean makes the lemmas of a `match`
in the first module that asks for them, so this file imports `NotAsked` and both read the same ones. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAccept

/-- The octets are those of an Ethernet frame with an ARP request (RFC 826) for the IPv4 address `hop`. -/
def RequestFor (wire hop : _root_.Link.Bytes) : Prop :=
  (wire.drop 12).take 2 = [8, 6] ∧ (wire.drop 20).take 2 = [0, 1] ∧ (wire.drop 38).take 4 = hop

/-- The frame of a request has the hop after the 14 octets of the header, 8 of fixed fields and three addresses. -/
theorem request_octets {st : _root_.Link.Arp.Station} {type : Nat} {hop wire : _root_.Link.Bytes} {p : _root_.Link.Arp.Packet}
    {to_ : Option _root_.Link.Bytes} {r : _root_.Link.Eth.Request} (request : _root_.Link.Arp.IsRequest st type hop p)
    (well : _root_.Link.Arp.WellFormed p) (frame : _root_.Link.Arp.EthFrameFor st.hw p to_ r)
    (encodes : _root_.Link.Eth.Encodes r wire) (four : hop.length = 4) : RequestFor wire hop := by
  obtain ⟨mine, -, same, -, -, op, sha, spa, -, rfl⟩ := request
  obtain ⟨src, body, -, tag⟩ := frame
  obtain ⟨-, -, -, -, -, -, pad, -, rfl⟩ := encodes
  obtain ⟨tha, -⟩ := well
  have six : p.sha.length = 6 := by rw [sha, ← src]; simp
  have spa : p.spa.length = 4 := by rw [spa, ← same, four]
  have header : _root_.Link.Eth.header r = (r.dst.toList ++ r.src.toList) ++ [8, 6] := by
    unfold _root_.Link.Eth.header; rw [tag, body, List.append_nil]
    exact congrArg _ (show _root_.Link.u16 0x0806 = [8, 6] by decide)
  have ends : (r.dst.toList ++ r.src.toList).length = 12 := by simp
  rw [header, body]
  generalize r.dst.toList ++ r.src.toList = ends_ at ends
  simp [RequestFor, _root_.Link.Eth.Client.data, _root_.Link.Arp.bytes, _root_.Link.u16, _root_.Wire.beBytes,
    List.drop_append, List.take_append, ends, six, spa, tha, four, op, _root_.Link.Arp.opRequest]
  decide

/-- A request that counts for `hop` has no answer on the record. -/
theorem unanswered_of_tries {q : _root_.Link.Calls.State} {hop : List UInt8} (some_ : 0 < tries q hop) :
    ∃ at_, (hop, at_) ∈ q.arp.unanswered := by
  obtain ⟨⟨_, at_⟩, counted⟩ := List.exists_mem_of_length_pos some_
  obtain ⟨open_, is⟩ := List.mem_filter.mp counted
  obtain rfl := (of_decide_eq_true is).1
  exact ⟨at_, open_⟩

/-- What makes a request unanswered. -/
theorem step_unanswered {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (step : _root_.Link.Calls.Step c q e q') (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped)
    {row : _root_.Link.Bytes × Nat} (waits : row ∈ q'.arp.unanswered) (four : row.1.length = 4) :
    row ∈ q.arp.unanswered ∨
      c.bareIp = false ∧ ∃ wire, .frame wire ∈ (_root_.Link.Calls.rfc c).down e ∧ RequestFor wire row.1 := by
  cases e
  case station e =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨arp, m, own, -, rfl, -, sole⟩ := step
    cases e
    case request t target p r w =>
      obtain ⟨-, -, -, made, -, rfl⟩ := own
      refine (List.mem_append.mp waits).imp_right fun new => ?_
      obtain rfl := List.mem_singleton.mp new
      refine ⟨sole.1.resolve_left (by rintro ⟨⟩), w, List.mem_singleton.mpr rfl, ?_⟩
      rcases made with ⟨-, ⟨-, request, well⟩, frame, encodes⟩ | ⟨-, request, well, ⟨_, -, -, -, frame⟩, encodes⟩ <;>
        exact request_octets request well frame encodes four
    all_goals left; simp only [_root_.Link.Station.Step, _root_.Link.Station.State.unansweredAfter] at own; grind
  case evict claim _ =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, m, -, gone⟩ := step
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes, _root_.Link.Calls.State.at] at gone <;> grind
  case deviceRefusedOwn why dropped => exact absurd rfl (told why dropped)
  all_goals left; simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind

/-- Each unanswered request for an IPv4 hop has its frame among those Link made. -/
theorem unanswered_made {c : _root_.Link.Calls.Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) {row : _root_.Link.Bytes × Nat}
    (waits : row ∈ x.state.arp.unanswered) (four : row.1.length = 4) :
    c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown log ∧ RequestFor wire row.1 := by
  induction runs with
  | nil first => cases first; cases waits
  | @snoc log q q' e _ step ih =>
    have before (waits : row ∈ q.state.arp.unanswered) :
        c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown (log ++ [e]) ∧ RequestFor wire row.1 := by
      obtain ⟨ether, wire, made, asks⟩ := ih (fun why dropped mem => told why dropped (List.mem_append_left _ mem)) waits
      exact ⟨ether, wire, by unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; exact List.mem_append_left _ made, asks⟩
    cases e with
    | rule e =>
      obtain ⟨-, state, step, rfl⟩ := step
      rcases step_unanswered step (fun why dropped is => told why dropped (by simp [is])) waits four with
        old | ⟨ether, wire, made, asks⟩
      · exact before old
      · refine ⟨ether, wire, ?_, asks⟩
        unfold Machines.Rfc.madeDown
        rw [List.flatMap_append]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_singleton.mpr rfl, made⟩)
    | address4 asked =>
      obtain ⟨state, step, rfl⟩ := step
      exact (step_unanswered step nofun waits four).elim before fun ⟨_, _, no, _⟩ => nomatch no
    | address6 t asked own reports =>
      obtain ⟨state, step, rfl⟩ := step
      exact (step_unanswered step nofun waits four).elim before fun ⟨_, _, no, _⟩ => nomatch no
    | broadcasts all => cases step; exact before (List.mem_of_mem_filter waits)
    | station new => cases step; exact before waits
    | neighbour address mac => cases step; exact before (List.mem_of_mem_filter waits)
    | dropped address => obtain ⟨-, rfl⟩ := step; exact before waits

/-- The frame with these octets asks for the hop, as the whole-stack statement reads a frame. -/
theorem RequestFor.asksFor {frame : List U8} {hop : List UInt8} (asks : RequestFor (frame.map _root_.Link.ofWire) hop) :
    AsksFor .Ethernet frame hop := by
  obtain ⟨type, op, target⟩ := asks
  have two {at_ : Nat} {a b : UInt8} (is : ((frame.map _root_.Link.ofWire).drop at_).take 2 = [a, b]) :
      word frame at_ = a.toNat * 256 + b.toNat := by
    rw [← List.map_drop, ← List.map_take] at is
    have first := congrArg (·[0]?) is
    have second := congrArg (·[1]?) is
    simp [List.getElem?_drop] at first second
    obtain ⟨x, atX, rfl⟩ := first
    obtain ⟨y, atY, rfl⟩ := second
    simp [word, octet, atX, atY, _root_.Link.ofWire]
  refine ⟨rfl, .inl ⟨two type, two op, ?_⟩⟩
  rw [← target, ← List.map_drop, ← List.map_take]
  rfl

end StackAccept
