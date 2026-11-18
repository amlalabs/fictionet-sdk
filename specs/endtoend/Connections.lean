import World

namespace EndToEnd.Connections

open DnsEngine DnsEngine.Interface DnsEngine.Satisfiable

/-- Each direction has independent FIFO storage. Delivery contexts survive
conversion until UDP has consumed the datagram and IP releases the original. -/
inductive Channel where
  | agentWire | serverWire | networkToIp | ipToUdp | context | consumedDatagram
  | udpToDns | writer | dnsToUdp | udpToIp | unreachable
  deriving DecidableEq

inductive Value where
  | wire (bytes : Bytes)
  | delivery (d : StackBoundary.IpDelivery)
  | datagram (p : UdpSpec.Datagram)
  | input (i : Input)
  | output (o : Output)
  | command (c : UdpSpec.Send)
  | send (s : IpSpec.Send)

abbrev Queues := Channel → List Value
def empty : Queues := fun _ => []

inductive Move where
  | give (ch : Channel) (values : List Value)
  | offer (ch : Channel) (values refused : List Value)
  | check (fact : Prop)

def takeOne (ch : Channel) (item : Value) := Move.offer ch [item] []

def accepted (offer refused : List Value) := offer.take (offer.length - refused.length)

def next (q : Queues) : Move → Queues
  | .give ch xs => Function.update q ch (q ch ++ xs)
  | .offer ch xs refused => Function.update q ch (refused ++ (q ch).drop xs.length)
  | .check _ => q

def Local (q : Queues) : Move → Prop
  | .give _ _ => True
  | .check fact => fact
  | .offer ch xs refused =>
    xs = accepted xs refused ++ refused ∧ q ch = xs ++ (q ch).drop xs.length

def Check : Queues → List Move → Prop
  | _, [] => True
  | q, m :: more => Local q m ∧ Check (next q m) more

def finish (q : Queues) (ms : List Move) := ms.foldl next q

theorem check_append (q : Queues) (a b : List Move) :
    Check q (a ++ b) ↔ Check q a ∧ Check (finish q a) b := by
  induction a generalizing q with
  | nil => simp [Check, finish]
  | cons m rest ih =>
    change (Local q m ∧ Check (next q m) (rest ++ b)) ↔
      (Local q m ∧ Check (next q m) rest) ∧ Check (finish (next q m) rest) b
    rw [ih, and_assoc]

def gives (ch : Channel) : Move → List Value
  | .give source xs => if source = ch then xs else []
  | _ => []

def takes (ch : Channel) : Move → List Value
  | .offer source xs refused => if source = ch then accepted xs refused else []
  | _ => []

theorem balance {q : Queues} {ms : List Move} (checked : Check q ms) (ch : Channel) :
    ms.flatMap (takes ch) ++ finish q ms ch = q ch ++ ms.flatMap (gives ch) := by
  induction ms generalizing q with
  | nil => simp [finish]
  | cons m rest ih =>
    obtain ⟨first, tail⟩ := checked
    have h := ih tail
    have one : takes ch m ++ next q m ch = q ch ++ gives ch m := by
      cases m with
      | give k xs => by_cases eq : k = ch <;> simp [takes, gives, next, Function.update, eq, Ne.symm]
      | check _ => simp [takes, gives, next]
      | offer k xs refused =>
        by_cases eq : k = ch
        · subst k
          obtain ⟨split, buffered⟩ := first
          simp only [takes, gives, next, ite_true, Function.update_self, List.append_nil]
          rw [← List.append_assoc, ← split, ← buffered]
        · simp [takes, gives, next, Function.update, eq, Ne.symm]
    simpa only [List.flatMap_cons, finish, List.foldl_cons, List.append_assoc] using
      calc
        takes ch m ++ (rest.flatMap (takes ch) ++ finish (next q m) rest ch) =
            takes ch m ++ (next q m ch ++ rest.flatMap (gives ch)) := by rw [h]
        _ = q ch ++ (gives ch m ++ rest.flatMap (gives ch)) := by
          rw [← List.append_assoc, one, List.append_assoc]

abbrev Writer := Output → Option (Route × Bytes)

def offerWire (ch : Channel) (bs refused : List Bytes) : Move :=
  .offer ch (bs.map .wire) (refused.map .wire)

def network (e : NetworkSpec.VisibleEntry) : List Move :=
  match e.action, e.output with
  | .step _ 0 bs, .stepped r => [offerWire .agentWire bs r.refused]
  | .step _ 1 bs, .stepped r => [offerWire .serverWire bs r.refused]
  | .next 1, .pulled p => [.give .networkToIp (p.toList.map (fun d => .wire d.bytes))]
  | .step _ _ bs, .stepped _ => [.check (bs = [])]
  | .next _, .pulled _ => []
  | _, _ => [.check False]

def toUdp (o : IpSpec.Output) : List Move :=
  match o with
  | .deliver d =>
    match UdpIpBoundary.receive ipConfig d with
    | .ok (p, ctx) => [.check (ctx = d), .give .ipToUdp [.datagram p], .give .context [.delivery ctx]]
    | .error _ => [.check False]
  -- These outputs require a transport callback or a change to the fixed host
  -- view. Accepting them here would lose the refusal or notification.
  | .transportError _ | .refused _ | .pathMtuChanged .. | .pathMtuProbeDue .. | .routeChanged .. =>
    [.check False]
  | _ => []

def release (d : IpSpec.Delivery) : List Move :=
  match UdpIpBoundary.receive ipConfig d with
  | .ok (p, _) => [takeOne .context (.delivery d), takeOne .consumedDatagram (.datagram p)]
  | .error _ => [.check False]

def unreachable (original : Option IpSpec.Delivery) (packet : Bytes) : List Move :=
  match original with
  | none => [.check False]
  | some d =>
    match UdpIpBoundary.receive ipConfig d with
    | .error _ => [.check False]
    | .ok (p, ctx) =>
      [.check (d.ipv6 = false ∧ d.invoking = IpSpec.datagram4 packet ∧ ctx = d),
        takeOne .context (.delivery d), takeOne .consumedDatagram (.datagram p),
        takeOne .unreachable (.datagram p)]

def ip (original : Option IpSpec.Delivery) (a : IpSpec.Message) (os : List IpSpec.Output)
    (fs : List IpSpec.Frame) : List Move :=
  (match a with
    | .packet4 b .unicast => [takeOne .networkToIp (.wire b)]
    | .send s => [takeOne .udpToIp (.send s)]
    | .releaseDelivery d => release d
    | .portUnreachable4 p .unicast => unreachable original p
    | .tick _ | .emitIcmp _ _ => []
    | _ => [.check False]) ++ os.flatMap toUdp ++ [.give .serverWire (fs.map (fun f => .wire f.bytes))]

noncomputable def udp (a : UdpSpec.Action) (o : UdpSpec.Observation) : List Move :=
  match a, o with
  | .ipStep (some (.datagram p)), .stepped true =>
    [takeOne .ipToUdp (.datagram p), .check (UdpSpec.FromIp [serverAddress] p),
      .give .consumedDatagram [.datagram p]]
  | .ipStep none, .stepped false => []
  | .userStep (some (.send c)), .stepped took =>
    [.offer .dnsToUdp [.command c] (if took then [] else [.command c])]
  | .userStep (some (.bind a p)), _ => [.check (a = some serverAddress ∧ p = 53)]
  | .userStep (some _), _ => [.check False]
  | .drainUser b, .delivery b' d =>
    [.check (b = socket ∧ b' = b), .give .udpToDns
      ((d.bind (DnsLayers.fromUdp modelConfig modelHost)).toList.map .input)]
  | .drainIp, .ip (some (.send out)) =>
    match UdpIpBoundary.send out with
    | .ok s => [.give .udpToIp [.send s]]
    | .error _ => [.check False]
  | .drainIp, .ip (some (.portUnreachable original)) => [.give .unreachable [.datagram original]]
  | .ipStep (some _), _ => [.check False]
  | .setHost w, _ => [.check (w = ⟨[serverAddress], services⟩)]
  | _, _ => []

def dns (i : Input) (o : Option Output) : List Move :=
  (match i with
    | .message _ _ _ | .malformed _ _ => [takeOne .udpToDns (.input i)]
    | .replaceZones zs => [.check (zs = [zone])]
    | .tick _ | .drain => []
    | _ => [.check False]) ++
    (match o with
    | some x => if x.wire?.isSome then [.give .writer [.output x]] else []
    | none => [])

def write (writer : Writer) (o : Output) (w : Option (Route × Bytes)) : List Move :=
  [takeOne .writer (.output o), .check (writer o = w)] ++
  (match w with
  | none => []
  | some (_, b) =>
    match DnsLayers.destination o b with
    | some (.udp c) => [.give .dnsToUdp [.command c]]
    | _ => [.check False])

noncomputable def movesWith (original : Option IpSpec.Delivery) (writer : Writer) : Call → List Move
  | .ingress bs => [.give .agentWire (bs.map .wire)]
  | .network e => network e
  | .ip a os fs => ip original a os fs
  | .udp a o => udp a o
  | .dns i o => dns i o
  | .dnsWrite o w => write writer o w
  | .writeExternal _ _ => []

noncomputable abbrev moves := movesWith none

def WriterLaw (w : Writer) : Prop :=
  (∀ o v, w o = some v → Sends o v) ∧ (∀ o, (∃ b, Writes o b) → (w o).isSome)

noncomputable def historyMoves (w : Writer) (cs : List TimedCall) :=
  cs.flatMap fun e => moves w e.call

/-- A driver servicing Port Unreachable retains the identity of the IPv4
delivery used by that callback. The check ties its quote and datagram to
the original dispatch and to UDP's actual report. -/
abbrev WithContext := TimedCall × Option IpSpec.Delivery

noncomputable def annotatedMoves (w : Writer) (cs : List WithContext) :=
  cs.flatMap fun (e, original) => movesWith original w e.call

/-- Each return updates the previous residual queues. A local driver
simulation can supply one such certificate as it appends the call. -/
inductive Steps (w : Writer) : List WithContext → Queues → Prop where
  | start : Steps w [] empty
  | append {cs q} (e : TimedCall) (original : Option IpSpec.Delivery) :
      Steps w cs q → Check q (movesWith original w e.call) →
      Steps w (cs ++ [(e, original)]) (finish q (movesWith original w e.call))

theorem Steps.checked (hs : Steps w cs q) :
    Check empty (annotatedMoves w cs) ∧ finish empty (annotatedMoves w cs) = q := by
  induction hs with
  | start => exact ⟨trivial, rfl⟩
  | append e original _ localCheck ih =>
    simp only [annotatedMoves, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, check_append]
    refine ⟨⟨ih.1, ?_⟩, ?_⟩
    · exact ih.2.symm ▸ localCheck
    · unfold finish
      rw [List.foldl_append]
      change finish (finish empty (annotatedMoves _ _)) _ = _
      rw [ih.2]
      rfl

end EndToEnd.Connections

namespace EndToEnd
open Connections

/-- For every finite call prefix, each channel's consumed values followed by
its pending FIFO equal all values supplied on that channel so far. The local
offer checks also tie a refused suffix to the outstanding full offer. -/
def Connected (h : History) : Prop :=
  ∃ (w : Writer) (calls : List WithContext), WriterLaw w ∧ calls.map Prod.fst = h.calls ∧
    Check empty (annotatedMoves w calls) ∧
    ∀ pre post, calls = pre ++ post → ∀ ch,
      let ms := annotatedMoves w pre
      ms.flatMap (takes ch) ++ finish empty ms ch = ms.flatMap (gives ch)

theorem connected_of_local_checks (w : Writer) (law : WriterLaw w) (h : History)
    (calls : List WithContext) (visible : calls.map Prod.fst = h.calls)
    (checks : Check empty (annotatedMoves w calls)) : Connected h := by
  refine ⟨w, calls, law, visible, checks, ?_⟩
  intro pre post eq ch
  rw [eq] at checks
  have split : annotatedMoves w (pre ++ post) = annotatedMoves w pre ++ annotatedMoves w post :=
    List.flatMap_append
  rw [split] at checks
  exact balance ((check_append _ _ _).mp checks).1 ch

theorem connected_of_checks (w : Writer) (law : WriterLaw w) (h : History)
    (checks : Check empty (historyMoves w h.calls)) : Connected h := by
  apply connected_of_local_checks w law h (h.calls.map (fun e => (e, none)))
  · simp [List.map_map, Function.comp_def]
  · simpa only [annotatedMoves, List.flatMap_map, Function.comp_def, historyMoves, moves] using checks

#print axioms connected_of_checks
end EndToEnd
