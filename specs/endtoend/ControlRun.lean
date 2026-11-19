import Reply
import Recorder

namespace EndToEnd.Control
open Ingress DnsEngine.Satisfiable

inductive Turn where | first | malformed | repeatQuery

def sample : Turn → Sample
  | .malformed => .malformed
  | _ => .query

def bytes : Turn → Bytes
  | .malformed => formErrBytes
  | _ => wwwAnswerBytes

def id : Turn → UInt8
  | .first => 1
  | .malformed => 2
  | .repeatQuery => 3

/-- The network occurrence number of the turn's query; its reply is the next. -/
def ordinal : Turn → Nat
  | .first => 0
  | .malformed => 2
  | .repeatQuery => 4

def output : Turn → DnsEngine.Output
  | .malformed => formErrOut
  | _ => serverResponse

def req (t : Turn) := Reply.requestFor (bytes t)
def packet (t : Turn) := Reply.packetFor (bytes t) (id t)
def transmitted (t : Turn) : IpSpec.Frame := ⟨peer.addr, packet t⟩
def received (s : IpSpec.Machine) (t : Turn) := s.deliver (delivery (sample t))
/-- The turn's delivery is released from the position `deliver` appended it at. -/
def released (s : IpSpec.Machine) (t : Turn) := (received s t).forgetDelivery s.delivered.length

def finish (s : IpSpec.Machine) (t : Turn) : IpSpec.Machine :=
  let r := released s t
  { r with transmitted := r.transmitted ++ [transmitted t],
           recent := IpSpec.remember ipConfig r (req t) (packet t),
           sent := r.record ipConfig false [packet t] }

def before : Turn → IpSpec.Machine
  | .first => IpSpec.RfcExamples.start
  | .malformed => finish IpSpec.RfcExamples.start .first
  | .repeatQuery => finish (finish IpSpec.RfcExamples.start .first) .malformed

theorem receive_step (t : Turn) :
    IpSpec.Transition ipConfig (before t) (.packet4 (wire (sample t)) .unicast) (received (before t) t) :=
  ip_receive _ (by cases t <;> rfl) (by cases t <;> rfl) _

theorem release_step (t : Turn) : IpSpec.Transition ipConfig (received (before t) t)
    (.releaseDelivery (delivery (sample t))) (released (before t) t) :=
  .releaseDelivery _ _ _ (by simp [received, IpSpec.Machine.deliver])

private theorem options (t : Turn) : IpSpec.SendOptions4 (released (before t) t) (req t) := by
  have empty : IpSpec.wireOptions4 (released (before t) t) (req t) = [] := by cases t <;> rfl
  refine ⟨by rw [empty]; cases t <;> rfl, ?_, ?_⟩
  · intro e
    rw [empty]
    simp [FictionetSpec.Ip.Ipv4OptionsError, FictionetSpec.Ip.frameIpv4Options]
  · intro o member
    simp [empty, FictionetSpec.Ip.frameIpv4Options] at member

set_option maxRecDepth 8192 in
theorem send_step (t : Turn) : IpSpec.Transition ipConfig (released (before t) t)
    (.send (req t)) (finish (before t) t) := by
  apply IpSpec.Transition.send4 _ _ (packet t) peer.addr _
  · unfold IpSpec.Sendable4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, options t, ?_, ?_, ?_, ?_, .inl ?_⟩
    all_goals cases t <;> first | rfl | decide +kernel
  · unfold IpSpec.Emits4 FictionetSpec.Ip.ChecksumVerifies
    cases t <;> decide +kernel
  · right
    intro e he
    cases t with
    | first => cases he
    | malformed =>
      change e ∈ [_] at he
      obtain rfl := List.mem_singleton.mp he
      decide +kernel
    | repeatQuery =>
      change e ∈ [_, _] at he
      rcases List.mem_cons.mp he with rfl | he
      · decide +kernel
      · obtain rfl := List.mem_singleton.mp he
        decide +kernel
  · exact .direct (by cases t <;> rfl)

def admitted : NetworkSpec.VisibleStep := ⟨true, [], [], some 0⟩

def networkLeg (port peer ordinal : Nat) (p : Bytes) : List NetworkSpec.VisibleEntry :=
  [⟨.step 0 port [p], .stepped admitted⟩, ⟨.next peer, .pulled (some ⟨port, ordinal, p⟩)⟩]

def cycle (t : Turn) : List Call :=
  let k := sample t
  let body := bytes t
  [.ingress [wire k]] ++ (networkLeg 0 1 (ordinal t) (wire k)).map Call.network ++
  [.ip (.packet4 (wire k) .unicast) [.deliver (delivery k)] [],
   .udp (incoming k) (.stepped true),
   .udp .drainIp (.ip (some .release)),
   .ip (.releaseDelivery (delivery k)) [] [],
   .udp (.drainUser socket) (.delivery socket (some (.datagram (receipt k)))),
   .dns (input k) none] ++
  (match t with | .malformed => [] | _ => [Call.dns (.tick 0) none]) ++
  [.dns .drain (some (output t)), .dnsWrite (output t) (some (serverRoute, body)),
   .udp (.userStep (some (.send (Reply.commandFor body)))) (.stepped true),
   .udp .drainIp (.ip (some (.send (UdpSpec.outgoing (Reply.commandFor body) serverAddress)))),
   .udp .drainAnswer (.answer (some (.sent (.ok serverAddress)))),
   .ip (.send (req t)) [] [transmitted t]] ++
  (networkLeg 1 0 (ordinal t + 1) (packet t)).map Call.network

def schedule : List Call :=
  [.dns (.replaceZones [zone]) none, .udp listen (.stepped true), .udp .drainAnswer boundAnswer] ++
    cycle .first ++ cycle .malformed ++ cycle .repeatQuery

def calls := schedule.map (TimedCall.mk 0)

/-- Expected recorder output, independently written in occurrence order. -/
def records : List Record :=
  [.attempt 0 queryPacket, .query 0 listener peer wwwQuery, .attempt 0 badPacket,
   .attempt 0 queryPacket, .query 0 listener peer wwwQuery]

def history : History := ⟨calls, records⟩

theorem exact_log : records = calls.flatMap capture := rfl

/- The routed medium is constructed once, then processes all six datagrams. -/
set_option maxRecDepth 8192 in
theorem network_execution :
    ∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls history) := by
  let actions := (networkCalls history).map NetworkSpec.VisibleEntry.action
  have fits : ∀ t p bs, NetworkSpec.Action.step t p bs ∈ actions →
      t < NetworkSpec.Limit ∧ ∀ b ∈ bs, b.length < 2^32 := by
    intro t p bs h
    change _ ∈ [_,_,_,_,_,_,_,_,_,_,_,_] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;>
      exact ⟨by decide, fun b mem => by obtain rfl := List.mem_singleton.mp mem; decide +kernel⟩
  have eq : (evaluateCalls (NetworkSpec.initial medium) actions).map NetworkSpec.Entry.erase =
      networkCalls history := by decide +kernel
  exact eq ▸ translated_calls actions fits

theorem ip_execution : IpCalls IpSpec.RfcExamples.start (ipCalls history)
    (finish (before .repeatQuery) .repeatQuery) := by
  exact .cons (receive_step .first) (.cons (release_step .first) (.cons (send_step .first)
    (.cons (receive_step .malformed) (.cons (release_step .malformed) (.cons (send_step .malformed)
    (.cons (receive_step .repeatQuery) (.cons (release_step .repeatQuery)
    (.cons (send_step .repeatQuery) (.nil _)))))))))

theorem writer (t : Turn) : Reply.host.write (output t) = some (serverRoute, bytes t) := by
  classical
  cases t with
  | first | repeatQuery => exact Reply.dns_writes.2.1
  | malformed =>
    have ne : formErrOut ≠ serverResponse := by intro eq; cases eq
    simp [Reply.host, output, bytes, ne]

#print axioms network_execution
#print axioms ip_execution
end EndToEnd.Control
