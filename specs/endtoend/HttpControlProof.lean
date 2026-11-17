import HttpJoined
import HttpControlCodec
import HttpRelease

namespace EndToEnd.Http.Control
open Transport

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev decoder := Codec.config

theorem coupled : Coupled iss decoder (fun _ => HttpSpec.Interface.demoCfg)
    (fun _ => HttpSpec.Interface.demoFacts) history := by
  apply control_join _ Codec.socket_paths
  intro ep
  cases ep with
  | agent => exact Http1Spec.Ref.ref_codec _ _ Http1Spec.Ref.clientConfig_ok
  | server => exact Http1Spec.Ref.ref_codec _ _ Http1Spec.Ref.serverConfig_ok

private instance (p : Bytes) : Decidable (IpSpec.WellFormed4 p) := by
  unfold IpSpec.WellFormed4 FictionetSpec.Ip.ChecksumVerifies
  infer_instance

/-- Turn a recorded flight into an RFC witness only when all of its layers
agree on the bytes and the socket pair. -/
def leg? (src dst : UInt32) (sp dp : UInt16) (ep : Side) (id : Nat) (f : SentFrame) :
    Option (Leg src dst sp dp) :=
  match decoded : Link.Eth.decode f.frame with
  | .error _ => none
  | .ok eth =>
    let p := f.packet
    let d := delivery ep p
    let i := incoming d f.segment
    if valid : eth.payload = .typed Link.Eth.etherTypeIPv4 p ∧
        (IpSpec.WellFormed4 p ∧ FictionetSpec.Ip.v4Protocol p = 6 ∧
          FictionetSpec.Ip.v4FragmentOffset p = 0 ∧ FictionetSpec.Ip.v4MF p = false) ∧
        (i.source = .v4 src ∧ i.destination = .v4 dst ∧
          IpSpec.source4 p = TcpProtoSpec.beBytes 4 src.toNat ∧ IpSpec.destination4 p = TcpProtoSpec.beBytes 4 dst.toNat ∧
          i.arrival.segment.header.srcPort = sp ∧ i.arrival.segment.header.dstPort = dp) ∧
        (d.protocol = 6 ∧ d.payload = IpSpec.payload4 p ∧ d.source = TcpProtoSpec.beBytes 4 src.toNat ∧
          d.destination = TcpProtoSpec.beBytes 4 dst.toNat) ∧
        TcpProtoSpec.decode (.ipv4 src.toBitVec dst.toBitVec) d.payload = .ok i.arrival.segment.toProto then
      some ⟨f.frame, eth, p, d, i, {}, id, i.arrival.segment.data.length, f.ordinal, ⟨decoded,valid.1⟩,
        valid.2.1, valid.2.2.1, valid.2.2.2.1, valid.2.2.2.2⟩
    else none

def trip? (port : UInt16) (id : Nat) (r : ExchangeWire) : Option (RoundTrip port) := do
  let q ← leg? 0xc0000207 0xc0000235 port 80 .server id r.request.flight
  let a ← leg? 0xc0000235 0xc0000207 80 port .agent id r.reply.flight
  return ⟨q,a⟩

def firstTrip := (trip? 50000 0 run.1.1).get (by decide +kernel)
def errorTrip := (trip? 50000 0 run.1.2.1).get (by decide +kernel)
def repeatTrip := (trip? 50001 1 run.1.2.2).get (by decide +kernel)

theorem controls : Controls decoder history := by
  refine ⟨firstTrip,errorTrip,repeatTrip,HttpSpec.Interface.getReq,okHead,HttpSpec.Interface.r400,
    ?_,?_,?_,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold RoundTrip.onConnection
    decide +kernel
  · unfold RoundTrip.onConnection
    decide +kernel
  · unfold RoundTrip.onConnection
    decide +kernel
  · rw [show firstTrip.query.data = getBytes from by decide +kernel]
    exact get_head
  · rw [show firstTrip.reply.data = okBytes from by decide +kernel]
    exact ok_head
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply orderedMilestones_sound
    decide +kernel

deriving instance DecidableEq for Entry

theorem exact_log : records = history.flatMap capture := by decide +kernel

private instance (v : ClockView) (e : Event) : Decidable (v.permits e) := by
  unfold ClockView.permits
  split <;> infer_instance

private def checkTime (v : ClockView) : List Event → Bool
  | [] => true
  | e :: rest => decide (v.permits e) && checkTime (v.after e) rest

private theorem checkTime_sound {h : List Event} {v : ClockView} (ok : checkTime v h = true) : Timely v h := by
  induction h generalizing v with
  | nil => trivial
  | cons e rest ih =>
    have both := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true both.1, ih both.2⟩

theorem clocked : Timely {} history := checkTime_sound (by decide +kernel)

def connectionFlags : Call → Option (Side × UInt16 × UInt16 × Bool × Bool × Bool)
  | .tcp ep (.receive i _) =>
    let h := i.arrival.segment.header
    if h.flags.syn || h.flags.fin then some (ep,h.srcPort,h.dstPort,h.flags.syn,h.flags.ack,h.flags.fin)
    else none
  | _ => none

/-- A FIN for the original socket precedes the second active open. -/
theorem opens_and_fin : project history connectionFlags =
    [(.server,50000,80,true,false,false),(.agent,80,50000,true,true,false),
     (.agent,80,50000,false,true,true),
     (.server,50001,80,true,false,false),(.agent,80,50001,true,true,false)] := by decide +kernel

/-- All events are from a single finite loss-free schedule at time zero.
The recorded sink is retained separately from the list of calls. -/
theorem verified_control :
    evaluate = Aeneas.Std.Result.ok (some run) ∧
    observePeers = Aeneas.Std.Result.ok (some (Engine.expected 0, Engine.expectedError, Engine.expected 0)) ∧
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) HttpSpec.Interface.demoCfg HttpSpec.Interface.demoFacts history) ∧
    StreamRun history ∧ (∃ m, NetworkSpec.Execution NetRefines.translated medium m
      (networkCalls (edgeHistory history))) ∧
    Coupled iss decoder (fun _ => HttpSpec.Interface.demoCfg) (fun _ => HttpSpec.Interface.demoFacts) history ∧
    Timely {} history ∧ (history.map Event.time).Pairwise (· ≤ ·) ∧ records = history.flatMap capture ∧ Controls decoder history :=
  ⟨translated_run, observed_peers, endpoints, streamPath, routed, coupled, clocked, clocked.ordered.1, exact_log, controls⟩

#print axioms verified_control
end EndToEnd.Http.Control
