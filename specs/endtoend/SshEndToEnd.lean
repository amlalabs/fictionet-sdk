import SshEndChecks
import SshEndCodec

/-! # SSH end to end

`Control.verified_control` is the closed control run, with no hypotheses.
`ssh_release` is the release guarantee for any driver that meets the named
contracts, and `ssh_end_to_end` specializes it to the control's
configuration, profile and schedule.

What is translated Rust and what is a spec model: the routed medium is the
translated network implementation (`NetRefines.translated`); the link,
IPv4 and TCP layers and the owned byte stream are their spec models, as in
the HTTP/1 and HTTP/2 controls; the SSH server is the engine spec's model
engine (`SshSpec`, through `ctl`), whose reader and writer are the example
adapter's; the agent's SSH client is written out by hand from the protocol
spec's functions. The translated SSH codec (`protocols/ssh`) is checked on
the run's octets in `SshEndCodec`. -/

namespace EndToEnd.SecureShell
open Http (Side)
open SshSpec SshSpec.Interface SshSpec.Satisfiable

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- The release statement. Executions are the driver's histories from setup,
including arbitrary agent ingress and finite prefixes. The existential is a
scheduled run of the same driver that shows the control. -/
def SshEndToEnd (executes : List Event → List Entry → Prop) (outside : Nat → Prop)
    (ipCfg : Side → IpSpec.Config) (iss : Side → TcpSpec.IssSource) (pr : Profile)
    (cfg : Config) : Prop :=
  (∀ offers : List (List Bytes), ∃ h log, executes h log ∧ project h ingressObs = offers) ∧
  (∀ h log, executes h log → Timely {} h ∧ (h.map Event.time).Pairwise (· ≤ ·) ∧
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) h) ∧ ServerRun pr cfg h ∧ StreamRun h ∧
    (∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory h))) ∧
    Coupled iss pr cfg h ∧ log = h.flatMap capture ∧
    (Attachment outside (edgeHistory h) → NoEgress (edgeHistory h))) ∧
  ∃ h log, executes h log ∧ Controls h ∧ log = h.flatMap capture

/-- Finite-prefix release. The scheduler binds the chosen history to a real
run; its control behavior is verified separately. -/
theorem ssh_release {σ : Type} {ipCfg : Side → IpSpec.Config} {iss : Side → TcpSpec.IssSource}
    {pr : Profile} {cfg : Config} {engine : Engine σ} {chosen : List Event}
    (d : Driver S) (outside : Nat → Prop)
    (layers : DriverLayers d ipCfg iss cfg engine) (engines : EngineContract pr cfg engine)
    (edge : CanCapture d) (clock : ClockContract d) (recorder : RecorderContract d)
    (wire : Wiring layers) (scheduled : RunsControl d chosen) (control : Controls chosen) :
    SshEndToEnd d.executes outside ipCfg iss pr cfg := by
  refine ⟨admits_ingress edge, ?_, ?_⟩
  · rintro h log ⟨last, run, rfl⟩
    obtain ⟨endpoints, server, stream, net⟩ := layers.paths engines run
    have timely : Timely {} h := clock.start ▸ clock.path run
    exact ⟨timely, timely.ordered.1, endpoints, server, stream, net, wire.coupled engines run,
      recorder.log run, no_egress net⟩
  · obtain ⟨s, run⟩ := scheduled
    exact ⟨chosen, d.persisted s, ⟨s, run, rfl⟩, control, recorder.log run⟩

/-- The release guarantee on the control's configuration, profile and
schedule. -/
theorem ssh_end_to_end {σ : Type} {engine : Engine σ} (d : Driver S) (outside : Nat → Prop)
    (layers : DriverLayers d Http.ipCfg Http.Transport.iss config engine)
    (engines : EngineContract Control.profile config engine) (edge : CanCapture d)
    (clock : ClockContract d) (recorder : RecorderContract d) (wire : Wiring layers)
    (scheduled : RunsControl d Control.history) :
    SshEndToEnd d.executes outside Http.ipCfg Http.Transport.iss Control.profile config :=
  ssh_release d outside layers engines edge clock recorder wire scheduled Control.controls

namespace Control
open Http.Transport

/-- The control engine meets SSH's engine contract under the control's
profile. -/
theorem ctl_contract : EngineContract profile config ctl := ⟨config_valid, ctl_obligations⟩

/-- The closed control. The SSH server is the control engine, which meets
SSH's engine contract (and so the crypto contract), and each of its calls
is a call of that engine. Every layer has its spec path on the one history,
the whole stack is coupled, the calls are timely and in order, the log is
exactly the captured entries, and the history shows the control's
exchanges. The agent read exactly a sender's octets for the server's
payloads under the exchange's keys, ending with DISCONNECT reason 2; its
Diffie-Hellman value is a client's and it accepts the server's reply. -/
theorem verified_control :
    expectedRun = some run ∧ EngineContract profile config ctl ∧
    (∀ id, Composition.Path (EngineCall ctl) (ctl.start config) (project history (sshObs id))
      (config, run.2.apps id)) ∧
    (∀ ep, EndpointRun ep (Http.ipCfg ep) (iss ep) history) ∧ ServerRun profile config history ∧
    StreamRun history ∧
    (∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory history))) ∧
    Coupled iss profile config history ∧ Timely {} history ∧ (history.map Event.time).Pairwise (· ≤ ·) ∧
    records = history.flatMap capture ∧ records.map recordSummary = expectedLog ∧ Controls history ∧
    (∀ id ∈ [0, 1], (run.2.agent id).got = Ssh.identLine config.identification ++
      encode (Ssh.epochAt toyPrims .s2c [kexOutput]) (serverPayloads id) ∧
      Ssh.SendDirectionOk Session.prims .s2c [kexOutput] Ssh.defaultPeerLimits (serverPayloads id)
        (encode (Ssh.epochAt toyPrims .s2c [kexOutput]) (serverPayloads id))) ∧
    Ssh.ClientDhOk Ssh.group14 clientSecret clientE ∧
    Ssh.ClientAcceptsReply Session.prims (fun _ => true) Ssh.group14 Runs.clientIdent
      config.identification (Ssh.encodeMsg (.kexinit Runs.clientKex))
      (Ssh.encodeMsg (.kexinit serverOffer)) (Ssh.nm "ssh-rsa") clientSecret clientE hostKey serverF
      (config.crypto.sign (Ssh.nm "ssh-rsa") hostKey exchangeH) ∧
    (∀ id ∈ [0, 1], (run.2.agent id).payloads = agentPayloads id) ∧
    Codec.writeIdent config.identification = .ok (some (Ssh.identLine config.identification)) ∧
    Codec.writeIdent Runs.clientIdent = .ok (some (Ssh.identLine Runs.clientIdent)) ∧
    Codec.readClientIdent Codec.firstFlight = .ok (some (Runs.clientIdent.proto,
      Runs.clientIdent.software, Codec.firstFlight.drop (Ssh.identLine Runs.clientIdent).length)) ∧
    Codec.readServerIdent Codec.serverFirst = .ok (some (0, config.identification.proto,
      config.identification.software,
      Codec.serverFirst.drop (Ssh.identLine config.identification).length)) ∧
    Codec.runPackets.length = 12 ∧
    Codec.runPackets.map (fun x => Codec.sealPacket x.1 x.2.1 x.2.2) =
      Codec.runPackets.map (fun x => .ok (some (Codec.adapterPacket x.1 x.2.1 x.2.2))) ∧
    Codec.runPackets.map (fun x => Codec.openPacket x.1 x.2.1 (Codec.adapterPacket x.1 x.2.1 x.2.2).1
        (Codec.adapterPacket x.1 x.2.1 x.2.2).2) =
      Codec.runPackets.map (fun x => .ok (some x.2.2)) :=
  ⟨run_eq, ctl_contract, run.2.engines, endpoints, server, streamPath, routed, Fifo.coupled, clocked,
    clocked.ordered.1, exact_log, recorder_order, controls,
    fun id listed => ⟨(agent_reads id listed).1, agent_direction id listed⟩, agent_dh,
    agent_accepts.1, agent_payloads, Codec.translated_ident_lines.1, Codec.translated_ident_lines.2,
    Codec.translated_ident_reads.1, Codec.translated_ident_reads.2, Codec.run_packets,
    Codec.translated_packets.1, Codec.translated_packets.2⟩

end Control

#print axioms Control.verified_control
#print axioms ssh_release
#print axioms ssh_end_to_end

end EndToEnd.SecureShell
