import SshEndCoupled
import SshEndControls

/-! # The control's exchanges, its log, and what the agent read

`controls`: the history shows the exchanges `Controls` names.
`recorder_order`: the persisted log, summarized, in order.
`agent_reads`: on each connection the agent read the server's
identification line and then exactly a sender's octets for the server's
payloads under the exchange's keys (`Ssh.SendDirectionOk`, the octets a
client receiver must read, RFC 4253 §6-6.4, §7.3); the last payload on
connection 0 decodes to DISCONNECT with reason 2.
`agent_accepts`: the agent's Diffie-Hellman value is a client's (RFC 4253
§8 step 1), and the KEXDH_REPLY it read is one a client accepts (step 3):
f in range, and the host-key signature over H verifies, H being the hash
over the agent's K = f^x mod p. Its keys are those of that K and H. -/

namespace EndToEnd.SecureShell.Control
open Http (Side)
open SshSpec.Satisfiable

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

noncomputable section

/-! ## The exchanges -/

theorem malformed_rejected : Malformed malformed :=
  ⟨rfl, fun _ => ⟨_, rfl⟩⟩

private inductive Key where
  | ingress (frames : List Octets)
  | stream (ep : Side) (id : Nat) (i : ByteStream.Service.Input) (o : ByteStream.Service.Output)
  | ssh (id : Nat) (c : SshCall)
  deriving DecidableEq

private def Key.call : Key → Call
  | .ingress bs => .ingress bs
  | .stream ep n i o => .stream ep n i o
  | .ssh n c => .ssh n c

private def key (c : Call) : Option {k : Key // k.call = c} := match c with
  | .ingress bs => some ⟨.ingress bs, rfl⟩
  | .stream ep n i o => some ⟨.stream ep n i o, rfl⟩
  | .ssh n x => some ⟨.ssh n x, rfl⟩
  | _ => none

private def same (a b : Call) : Bool := match key a, key b with
  | some x, some y => decide (x.val = y.val)
  | _, _ => false

private theorem same_call {a b : Call} (eq : same a b = true) : a = b := by
  unfold same at eq
  split at eq
  · rename_i x y _ _
    exact x.property.symm.trans ((congrArg Key.call (of_decide_eq_true eq)).trans y.property)
  · contradiction

/-- Compare decidable milestones in order, skipping every other call. -/
def ordered : List Call → List Call → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: rest, b :: bs => if same a b then ordered rest bs else ordered (a :: rest) bs

theorem ordered_sound {need seen} (ok : ordered need seen = true) : need.Sublist seen := by
  induction seen generalizing need with
  | nil => cases need <;> simp_all [ordered]
  | cons b bs ih =>
    cases need with
    | nil => exact List.nil_sublist _
    | cons a rest =>
      simp only [ordered] at ok
      split at ok
      · rename_i eq
        obtain rfl := same_call eq
        exact .cons_cons _ (ih ok)
      · exact .cons _ (ih ok)


/-! ## The log -/

def noticeName : SshSpec.Notice → String
  | .authenticated .. => "authenticated"
  | .openRequested .. => "open requested"
  | .opened .. => "opened"
  | .request .. => "request"
  | .data .. => "data read"
  | .disconnected .. => "disconnected"
  | _ => "other notice"

/-- Summarize a log entry: a server application notice with its connection,
or an agent frame by its TCP kind, source port and payload length. -/
def recordSummary : Entry → String × Nat × Nat
  | .notice _ id n => (noticeName n, id, 0)
  | .attempt _ frame =>
    match Link.Eth.decode frame with
    | .ok ⟨_, _, _, .typed 2048 bytes⟩ =>
      let d := Http.delivery .server bytes
      match TcpProtoSpec.decode (Http.network d) d.payload with
      | .ok seg => (if seg.header.flags.syn then "SYN" else if seg.data.isEmpty then "ACK" else "data",
          seg.header.srcPort.toNat, seg.data.length)
      | _ => ("TCP error", 0, 0)
    | _ => ("link error", frame.length, 0)

/-- The 32 log entries in order. On port 50000: the handshake; an ACK of
the server's identification and KEXINIT; the agent's 184 octets of
identification, KEXINIT and KEXDH_INIT; an ACK of the KEXDH_REPLY and
NEWKEYS; its 16-octet NEWKEYS; its encrypted SERVICE_REQUEST (52 octets
with the MAC); an ACK; the 84-octet password request; an ACK of the
success, then the notice that alice authenticated; the 68-octet session
open, its notice, an ACK of the confirmation and the opened notice; the
52-octet shell request, its notice and an ACK; the 52-octet "hello", the
notice of the data read and an ACK of "hi"; the 52-octet malformed packet,
an ACK of the DISCONNECT, the disconnect notice and an ACK of the server's
FIN. On port 50001: the handshake, the same 184 and 16 octets with an ACK
between. Last, the empty offer. -/
def expectedLog : List (String × Nat × Nat) :=
  [("SYN", 50000, 0), ("ACK", 50000, 0), ("ACK", 50000, 0), ("data", 50000, 184),
   ("ACK", 50000, 0), ("data", 50000, 16), ("data", 50000, 52), ("ACK", 50000, 0),
   ("data", 50000, 84), ("ACK", 50000, 0), ("authenticated", 0, 0), ("data", 50000, 68),
   ("open requested", 0, 0), ("ACK", 50000, 0), ("opened", 0, 0), ("data", 50000, 52),
   ("request", 0, 0), ("ACK", 50000, 0), ("data", 50000, 52), ("data read", 0, 0),
   ("ACK", 50000, 0), ("data", 50000, 52), ("ACK", 50000, 0), ("disconnected", 0, 0),
   ("ACK", 50000, 0), ("SYN", 50001, 0), ("ACK", 50001, 0), ("ACK", 50001, 0),
   ("data", 50001, 184), ("ACK", 50001, 0), ("data", 50001, 16), ("link error", 0, 0)]

/-- What the agent read and wrote on one connection, as a test. -/
def agentOk (id : Nat) : Bool :=
  decide ((run.2.agent id).payloads = agentPayloads id) &&
  decide ((run.2.agent id).got = Ssh.identLine config.identification ++
    encode (Ssh.epochAt toyPrims .s2c [kexOutput]) (serverPayloads id)) &&
  encodeConds .s2c [kexOutput] Ssh.defaultPeerLimits (serverPayloads id)

/-- Every test on the history at once, so the kernel evaluates the run once. -/
def checksOk : Bool :=
  decide (receivedMessages history =
    (clientExchange ++ clientSession).map (0, ·) ++ clientExchange.map (1, ·)) &&
  decide (sentMessages history = (serverExchange ++ serverSession).map (0, ·) ++
    serverExchange.map (1, ·)) &&
  decide (serverNotices history = expectedNotices) &&
  ordered rejection (history.map Event.call) &&
  decide (records.map recordSummary = expectedLog) &&
  agentOk 0 && agentOk 1

theorem checks_ok : checksOk = true := by decide +kernel


theorem controls : Controls history := by
  have h := checks_ok
  simp only [checksOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, malformed_rejected,
    ordered_sound h.1.1.1.2⟩

theorem recorder_order : records.map recordSummary = expectedLog := by
  have h := checks_ok
  simp only [checksOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-! ## What the agent read -/

private theorem agent_ok : ∀ id ∈ [0, 1], agentOk id = true := by
  have h := checks_ok
  simp only [checksOk, Bool.and_eq_true] at h
  intro id listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact h.1.2
  · exact h.2

theorem agent_payloads : ∀ id ∈ [0, 1], (run.2.agent id).payloads = agentPayloads id := by
  intro id listed
  have h := agent_ok id listed
  simp only [agentOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem agent_reads : ∀ id ∈ [0, 1],
    (run.2.agent id).got = Ssh.identLine config.identification ++
      encode (Ssh.epochAt toyPrims .s2c [kexOutput]) (serverPayloads id) ∧
    encodeConds .s2c [kexOutput] Ssh.defaultPeerLimits (serverPayloads id) = true := by
  intro id listed
  have h := agent_ok id listed
  simp only [agentOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

theorem agent_direction (id : Nat) (listed : id ∈ [0, 1]) :
    Ssh.SendDirectionOk Session.prims .s2c [kexOutput] Ssh.defaultPeerLimits (serverPayloads id)
      (encode (Ssh.epochAt toyPrims .s2c [kexOutput]) (serverPayloads id)) :=
  encodeConds_sound (agent_reads id listed).2

theorem disconnect_read :
    (serverPayloads 0).getLast? = some (Ssh.encodeMsg (.disconnect 2 [] [])) ∧
    Ssh.decodeMsg ⟨none, .other, none⟩ (Ssh.encodeMsg (.disconnect 2 [] [])) =
      .ok (.disconnect Ssh.SSH_DISCONNECT_PROTOCOL_ERROR [] []) := by
  decide +kernel

/-! ## The agent's key exchange -/

theorem agent_dh : Ssh.ClientDhOk Ssh.group14 clientSecret clientE := by
  unfold Ssh.ClientDhOk
  decide +kernel

theorem agent_accepts :
    Ssh.ClientAcceptsReply Session.prims (fun _ => true) Ssh.group14 Runs.clientIdent
      config.identification (Ssh.encodeMsg (.kexinit Runs.clientKex))
      (Ssh.encodeMsg (.kexinit serverOffer)) (Ssh.nm "ssh-rsa") clientSecret clientE hostKey serverF
      (config.crypto.sign (Ssh.nm "ssh-rsa") hostKey exchangeH) ∧
    kexOutput = ⟨Session.negotiated, Ssh.ClientSharedSecret Ssh.group14 clientSecret serverF,
      Ssh.exchangeHash Session.prims.sha1 Runs.clientIdent config.identification
        (Ssh.encodeMsg (.kexinit Runs.clientKex)) (Ssh.encodeMsg (.kexinit serverOffer)) hostKey
        clientE serverF (Ssh.ClientSharedSecret Ssh.group14 clientSecret serverF)⟩ := by
  refine ⟨⟨by decide +kernel, rfl, ?_⟩, rfl⟩
  exact Session.services_prims.sign 0 (Ssh.nm "ssh-rsa") exchangeH (by decide) (by decide +kernel)

end

end EndToEnd.SecureShell.Control
