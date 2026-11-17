import DhcpEngineSpec.ClientUniversal
import DhcpEngineSpec.ClientRunSemantics

/-! RFC 2131 sections 3.5, 4.3.2 and 4.4.1: the client's actual FIFO
preserves identity and the discovery parameter list across messages.
The transcript below is proof data, not additional engine storage. -/

namespace DhcpEngineSpec.ClientSession

def sentDiscovery (seen : Bool) : ClientOutput → Bool
  | .send packet => seen || packet.message.msgType == .discover
  | _ => seen

def seenAfter (seen : Bool) (outputs : List ClientOutput) : Bool :=
  outputs.foldl sentDiscovery seen

def SendRule (c : ClientConfig) (seen : Bool) (m : Message) : Prop :=
  m.clientId = c.clientId ∧
  (m.msgType = .discover ∨
    (seen = true ∧ (m.msgType = .request ∨ m.msgType = .inform)) → m.prl = c.prl)

def Transcript (c : ClientConfig) : Bool → List ClientOutput → Prop
  | _, [] => True
  | seen, .send packet :: rest =>
      SendRule c seen packet.message ∧ Transcript c (sentDiscovery seen (.send packet)) rest
  | seen, _ :: rest => Transcript c seen rest

def QueueInvariant (c : ClientConfig) (delivered : List ClientOutput) (s : ClientState) : Prop :=
  Transcript c false (delivered ++ s.outputs) ∧
    seenAfter false (delivered ++ s.outputs) = s.discoverSent

private theorem transcript_append (c : ClientConfig) (seen : Bool)
    (xs ys : List ClientOutput) :
    Transcript c seen (xs ++ ys) ↔
      Transcript c seen xs ∧ Transcript c (seenAfter seen xs) ys := by
  induction xs generalizing seen with
  | nil => simp [Transcript, seenAfter]
  | cons x xs ih =>
    cases x <;> simp [Transcript, seenAfter, sentDiscovery, ih, and_assoc]

private theorem seenAfter_append (seen : Bool) (xs ys : List ClientOutput) :
    seenAfter seen (xs ++ ys) = seenAfter (seenAfter seen xs) ys :=
  List.foldl_append

private theorem message_rule (c : ClientConfig) (s : ClientState) (kind : ClientSend) :
    SendRule c s.discoverSent (clientMessage c s kind) := by
  cases kind <;> simp [SendRule, clientMessage]
  case inform address => intro seen; simp [seen]

private theorem emits_discovery (c : ClientConfig) (s : ClientState) (kind : ClientSend) :
    sentDiscovery s.discoverSent (.send ⟨clientMessage c s kind, clientDestination c s kind⟩) =
      (s.discoverSent || kind == .discover) := by
  cases kind <;> rfl

private theorem emit_preserves (c : ClientConfig) (s : ClientState) (kind : ClientSend)
    (delivered : List ClientOutput) (valid : QueueInvariant c delivered s) :
    QueueInvariant c delivered (emitClient c s kind) := by
  rcases valid with ⟨transcript, seen⟩
  constructor
  · simp only [emitClient, ← List.append_assoc]
    apply (transcript_append c false _ _).mpr
    refine ⟨transcript, ?_⟩
    simpa [seen, Transcript] using message_rule c s kind
  · simp only [emitClient, ← List.append_assoc, seenAfter_append, seen]
    exact emits_discovery c s kind

#print axioms emit_preserves

private theorem silent_transcript (c : ClientConfig) (seen : Bool) (xs : List ClientOutput)
    (silent : ∀ packet, .send packet ∉ xs) :
    Transcript c seen xs ∧ seenAfter seen xs = seen := by
  induction xs generalizing seen with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    have tail : ∀ packet, .send packet ∉ xs := by
      intro packet member
      exact silent packet (List.mem_cons_of_mem _ member)
    cases x with
    | send packet => exact (silent packet (by simp)).elim
    | checkAddress | announceAddress | notice => exact ih seen tail

private theorem append_silent (c : ClientConfig) (s : ClientState)
    (extra : List ClientOutput) (delivered : List ClientOutput)
    (silent : ∀ packet, .send packet ∉ extra) (valid : QueueInvariant c delivered s) :
    QueueInvariant c delivered { s with outputs := s.outputs ++ extra } := by
  rcases valid with ⟨transcript, seen⟩
  have extraValid := silent_transcript c s.discoverSent extra silent
  constructor
  · simp only [← List.append_assoc]
    apply (transcript_append c false _ _).mpr
    exact ⟨transcript, by simpa only [seen] using extraValid.1⟩
  · simp only [← List.append_assoc, seenAfter_append, seen]
    exact extraValid.2

private theorem timer_preserves {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (step : ClientTimer c r s t) (delivered : List ClientOutput)
    (valid : QueueInvariant c delivered s) : QueueInvariant c delivered t := by
  cases step
  all_goals
    simp only [expireClient, chooseOffer, startClient, retryClient, giveUpClient,
      restartClient, beginRenewal, newTransaction, scheduleRetry, scheduleRenewal]
    repeat' first
      | split
      | apply emit_preserves
      | exact valid
      | (apply append_silent <;> first | assumption | (intro packet; simp))

private theorem pump_preserves {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (step : ClientPump c r s t) (delivered : List ClientOutput) :
    QueueInvariant c delivered s → QueueInvariant c delivered t := by
  induction step with
  | done => exact id
  | full => exact id
  | step timer _ ih => intro valid; exact ih (timer_preserves timer delivered valid)

#print axioms timer_preserves
#print axioms pump_preserves

private theorem input_preserves {c : ClientConfig} {r : Entropy} {s t : ClientState} {m : Message}
    (step : ClientInputStep c r s m t) (delivered : List ClientOutput)
    (valid : QueueInvariant c delivered s) : QueueInvariant c delivered t := by
  cases step
  all_goals
    try simp only [collectOffer, informAck, nakClient, acceptAck, vendorNotices,
      expireClient, restartClient]
    repeat' first
      | split
      | exact valid
      | (simp only [List.append_assoc, List.append_nil])
      | (apply append_silent (valid := valid); intro packet; simp)

def observed : ClientObservation → List ClientOutput
  | .output (some output) => [output]
  | _ => []

private theorem boot_preserves (c : ClientConfig) (r : Entropy) (s : ClientState)
    (saved : Option Lease) (delivered : List ClientOutput) (valid : QueueInvariant c delivered s) :
    QueueInvariant c delivered (bootClient r s saved) := by
  cases saved with
  | none => exact valid
  | some old =>
    dsimp only [bootClient]
    split <;> exact valid

private theorem operation_preserves {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {action : ClientAction} {observation : ClientObservation}
    (step : ClientOperation c r s action observation t) (delivered : List ClientOutput)
    (valid : QueueInvariant c delivered s) :
    QueueInvariant c (delivered ++ observed observation) t := by
  cases step with
  | tick advance =>
    cases advance with
    | current pump => simpa [observed] using pump_preserves pump delivered valid
  | receive pump _ input =>
    simpa [observed] using input_preserves input delivered (pump_preserves pump delivered valid)
  | fullReceive pump _ => simpa [observed] using pump_preserves pump delivered valid
  | fullProbe pump _ _ _ => simpa [observed] using pump_preserves pump delivered valid
  | staleProbe pump _ => simpa [observed] using pump_preserves pump delivered valid
  | busy pump _ => simpa [observed] using pump_preserves pump delivered valid
  | drainEmpty => simpa [observed] using valid
  | drain output rest queue =>
    simpa only [observed, QueueInvariant, queue, List.append_assoc, List.singleton_append]
      using valid
  | boot pump _ _ =>
    simpa [observed] using boot_preserves c r _ _ delivered (pump_preserves pump delivered valid)
  | changed pump _ =>
    simp only [observed, List.append_nil]
    apply boot_preserves
    apply append_silent (valid := pump_preserves pump delivered valid)
    intro packet
    simp
  | release pump _ _ =>
    simp only [observed, List.append_nil, releaseClient]
    apply append_silent (valid := emit_preserves c _ _ delivered (pump_preserves pump delivered valid))
    intro packet
    simp
  | clear pump _ _ _ | conflict pump _ _ _ | inform pump _ _ _ | early pump _ _ _ =>
    have middle := pump_preserves pump delivered valid
    simp only [observed, List.append_nil]
    simp only [bindClient, declineClient, startInform,
      restartClient, beginRenewal, newTransaction, scheduleRetry, scheduleRenewal]
    repeat' first
      | split
      | apply emit_preserves
      | exact middle
      | (simp only [List.append_assoc, List.append_nil])
      | (apply append_silent (valid := middle); intro packet; simp)

/-- Preserve the complete delivered-and-queued stream through every
engine transition, including blocked input, busy commands and drains. -/
theorem transition_preserves {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {action : ClientAction} {observation : ClientObservation}
    (step : ClientTransition c r s action observation t) (delivered : List ClientOutput)
    (valid : QueueInvariant c delivered s) :
    QueueInvariant c (delivered ++ observed observation) t := by
  cases step with
  | step operation pump =>
    exact pump_preserves pump _ (operation_preserves operation delivered valid)

/-- The actual engine run, with no assumptions about its output history,
preserves the session invariant for both delivered and pending outputs. -/
theorem run_transcript {c : ClientConfig} {r : Entropy} {actions observations s}
    (run : ClientRun c r actions observations s) :
    QueueInvariant c (observations.flatMap observed) s := by
  induction run with
  | nil => exact ⟨trivial, rfl⟩
  | append _ transition ih =>
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      using transition_preserves transition _ ih

#print axioms transition_preserves
#print axioms run_transcript

def sends (outputs : List ClientOutput) : List Send :=
  outputs.filterMap fun output => match output with
    | .send packet => some packet
    | _ => none

private def WireTranscript (c : ClientConfig) : Bool → List Dhcp.Message → Prop
  | _, [] => True
  | seen, w :: ws =>
      (w.opts 61 = c.clientId ∧
        (w.msgType = some .discover ∨
          (seen = true ∧ (w.msgType = some .request ∨ w.msgType = some .inform)) →
          w.opts 55 = c.prl)) ∧
      WireTranscript c (seen || w.msgType == some .discover) ws

private theorem transcript_on_wire {c : ClientConfig} {outputs : List ClientOutput}
    {seen : Bool} {wires : List Dhcp.Message}
    (valid : Transcript c seen outputs)
    (meaning : List.Forall₂ (fun packet w => Interface.Means w packet.message) (sends outputs) wires) :
    WireTranscript c seen wires := by
  induction outputs generalizing seen wires with
  | nil => cases meaning; trivial
  | cons output rest ih =>
    cases output with
    | send packet =>
      cases meaning with
      | cons related remaining =>
        obtain ⟨identity, requested, kind⟩ := ClientSemantic.means_session_fields related
        rcases valid with ⟨rule, tail⟩
        constructor
        · rw [identity, requested, kind]
          simpa [SendRule] using rule
        · simpa [kind, sentDiscovery] using ih tail remaining
    | checkAddress | announceAddress | notice => exact ih valid meaning

private theorem wire_session {c : ClientConfig} {seen : Bool} {wires : List Dhcp.Message}
    (valid : WireTranscript c seen wires) :
    Dhcp.ClientSessionMust wires ∧
    ∀ w ∈ wires, w.opts 61 = c.clientId ∧
      (seen = true →
        w.msgType = some .discover ∨ w.msgType = some .request ∨ w.msgType = some .inform →
        w.opts 55 = c.prl) := by
  induction wires generalizing seen with
  | nil => simp [Dhcp.ClientSessionMust]
  | cons w ws ih =>
    rcases valid with ⟨head, tail⟩
    obtain ⟨session, members⟩ := ih tail
    constructor
    · intro i j before hi hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          have bound : j < ws.length := by simpa using hj
          have later := members ws[j] (List.getElem_mem bound)
          constructor
          · intro id present
            exact later.1.trans (head.1.symm.trans present)
          · intro discovered requested present allowed
            have kind : w.msgType = some .discover := discovered
            have recorded : (seen || w.msgType == some .discover) = true := by simp [kind]
            exact (later.2 recorded allowed).trans ((head.2 (.inl discovered)).symm.trans present)
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          exact session i j (by omega) (by simpa using hi) (by simpa using hj)
    · intro v member
      rcases List.mem_cons.mp member with rfl | rest
      · refine ⟨head.1, ?_⟩
        intro recorded allowed
        rcases allowed with discover | request | inform
        · exact head.2 (.inl discover)
        · exact head.2 (.inr ⟨recorded, .inl request⟩)
        · exact head.2 (.inr ⟨recorded, .inr inform⟩)
      · have later := members v rest
        exact ⟨later.1, fun recorded allowed => later.2 (by simp [recorded]) allowed⟩

/-- Every finite actual engine run obeys the protocol's cross-message
contract under any wire encoding that means its FIFO sends. This includes
pending sends as well as drained sends; no session-history premise is used. -/
theorem run_session {c : ClientConfig} {r : Entropy} {actions observations s}
    (run : ClientRun c r actions observations s) (wires : List Dhcp.Message)
    (meaning : List.Forall₂ (fun packet w => Interface.Means w packet.message)
      (sends (observations.flatMap observed ++ s.outputs)) wires) :
    Dhcp.ClientSessionMust wires :=
  (wire_session (transcript_on_wire (run_transcript run).1 meaning)).1

/-- Apply the same result to prefixes generated by the example's step
function, rather than to independently chosen legal protocol histories. -/
theorem model_session {c : ClientConfig} {r : Entropy} {history s}
    (run : ClientUniversal.Generated c r history s) (wires : List Dhcp.Message)
    (meaning : List.Forall₂ (fun packet w => Interface.Means w packet.message)
      (sends ((history.map (·.observed)).flatMap observed ++ s.outputs)) wires) :
    Dhcp.ClientSessionMust wires :=
  run_session (ClientUniversal.generated_raw_run run) wires meaning

#print axioms run_session
#print axioms model_session

open Satisfiable
open ClientRunSemantics (sessionConfig sessionOffer sessionDiscoverPayload sessionRequestPayload)

private def booted : ClientState := bootClient exampleEntropy {} none

private def discovering : ClientState :=
  startClient sessionConfig exampleEntropy { booted with now := 1000 }

private def collecting : ClientState := collectOffer sessionConfig discovering sessionOffer

private def requesting : ClientState := chooseOffer sessionConfig exampleEntropy collecting sessionOffer

private theorem discovery_run :
    ClientRun sessionConfig exampleEntropy
      [.command (.boot none), .tick 1000, .receive sessionOffer]
      [.consumed, .consumed, .consumed] requesting := by
  have sound := ClientRunSemantics.nonempty_session_delivery.1
  have boot : ClientRun sessionConfig exampleEntropy [.command (.boot none)] [.consumed] booted :=
    ClientRun.append (.nil sound)
      (.step (.boot (.done _ (by decide)) rfl (by decide)) (.done _ (by decide)))
  have discover : ClientRun sessionConfig exampleEntropy [.command (.boot none), .tick 1000]
      [.consumed, .consumed] discovering :=
    ClientRun.append boot
      (.step (.tick (.current (.step (.start _ (by decide) (by decide))
        (.done _ (by decide))))) (.done _ (by decide)))
  exact ClientRun.append discover (.step
    (.receive (.done _ (by decide)) (by decide) (.offer _ _ (by decide) (by decide)))
    (.step (.choose _ sessionOffer (by decide) (by simp [collectOffer])
      (by decide) (by decide) (by decide)) (.done _ (by decide))))

private def wire (payload : Dhcp.Bytes) : Dhcp.Message :=
  ((Dhcp.decode payload).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩).msg

/-- A real discovery/selection execution exercises both rules with a
nonempty identifier and parameter list. Both queued sends have conforming
datagrams, and the universal run theorem supplies their session contract. -/
theorem nonempty_run_session :
    ClientRun sessionConfig exampleEntropy
      [.command (.boot none), .tick 1000, .receive sessionOffer]
      [.consumed, .consumed, .consumed] requesting ∧
    Dhcp.ClientSessionMust [wire sessionDiscoverPayload, wire sessionRequestPayload] ∧
    (wire sessionDiscoverPayload).opts 61 = some [1, 2] ∧
    (wire sessionRequestPayload).opts 61 = some [1, 2] ∧
    (wire sessionDiscoverPayload).opts 55 = some [1, 3] ∧
    (wire sessionRequestPayload).opts 55 = some [1, 3] ∧
    ∀ packet ∈ sends requesting.outputs, ((client sessionConfig).send packet).isSome := by
  refine ⟨discovery_run, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  · apply run_session discovery_run
    change List.Forall₂ _ [_ , _] [_ , _]
    refine .cons (Interface.Means.of_ofWire ?_) (.cons (Interface.Means.of_ofWire ?_) .nil)
    all_goals decide +kernel
  · intro packet member
    change packet ∈ [_, _] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ClientRunSemantics.nonempty_session_delivery.2.1
    · exact ClientRunSemantics.nonempty_session_delivery.2.2

#print axioms nonempty_run_session

end DhcpEngineSpec.ClientSession
