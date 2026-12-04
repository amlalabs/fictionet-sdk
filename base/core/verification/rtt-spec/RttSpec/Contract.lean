module

public import RttSpec.Finite

@[expose] public section

namespace RttSpec

/-- Observation buffers use the native pointer width, independently of clocks. -/
def bufferLimit : Nat := 2^System.Platform.numBits

def Tcp.Config.Representable (cfg : Tcp.Config) : Prop :=
  cfg.granularity < clockLimit ∧ cfg.initialRto < clockLimit ∧
  cfg.minimum < clockLimit ∧ ∀ cap, cfg.maximum = some cap → cap < clockLimit

def Tcp.Sample.Representable (sample : Tcp.Sample) : Prop :=
  sample.sentAt < clockLimit ∧ sample.acknowledgedAt < clockLimit

def Quic.State.Bounded (before : Quic.State) : Prop :=
  before.latest < clockLimit ∧ before.minimum < clockLimit ∧
  before.smoothed < clockLimit ∧ before.variation < clockLimit ∧ before.count ≤ 64

def Quic.Ack.Representable (ack : Quic.Ack) : Prop :=
  ack.path < clockLimit ∧ ack.largest < clockLimit ∧
  ack.receivedAt < clockLimit ∧ ack.processedAt < clockLimit ∧
  ack.delay < 2^128 ∧ ack.maxAckDelay < clockLimit ∧
  ack.newly.length < bufferLimit ∧
  (∀ p ∈ ack.newly, p.number < clockLimit ∧ p.path < clockLimit ∧ p.sentAt < clockLimit)

/-- RFC 9000 sections 18.2 and 19.3: reject invalid exponents and values
outside a QUIC variable-length integer before scaling. A wide result retains
large, valid delays for the undercut and clamping rules. -/
def decodeAckDelay (exponent field : Nat) : Option Nat :=
  if exponent ≤ 20 ∧ field < 2^62 then some (ackDelayMillis exponent field) else none

example : decodeAckDelay 20 (2^62-1) = some 4835703278458516697776 ∧
    decodeAckDelay 21 1 = none ∧ decodeAckDelay 0 (2^62) = none := by decide +kernel

theorem FiniteTcp.initial_bounded (cfg : Tcp.Config.Checked)
    (fits : cfg.val.Representable) : (FiniteTcp.initial cfg).Bounded := by
  simp only [FiniteTcp.initial, FiniteTcp.State.Bounded]
  exact ⟨Nat.le_of_lt fits.2.1, by decide, by simp⟩

theorem FiniteTcp.measure_bounded (cfg : Tcp.Config.Checked) (before : FiniteTcp.State)
    (sample : Nat) (bounded : before.Bounded) (fits : sample < clockLimit) :
    (FiniteTcp.measure cfg before sample).Bounded := by
  have estimate : (Precision.update before.estimate sample).Bounded := by
    cases he : before.estimate with
    | none => exact Precision.first_bounded sample fits
    | some value => exact Precision.next_bounded value sample (bounded.2.2 value he) fits
  simp only [FiniteTcp.measure, FiniteTcp.State.Bounded]
  exact ⟨by omega, by decide, by simpa using estimate⟩

theorem FiniteTcp.observe_bounded (cfg : Tcp.Config.Checked) (before : FiniteTcp.State)
    (sample : Tcp.Sample) (bounded : before.Bounded) (fits : sample.Representable) :
    (FiniteTcp.observe cfg before sample).Bounded := by
  unfold FiniteTcp.observe
  split
  · exact FiniteTcp.measure_bounded cfg before _ bounded (by have := fits.2; omega)
  · exact bounded

theorem FiniteTcp.expire_bounded (cfg : Tcp.Config.Checked) (before : FiniteTcp.State)
    (syn : Bool) (bounded : before.Bounded) : (FiniteTcp.expire cfg before syn).Bounded := by
  simp only [FiniteTcp.expire, FiniteTcp.State.Bounded]
  exact ⟨by omega, by omega, bounded.2.2⟩

theorem FiniteTcp.beginData_bounded (before : FiniteTcp.State) (bounded : before.Bounded) :
    (FiniteTcp.beginData before).Bounded := by
  simp only [FiniteTcp.beginData, FiniteTcp.State.Bounded]
  refine ⟨?_, bounded.2.1, bounded.2.2⟩
  have := bounded.1
  unfold clockLimit at *
  split <;> omega

theorem FiniteTcp.clear_bounded (before : FiniteTcp.State) (forget : Bool)
    (bounded : before.Bounded) : (FiniteTcp.clear before forget).Bounded := by
  unfold FiniteTcp.clear
  split
  · exact ⟨bounded.1, bounded.2.1, by simp⟩
  · exact bounded

theorem Quic.initial_bounded (cfg : Quic.Config) (fits : cfg.initialRtt < clockLimit) :
    (Quic.initial cfg).Bounded := by
  simp only [Quic.initial, Quic.State.Bounded, ceilDiv]
  unfold clockLimit at *
  omega

theorem Quic.update_bounded (before : Quic.State) (choice : Quic.Choice)
    (space : Quic.Space) (confirmed : Bool) (sample delay maxAckDelay : Nat)
    (bounded : before.Bounded) (fits : sample < clockLimit) :
    (Quic.update before choice space confirmed sample delay maxAckDelay).Bounded := by
  have adjust : Quic.adjusted sample (min before.minimum sample)
      (Quic.usedDelay choice space confirmed delay maxAckDelay) ≤ sample := by
    unfold Quic.adjusted; split <;> omega
  simp only [Quic.State.Bounded] at bounded
  unfold Quic.update
  split
  · simp only [Quic.State.Bounded]
    omega
  · dsimp only
    split
    · simp only [Quic.State.Bounded]; omega
    · simp only [Quic.State.Bounded, distance]; omega

theorem Quic.sample_bounded (ack : Quic.Ack) (sample : Nat) (result : Quic.sample ack = some sample)
    (received : ack.receivedAt < clockLimit) (processed : ack.processedAt < clockLimit) :
    sample < clockLimit := by
  unfold Quic.sample at result
  repeat' first | split at result | (cases result)
  all_goals (try simp_all only [Option.some.injEq]); omega

theorem Quic.receive_bounded (before : Quic.State) (choice : Quic.Choice) (ack : Quic.Ack)
    (bounded : before.Bounded) (fits : ack.Representable) :
    (Quic.receive before choice ack).Bounded := by
  have estimate : (match Quic.sample ack with
      | none => before
      | some value => Quic.update before choice ack.space ack.confirmed value ack.delay ack.maxAckDelay).Bounded := by
    cases he : Quic.sample ack with
    | none => exact bounded
    | some value =>
      exact Quic.update_bounded before choice ack.space ack.confirmed value ack.delay ack.maxAckDelay
        bounded (Quic.sample_bounded ack value he fits.2.2.1 fits.2.2.2.1)
  unfold Quic.receive Quic.State.Bounded
  refine ⟨estimate.1, estimate.2.1, estimate.2.2.1, estimate.2.2.2.1, ?_⟩
  have count := bounded.2.2.2.2
  change Quic.acknowledgedCount before ack ≤ 64
  unfold Quic.acknowledgedCount
  split
  · exact count
  · split
    · exact count
    · decide

theorem Quic.refresh_bounded (before : Quic.State) (newest : Nat) (bounded : before.Bounded)
    (fits : newest < clockLimit) : (Quic.refreshMinimum before newest).Bounded := by
  exact ⟨bounded.1, fits, bounded.2.2⟩

theorem Quic.expire_bounded (before : Quic.State) (bounded : before.Bounded) :
    (Quic.expireWithin before).Bounded := by
  exact ⟨bounded.1, bounded.2.1, bounded.2.2.1, bounded.2.2.2.1, by simp [Quic.expireWithin]; omega⟩

theorem Quic.discard_bounded (before : Quic.State) (bounded : before.Bounded) :
    (Quic.discardKeys before).Bounded := by
  exact ⟨bounded.1, bounded.2.1, bounded.2.2.1, bounded.2.2.2.1, by simp [Quic.discardKeys]⟩

#print axioms FiniteTcp.observe_bounded
#print axioms FiniteTcp.expire_bounded
#print axioms Quic.receive_bounded
#print axioms Quic.expire_bounded

structure TcpImplementation where
  check : Tcp.Config → Option Tcp.Config
  initial : Tcp.Config.Checked → FiniteTcp.State
  observe : Tcp.Config.Checked → FiniteTcp.State → Tcp.Sample → FiniteTcp.State
  select : List Tcp.Sample → List Tcp.Sample
  expire : Tcp.Config.Checked → FiniteTcp.State → Bool → FiniteTcp.State
  beginData : FiniteTcp.State → FiniteTcp.State
  clear : FiniteTcp.State → Bool → FiniteTcp.State
  mayRetransmit : Nat → Nat → Nat → Bool
  timer : Option Nat → Nat → Nat → Nat → Tcp.TimerEvent → Option TimerOutcome

structure QuicImplementation where
  check : Quic.Config → Option Quic.Config
  initial : Quic.Config.Checked → Quic.State
  receive : Quic.State → Quic.Choice → Quic.Ack → Quic.State
  refreshMinimum : Quic.State → Nat → Quic.State
  pto : Quic.Config.Checked → Quic.State → Quic.Space → Bool → Nat → Nat → Nat → TimerOutcome
  expire : Quic.State → Quic.State
  discardKeys : Quic.State → Quic.State
  arm : Quic.Config.Checked → Quic.State → Bool → Nat → Option Nat →
    List Quic.TimerCandidate → Nat → Option Quic.ArmOutcome
  ackDelayMillis : Nat → Nat → Option Nat

/-! The range conditions below describe native input widths and private state
invariants only. They contain no protocol decision, safety conclusion, or
conformance assumption. All initializers and state transitions must establish
and preserve Bounded as part of their translation proofs. The closing theorem
must instantiate these operations with the actual translated Rust, with only
structural field, slice, scalar and Result conversions in its adapters.

Connection integration must supply the actual idle deadline, arrange service
at that deadline for lifetime outcomes, and refrain from another expiry after
the connection has expired. This is the connection lifetime rule, rather than
an assumption that an exact PTO happens to fit a word. Selection and ACK history
retain the provenance and per-RTT calling requirements in the reference spec.
-/

structure Conforms (tcp : TcpImplementation) (quic : QuicImplementation) : Prop where
  tcpCheck : ∀ cfg, cfg.Representable →
    tcp.check cfg = (Tcp.Config.check cfg).map Subtype.val
  tcpInitial : ∀ cfg, cfg.val.Representable → tcp.initial cfg = FiniteTcp.initial cfg
  tcpObserve : ∀ cfg before observation, cfg.val.Representable → before.Bounded →
    observation.Representable → tcp.observe cfg before observation = FiniteTcp.observe cfg before observation
  tcpSelect : ∀ available, available.length < bufferLimit →
    (∀ sample ∈ available, sample.Representable) → Tcp.Selection available (tcp.select available)
  tcpExpire : ∀ cfg before syn, cfg.val.Representable → before.Bounded →
    tcp.expire cfg before syn = FiniteTcp.expire cfg before syn
  tcpBeginData : ∀ before, before.Bounded → tcp.beginData before = FiniteTcp.beginData before
  tcpClear : ∀ before forget, before.Bounded → tcp.clear before forget = FiniteTcp.clear before forget
  tcpRetransmit : ∀ now last rto, now < clockLimit → last < clockLimit → rto ≤ clockLimit →
    tcp.mayRetransmit now last rto = Tcp.mayRetransmit now last rto
  tcpTimer : ∀ deadline now rto idle event, (∀ time, deadline = some time → time < clockLimit) →
    now < clockLimit → rto ≤ clockLimit → idle < clockLimit →
    tcp.timer deadline now rto idle event = FiniteTcp.timer deadline now rto idle event
  quicCheck : ∀ cfg, cfg.initialRtt < clockLimit → cfg.granularity < clockLimit →
    quic.check cfg = (Quic.Config.check cfg).map Subtype.val
  quicInitial : ∀ cfg : Quic.Config.Checked, cfg.val.initialRtt < clockLimit →
    cfg.val.granularity < clockLimit → quic.initial cfg = Quic.initial cfg.val
  quicReceive : ∀ before choice ack, before.Bounded → ack.Representable →
    quic.receive before choice ack = Quic.receive before choice ack
  quicRefresh : ∀ before newest, before.Bounded → newest < clockLimit →
    quic.refreshMinimum before newest = Quic.refreshMinimum before newest
  quicPto : ∀ (cfg : Quic.Config.Checked) before space confirmed delay idle start,
    cfg.val.initialRtt < clockLimit →
    cfg.val.granularity < clockLimit → before.Bounded → delay < clockLimit →
    idle < clockLimit → start < clockLimit →
    quic.pto cfg before space confirmed delay idle start =
      Quic.ptoWithin cfg.val before space confirmed delay idle start
  quicExpire : ∀ before, before.Bounded → quic.expire before = Quic.expireWithin before
  quicDiscard : ∀ before, before.Bounded → quic.discardKeys before = Quic.discardKeys before
  quicArm : ∀ (cfg : Quic.Config.Checked) before confirmed delay loss candidates idle,
    cfg.val.initialRtt < clockLimit → cfg.val.granularity < clockLimit → before.Bounded →
    delay < clockLimit → (∀ time, loss = some time → time < clockLimit) →
    candidates.length ≤ 3 → (∀ c ∈ candidates, c.lastSent < clockLimit) → idle < clockLimit →
    quic.arm cfg before confirmed delay loss candidates idle =
      Quic.armWithin cfg.val before confirmed delay loss candidates idle
  quicAckDelay : ∀ exponent field, exponent < 256 → field < clockLimit →
    quic.ackDelayMillis exponent field = decodeAckDelay exponent field

end RttSpec
