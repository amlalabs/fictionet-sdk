import TlsApplication
import TlsByteStream
import ByteStream.Slicing

/-!
The record-stream egress retains one owned payload while splitting it for
the next layer. A new TLS effect cannot overtake that payload. Early data
has its own output variant and never becomes ordinary stream data.

The buffer world supplies the allocation owner when a TLS effect is
drained. It must expose exactly the effect's bytes and satisfy the stated
backing limit. The record and application limits below allow fixed record
buffers, including the inner content type and padding. These semantic
projections do not prove a native crypto provider allocates or decrypts
without copying. They also do not establish deadlock freedom for TLS's
single mixed-direction output queue.
-/

namespace TlsEngine.ByteStream

open _root_.ByteStream.Service
open _root_.ByteStream.Ownership
open _root_.ByteStream.Transfer (cut remainingBytes)

inductive Destination where
  | transport
  | application (early : Bool)
  deriving DecidableEq, Repr

def Destination.payloadLimit : Destination → Nat
  | .transport => 16645
  | .application _ => 16384

def Destination.allocationLimit : Destination → Nat
  | .transport => 16645
  | .application _ => 16385

def payload : Effect → Option (Destination × Bytes)
  | .wire bytes => some (.transport, bytes)
  | .application bytes early => some (.application early, bytes)
  | _ => none

inductive Routed where
  | lower (command : Command)
  | upper (event : Event)
  | earlyData (span : Range)
  | metadata (effect : Effect)
  deriving DecidableEq, Repr

def Destination.emit : Destination → Range → Routed
  | .transport, span => .lower (.write span)
  | .application false, span => .upper (.data span)
  | .application true, span => .earlyData span

/-- The application still receives parameter, ticket, alert, log and
exporter effects through its TLS session interface. -/
def notice : Effect → Option Routed
  | .wire _ | .application _ _ => none
  | .cleanEnd => some (.upper (.ended .normal))
  | .truncatedEnd => some (.upper (.ended .truncated))
  | .closeWrite => some (.lower .finishWrite)
  | .failed why => some (.upper (.failed ⟨why.toUInt64⟩))
  | effect => some (.metadata effect)

theorem output_classified (effect : Effect) :
    (∃ destination bytes, payload effect = some (destination, bytes)) ∨
      ∃ output, notice effect = some output := by
  cases effect <;> simp [payload, notice]

theorem notice_has_no_payload {effect : Effect} {output : Routed}
    (routed : notice effect = some output) : payload effect = none := by
  cases effect <;> simp_all [notice, payload]

structure Held where
  destination : Destination
  span : Range
  deriving DecidableEq, Repr

def Held.Valid (held : Held) : Prop :=
  held.span.bytes ≠ [] ∧ held.span.bytes.length ≤ held.destination.payloadLimit ∧
    held.span.backing ≤ held.destination.allocationLimit

structure Egress where
  held : Option Held := none
  deriving DecidableEq, Repr

def Egress.Valid (s : Egress) : Prop :=
  ∀ held, s.held = some held → held.Valid

def Egress.remaining (s : Egress) : Bytes :=
  (s.held.map (·.span.bytes)).getD []

def Egress.backing (s : Egress) : Nat :=
  (s.held.map (·.span.backing)).getD 0

def afterCut (destination : Destination) (rest : Option Range) : Egress :=
  ⟨rest.map (fun span => ⟨destination, span⟩)⟩

theorem afterCut_remaining (destination : Destination) (rest : Option Range) :
    (afterCut destination rest).remaining = remainingBytes rest := by
  cases rest <;> rfl

theorem afterCut_valid {held : Held} {segment : Nat} {front : Range} {rest : Option Range}
    (valid : held.Valid) (split : cut segment held.span = some (front, rest)) :
    (afterCut held.destination rest).Valid := by
  intro next same
  cases tail : rest with
  | none => simp [afterCut, tail] at same
  | some span =>
    simp only [afterCut, tail, Option.map_some, Option.some.injEq] at same
    subst next
    have bounds := _root_.ByteStream.Transfer.cut_bounds split
    have shorter := _root_.ByteStream.Transfer.cut_shortens split
    have nonempty : span.bytes ≠ [] := by
      unfold cut at split
      split at split
      · simp only [Option.some.injEq, Prod.mk.injEq] at split
        have remainder := split.2
        rw [tail] at remainder
        unfold _root_.ByteStream.Transfer.remainder at remainder
        split at remainder
        · contradiction
        · rename_i notEmpty
          cases remainder
          simpa using notEmpty
      · contradiction
    have sameBacking := bounds.2.2.2.2 span tail
    simp only [tail, remainingBytes, Option.map_some, Option.getD_some] at shorter
    change span.bytes ≠ [] ∧ span.bytes.length ≤ held.destination.payloadLimit ∧
      span.backing ≤ held.destination.allocationLimit
    exact ⟨nonempty, by have := valid.2.1; omega, sameBacking ▸ valid.2.2⟩

/-- Backing limits are obligations of the buffer/crypto world. Byte limits
come from the actual TLS receive and record encoding relations. -/
theorem queued_payload_valid {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {endpoint : Endpoint}
    (reach : Reachable w k cfg endpoint) {effect : Effect}
    (member : effect ∈ endpoint.output) {destination : Destination} {bytes : Bytes}
    (mapped : payload effect = some (destination, bytes)) {span : Range}
    (same : span.bytes = bytes) (nonempty : bytes ≠ [])
    (backing : span.backing ≤ destination.allocationLimit) :
    Held.Valid ⟨destination, span⟩ := by
  refine ⟨by simpa [same] using nonempty, ?_, backing⟩
  cases effect <;> simp only [payload, Option.some.injEq, Prod.mk.injEq] at mapped
  all_goals rcases mapped with ⟨rfl, rfl⟩
  · simpa [Destination.payloadLimit, same] using (reachable_wireBound supported reach).1 _ member
  · simpa [Destination.payloadLimit, same] using (reachable_applicationBound reach).1 _ _ member

/-- A payload transfer is paired with a real drain, and no further effect
is drained until its final owned suffix has been emitted. Empty TLS
application records remain legal but do not create empty stream ranges. -/
inductive EgressStep (w : Codec) (k : Crypto) (cfg : Config) (segment : Nat) :
    Endpoint → Egress → Option Routed → Endpoint → Egress → Prop where
  | take (c : State) (effect : Effect) (rest : List Effect)
      (destination : Destination) (bytes : Bytes) (span : Range) :
      payload effect = some (destination, bytes) → span.bytes = bytes → bytes ≠ [] →
      span.backing ≤ destination.allocationLimit →
      EgressStep w k cfg segment ⟨c, effect :: rest⟩ {} none ⟨c, rest⟩
        ⟨some ⟨destination, span⟩⟩
  | empty (c : State) (effect : Effect) (rest : List Effect) (destination : Destination) :
      payload effect = some (destination, []) →
      EgressStep w k cfg segment ⟨c, effect :: rest⟩ {} none ⟨c, rest⟩ {}
  | notice (c : State) (effect : Effect) (rest : List Effect) (output : Routed) :
      notice effect = some output →
      EgressStep w k cfg segment ⟨c, effect :: rest⟩ {} (some output) ⟨c, rest⟩ {}
  | emit (endpoint : Endpoint) (held : Held) (front : Range) (rest : Option Range) :
      cut segment held.span = some (front, rest) →
      EgressStep w k cfg segment endpoint ⟨some held⟩
        (some (held.destination.emit front)) endpoint (afterCut held.destination rest)

theorem EgressStep.preserves {w : Codec} {k : Crypto} {cfg : Config} {segment : Nat}
    {endpoint nextEndpoint : Endpoint} {s next : Egress} {output : Option Routed}
    (step : EgressStep w k cfg segment endpoint s output nextEndpoint next) :
    nextEndpoint = endpoint ∨
      ∃ effect, Transition w k cfg endpoint .drain (.output (some effect)) nextEndpoint := by
  cases step
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, .drain ..⟩

theorem EgressStep.valid {w : Codec} {k : Crypto} {cfg : Config} {segment : Nat}
    (supported : Supported w k cfg) {endpoint nextEndpoint : Endpoint}
    {s next : Egress} {output : Option Routed} (reach : Reachable w k cfg endpoint)
    (valid : s.Valid) (step : EgressStep w k cfg segment endpoint s output nextEndpoint next) :
    Reachable w k cfg nextEndpoint ∧ next.Valid := by
  have nextReach : Reachable w k cfg nextEndpoint := by
    rcases step.preserves with same | ⟨effect, drained⟩
    · simpa [same] using reach
    · exact .step reach drained
  refine ⟨nextReach, ?_⟩
  cases step
  case take mapped same nonempty backing =>
    intro held equal
    cases equal
    exact queued_payload_valid supported reach List.mem_cons_self mapped same nonempty backing
  case emit held front rest split =>
    exact afterCut_valid (valid _ rfl) split
  all_goals simp [Egress.Valid]

/-- At most one fixed record allocation is held by the adapter, in
addition to the independently bounded TLS output queue. -/
theorem egress_memory {s : Egress} (valid : s.Valid) :
    s.backing ≤ 16645 ∧ s.remaining.length ≤ 16645 := by
  cases held : s.held with
  | none => simp [Egress.backing, Egress.remaining, held]
  | some value =>
    have limits := valid value held
    cases destination : value.destination <;>
      simp_all [Egress.backing, Egress.remaining, Held.Valid,
        Destination.payloadLimit, Destination.allocationLimit]
    omega

theorem emit_fits {limits : Limits} {held : Held} {front : Range} {rest : Option Range}
    (valid : held.Valid) (allocation : held.destination.allocationLimit ≤ limits.backing)
    (split : cut limits.segment held.span = some (front, rest)) :
    front.footprint.Fits limits :=
  _root_.ByteStream.Transfer.cut_fits (valid.2.2.trans allocation) split

theorem emit_conserves {held : Held} {segment : Nat} {front : Range} {rest : Option Range}
    (split : cut segment held.span = some (front, rest)) :
    front.bytes ++ (afterCut held.destination rest).remaining = held.span.bytes := by
  rw [afterCut_remaining]
  exact _root_.ByteStream.Transfer.cut_conserves split

theorem emit_progress {w : Codec} {k : Crypto} {cfg : Config} {segment : Nat}
    (positive : 0 < segment) (endpoint : Endpoint) (held : Held) (valid : held.Valid) :
    ∃ front next, EgressStep w k cfg segment endpoint ⟨some held⟩
      (some (held.destination.emit front)) endpoint next ∧
      next.remaining.length < held.span.bytes.length := by
  obtain ⟨front, rest, split⟩ :=
    _root_.ByteStream.Transfer.cut_exists positive valid.1
  exact ⟨front, afterCut held.destination rest, .emit _ _ _ _ split,
    by rw [afterCut_remaining]; exact _root_.ByteStream.Transfer.cut_shortens split⟩

/-- Holding data prevents the next queued effect, including any close or
failure notice, from overtaking it. -/
theorem held_does_not_drain {w : Codec} {k : Crypto} {cfg : Config} {segment : Nat}
    {endpoint nextEndpoint : Endpoint} {held : Held} {next : Egress} {output : Option Routed}
    (step : EgressStep w k cfg segment endpoint ⟨some held⟩ output nextEndpoint next) :
    nextEndpoint = endpoint ∧ ∃ front rest,
      cut segment held.span = some (front, rest) ∧
      output = some (held.destination.emit front) ∧ next = afterCut held.destination rest := by
  cases step with
  | emit _ _ front rest split => exact ⟨rfl, front, rest, split, rfl, rfl⟩

theorem transport_payload_taken {limits : _root_.ByteStream.Service.Config}
    {provider : _root_.ByteStream.Service.State} {held : Held} {front : Range} {rest : Option Range}
    (destination : held.destination = .transport) (valid : held.Valid)
    (allocation : 16645 ≤ limits.send.backing)
    (split : cut limits.send.segment held.span = some (front, rest))
    (room : roomWrite limits provider) :
    held.destination.emit front = .lower (.write front) ∧
      (call limits provider (.submit (.write front))).1 = .submitted true := by
  refine ⟨by simp [destination, Destination.emit], roomWrite_accepts room ?_⟩
  exact emit_fits valid (by simpa [destination, Destination.allocationLimit] using allocation) split

theorem ordinary_payload_taken {limits : _root_.ByteStream.Service.Config}
    {provider : _root_.ByteStream.Service.State} {held : Held} {front : Range} {rest : Option Range}
    (destination : held.destination = .application false) (valid : held.Valid)
    (allocation : 16385 ≤ limits.recv.backing)
    (split : cut limits.recv.segment held.span = some (front, rest))
    (room : roomReceive limits provider) :
    held.destination.emit front = .upper (.data front) ∧
      (call limits provider (.receive (.data front))).1 = .received true := by
  refine ⟨by simp [destination, Destination.emit], roomReceive_accepts room ?_⟩
  exact emit_fits valid (by simpa [destination, Destination.allocationLimit] using allocation) split

def Routed.bytes : Routed → Bytes
  | .lower (.write span) | .upper (.data span) | .earlyData span => span.bytes
  | _ => []

theorem emit_bytes (destination : Destination) (span : Range) :
    (destination.emit span).bytes = span.bytes := by
  cases destination with
  | transport => rfl
  | application early => cases early <;> rfl

/-- A finite sequence of actual adapter steps, retaining every output. -/
inductive EgressDrain (w : Codec) (k : Crypto) (cfg : Config) (segment : Nat)
    (endpoint : Endpoint) : Egress → List Routed → Prop where
  | done : EgressDrain w k cfg segment endpoint {} []
  | more {s next : Egress} {output : Routed} {outputs : List Routed} :
      EgressStep w k cfg segment endpoint s (some output) endpoint next →
      EgressDrain w k cfg segment endpoint next outputs →
      EgressDrain w k cfg segment endpoint s (output :: outputs)

theorem finite_egress {w : Codec} {k : Crypto} {cfg : Config} {segment : Nat}
    (positive : 0 < segment) (endpoint : Endpoint) (s : Egress) (valid : s.Valid) :
    ∃ outputs, EgressDrain w k cfg segment endpoint s outputs ∧
      outputs.flatMap Routed.bytes = s.remaining ∧ outputs.length ≤ s.remaining.length := by
  cases held : s.held with
  | none =>
    have empty : s = {} := by cases s; simp_all
    subst s
    exact ⟨[], .done, rfl, by simp⟩
  | some value =>
    obtain ⟨front, rest, split⟩ :=
      _root_.ByteStream.Transfer.cut_exists positive (valid value held).1
    have nextValid := afterCut_valid (valid value held) split
    have shorter := _root_.ByteStream.Transfer.cut_shortens split
    have current : s = ⟨some value⟩ := by cases s; simp_all
    have decrease : (afterCut value.destination rest).remaining.length < s.remaining.length := by
      rw [afterCut_remaining]
      simpa [Egress.remaining, held] using shorter
    obtain ⟨outputs, drained, conserved, count⟩ :=
      finite_egress positive endpoint (afterCut value.destination rest) nextValid
    refine ⟨value.destination.emit front :: outputs,
      .more (current ▸ EgressStep.emit endpoint value front rest split) drained, ?_, ?_⟩
    · simp only [List.flatMap_cons, emit_bytes, conserved]
      rw [emit_conserves split]
      simp [Egress.remaining, held]
    · simp only [List.length_cons]
      omega
termination_by s.remaining.length

theorem closeWrite_needs_no_data_room (limits : _root_.ByteStream.Service.Config)
    (provider : _root_.ByteStream.Service.State) :
    notice .closeWrite = some (.lower .finishWrite) ∧
      (call limits provider (.submit .finishWrite)).1 = .submitted true :=
  ⟨rfl, (control_total limits provider).1⟩

theorem early_data_stays_tagged (span : Range) :
    Destination.emit (.application true) span = .earlyData span := rfl

theorem terminal_mapping :
    notice .cleanEnd = some (.upper (.ended .normal)) ∧
    notice .truncatedEnd = some (.upper (.ended .truncated)) ∧
    notice .closeWrite = some (.lower .finishWrite) := ⟨rfl, rfl, rfl⟩

#print axioms output_classified
#print axioms EgressStep.preserves
#print axioms EgressStep.valid
#print axioms egress_memory
#print axioms emit_fits
#print axioms emit_conserves
#print axioms emit_progress
#print axioms held_does_not_drain
#print axioms transport_payload_taken
#print axioms ordinary_payload_taken
#print axioms finite_egress

end TlsEngine.ByteStream
