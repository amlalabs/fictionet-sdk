import QuicEndpointMemory

/-!
The endpoint's routing packet and authenticated frame values correspond to
the protocol's values. These conversions preserve every field; they make no
wire-encoding claim for arbitrary bytes supplied by `ConnectionPort.decode`.
-/

namespace QuicEndpointSpec

def Packet.protocol : Packet → QuicSpec.Packet
  | .versionNegotiation u d s vs => .versionNegotiation u d s vs
  | .initial v r d s t n p data => .initial v.proto r d s t n p data
  | .zeroRtt v r d s n p data => .zeroRtt v.proto r d s n p data
  | .handshake v r d s n p data => .handshake v.proto r d s n p data
  | .retry v u d s t tag => .retry v.proto u d s t tag
  | .oneRtt spin r kp d n p data => .oneRtt spin r kp d n p data

def Version.endpoint : QuicSpec.Version → Version
  | .v1 => .v1
  | .v2 => .v2

@[simp] theorem Version.endpoint_proto (v : Version) : Version.endpoint v.proto = v := by
  cases v <;> rfl

@[simp] theorem Version.proto_endpoint (v : QuicSpec.Version) :
    (Version.endpoint v).proto = v := by
  cases v <;> rfl

def Packet.endpoint : QuicSpec.Packet → Packet
  | .versionNegotiation u d s vs => .versionNegotiation u d s vs
  | .initial v r d s t n p data => .initial (Version.endpoint v) r d s t n p data
  | .zeroRtt v r d s n p data => .zeroRtt (Version.endpoint v) r d s n p data
  | .handshake v r d s n p data => .handshake (Version.endpoint v) r d s n p data
  | .retry v u d s t tag => .retry (Version.endpoint v) u d s t tag
  | .oneRtt spin r kp d n p data => .oneRtt spin r kp d n p data

theorem packet_roundTrip (p : Packet) : Packet.endpoint p.protocol = p := by
  cases p <;> simp [Packet.protocol, Packet.endpoint]

theorem protocol_packet_roundTrip (p : QuicSpec.Packet) : (Packet.endpoint p).protocol = p := by
  cases p <;> simp [Packet.protocol, Packet.endpoint]

theorem packet_destination (p : Packet) : p.protocol.dcid = p.dcid := by
  cases p <;> rfl

def Dir.protocol : Dir → QuicSpec.Dir
  | .bidi => .bidi
  | .uni => .uni

def AckRange.protocol (r : AckRange) : QuicSpec.AckRange := ⟨r.gap, r.len⟩
def EcnCounts.protocol (e : EcnCounts) : QuicSpec.EcnCounts := ⟨e.ect0, e.ect1, e.ce⟩

def Dir.endpoint : QuicSpec.Dir → Dir
  | .bidi => .bidi
  | .uni => .uni

def AckRange.endpoint (r : QuicSpec.AckRange) : AckRange := ⟨r.gap, r.len⟩
def EcnCounts.endpoint (e : QuicSpec.EcnCounts) : EcnCounts := ⟨e.ect0, e.ect1, e.ce⟩

@[simp] theorem Dir.endpoint_protocol (d : Dir) : Dir.endpoint d.protocol = d := by
  cases d <;> rfl

@[simp] theorem Dir.protocol_endpoint (d : QuicSpec.Dir) : (Dir.endpoint d).protocol = d := by
  cases d <;> rfl

@[simp] theorem AckRange.endpoint_protocol (r : AckRange) : AckRange.endpoint r.protocol = r := rfl
@[simp] theorem AckRange.protocol_endpoint (r : QuicSpec.AckRange) :
    (AckRange.endpoint r).protocol = r := rfl
@[simp] theorem EcnCounts.endpoint_protocol (e : EcnCounts) : EcnCounts.endpoint e.protocol = e := rfl
@[simp] theorem EcnCounts.protocol_endpoint (e : QuicSpec.EcnCounts) :
    (EcnCounts.endpoint e).protocol = e := rfl

def Frame.protocol : Frame → QuicSpec.Frame
  | .padding => .padding
  | .ping => .ping
  | .ack largest delay first ranges ecn =>
    .ack largest delay first (ranges.map AckRange.protocol) (ecn.map EcnCounts.protocol)
  | .resetStream sid error final => .resetStream sid error final
  | .stopSending sid error => .stopSending sid error
  | .crypto offset data => .crypto offset data
  | .newToken token => .newToken token
  | .stream sid offset data fin => .stream sid offset data fin
  | .maxData maximum => .maxData maximum
  | .maxStreamData sid maximum => .maxStreamData sid maximum
  | .maxStreams dir maximum => .maxStreams dir.protocol maximum
  | .dataBlocked maximum => .dataBlocked maximum
  | .streamDataBlocked sid maximum => .streamDataBlocked sid maximum
  | .streamsBlocked dir maximum => .streamsBlocked dir.protocol maximum
  | .newConnectionId seq rpt cid token => .newConnectionId seq rpt cid token
  | .retireConnectionId seq => .retireConnectionId seq
  | .pathChallenge data => .pathChallenge data
  | .pathResponse data => .pathResponse data
  | .connectionCloseQuic error frame reason => .connectionCloseQuic error frame reason
  | .connectionCloseApp error reason => .connectionCloseApp error reason
  | .handshakeDone => .handshakeDone

def Frame.endpoint : QuicSpec.Frame → Frame
  | .padding => .padding
  | .ping => .ping
  | .ack largest delay first ranges ecn =>
    .ack largest delay first (ranges.map AckRange.endpoint) (ecn.map EcnCounts.endpoint)
  | .resetStream sid error final => .resetStream sid error final
  | .stopSending sid error => .stopSending sid error
  | .crypto offset data => .crypto offset data
  | .newToken token => .newToken token
  | .stream sid offset data fin => .stream sid offset data fin
  | .maxData maximum => .maxData maximum
  | .maxStreamData sid maximum => .maxStreamData sid maximum
  | .maxStreams dir maximum => .maxStreams (Dir.endpoint dir) maximum
  | .dataBlocked maximum => .dataBlocked maximum
  | .streamDataBlocked sid maximum => .streamDataBlocked sid maximum
  | .streamsBlocked dir maximum => .streamsBlocked (Dir.endpoint dir) maximum
  | .newConnectionId seq rpt cid token => .newConnectionId seq rpt cid token
  | .retireConnectionId seq => .retireConnectionId seq
  | .pathChallenge data => .pathChallenge data
  | .pathResponse data => .pathResponse data
  | .connectionCloseQuic error frame reason => .connectionCloseQuic error frame reason
  | .connectionCloseApp error reason => .connectionCloseApp error reason
  | .handshakeDone => .handshakeDone

theorem frame_roundTrip (f : Frame) : Frame.endpoint f.protocol = f := by
  cases f <;> simp [Frame.protocol, Frame.endpoint, List.map_map, Function.comp_def]

theorem protocol_frame_roundTrip (f : QuicSpec.Frame) : (Frame.endpoint f).protocol = f := by
  cases f <;> simp [Frame.protocol, Frame.endpoint, List.map_map, Function.comp_def]

theorem frame_ackEliciting (f : Frame) :
    f.protocol.AckEliciting ↔ f.ackEliciting = true := by
  cases f <;> simp [Frame.protocol, QuicSpec.Frame.AckEliciting, Frame.ackEliciting]

theorem reset_image (filler token : Bytes) (random : 5 ≤ filler.length)
    (tokenSize : token.length = 16) :
    QuicSpec.StatelessResetEnc token (resetBytes filler token) := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (l := filler)
    (by intro empty; simp [empty] at random)
  have firstSmall : first.toNat % 64 + 64 < 256 := by omega
  have encoded : (first % 64 + 64).toNat = first.toNat % 64 + 64 := by
    simp only [UInt8.toNat_add, UInt8.toNat_mod, UInt8.toNat_ofNat]
    norm_num
    omega
  refine ⟨tokenSize, ?_, ?_, ?_⟩
  · simp only [resetBytes, List.length_cons, List.length_append, tokenSize] at *
    omega
  · change (first % 64 + 64).toNat / 64 = 1
    rw [encoded]
    omega
  · simp only [resetBytes, List.length_cons, List.length_append, tokenSize]
    have index : rest.length + 16 + 1 - 16 = rest.length + 1 := by omega
    rw [index]
    change (rest ++ token).drop rest.length = token
    exact List.drop_left

def ResetPrefixes (s : State) : Prop :=
  ∀ pending ∈ s.resetOutput, 5 ≤ pending.unpredictable.length

theorem operation_resetPrefixes {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {action : Action} {output : Output} (op : Operation crypto port s action output after)
    (h : ResetPrefixes s) : ResetPrefixes after := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | (intro pending mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
       subst pending
       rw [crypto.prefixSize]
       omega)
    | (intro pending mem
       exact h pending (by rw [‹s.resetOutput = _›]; exact List.mem_cons_of_mem _ mem))
    | exact fun _ impossible => nomatch impossible

theorem beforeInput_resetPrefixes {port : ConnectionPort} {s : State} {action : Action}
    (h : ResetPrefixes s) : ResetPrefixes (beforeInput port s action) := by
  cases action <;> try exact h
  simp only [beforeInput]
  split <;> exact h

theorem reachable_resetPrefixes {crypto : Crypto} {port : ConnectionPort} {s : State}
    (reachable : Reachable crypto port s) : ResetPrefixes s := by
  induction reachable with
  | start => exact fun _ impossible => nomatch impossible
  | step _ step ih =>
    cases step with
    | perform _ _ op => exact operation_resetPrefixes op (beforeInput_resetPrefixes ih)
    | ignore _ => exact beforeInput_resetPrefixes ih

/-- Every emitted Stateless Reset satisfies the protocol's complete Figure
10 wire format, including the two header bits, minimum size and final token. -/
theorem reachable_statelessReset {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {action : Action} {path : Path} {filler token : Bytes} {send : UdpSend}
    (reachable : Reachable crypto port s)
    (step : Step crypto port s action (.statelessReset path filler token send) after) :
    QuicSpec.StatelessResetEnc token send.bytes := by
  have h := beforeInput_resetPrefixes (port := port) (action := action) (reachable_resetPrefixes reachable)
  cases step with
  | perform _ _ op =>
    cases op with
    | resetOutput pending rest send held _ _ _ handoff =>
      rw [handoff.2.1]
      apply reset_image _ _ _ (crypto.resetSize _)
      exact h pending (by simp [held])

#print axioms packet_roundTrip
#print axioms protocol_packet_roundTrip
#print axioms frame_roundTrip
#print axioms protocol_frame_roundTrip
#print axioms frame_ackEliciting
#print axioms reset_image
#print axioms reachable_statelessReset

end QuicEndpointSpec
