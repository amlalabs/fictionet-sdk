import QuicSatisfiable

/-!
# 0-RTT can be met, and binds

RFC 9000 7.4.1 and 17.2.3: a client resuming a connection sends its request
in a 0-RTT packet, checked against the transport parameters it remembered
from the earlier connection; the server accepts the 0-RTT data and keeps
every remembered limit; the client takes the handshake-only parameters from
the new handshake.

* `zero_rtt_sends`: the client's 0-RTT payload, the request "GET" on stream
  0, meets `PayloadSendOk` in a 0-RTT packet, and the limits it is checked
  against are the remembered ones (`ZeroRttSendCtxOk`).
* `server_accepts`: the server, which restored the remembered values and
  raises the connection data limit, may accept (`ZeroRttAcceptOk`).
* `handshake_only_ok`: the client uses the server's new ack_delay_exponent
  and the default max_ack_delay (`HandshakeOnlyParametersOk`).

And the rules bind:

* `updated_limit_fails`: a client that checks its 0-RTT frames against a
  MAX_DATA value it learned in this connection breaks `ZeroRttSendCtxOk`.
* `lowered_limit_fails`: a server that accepts 0-RTT while lowering the
  stream data limit breaks `ZeroRttAcceptOk`.
* `remembered_parameter_fails`: a client that keeps the remembered
  ack_delay_exponent breaks `HandshakeOnlyParametersOk`.
-/

namespace QuicSpec.ZeroRttSatisfiable

open QuicSpec QuicSpec.WireProofs QuicSpec.Satisfiable

/-- The transport parameters the client remembered with its session ticket
(7.4.1). -/
def remembered : ZeroRttLimits := ⟨2, 1000, 1000, 1000, 1000, 100, 100⟩

/-- The client writing a 0-RTT packet: no handshake complete yet, and the
limits of `remembered`. -/
def zeroCtx : SendCtx :=
  { clientCtx with pt := .zeroRtt, handshakeComplete := False, confirmed := False }

def frames : List Frame := [.stream 0 0 request true]

def payload : Bytes := frames.flatMap frameBytes

theorem fields : ∀ f ∈ frames, FieldsOk f := by
  intro f mem
  simp only [frames, List.mem_singleton] at mem
  subst mem
  simp [FieldsOk, request, varintMax, Wire.Varint.max]

/-- RFC 9000 7.4.1: the limits the client checks its 0-RTT frames against
are the remembered ones. -/
theorem remembered_limits : ZeroRttSendCtxOk remembered zeroCtx := by
  intro _
  refine ⟨rfl, rfl, fun s => ?_, fun d => ?_, rfl⟩
  · simp only [zeroCtx, clientCtx, remembered, ZeroRttLimits.streamData]
    split <;> simp
  · cases d <;> rfl

/-- RFC 9000 2.2, 3.1, 4.1, 7.4.1, 12.4, 17.2.3: the client's 0-RTT payload
meets every rule on sending it. -/
theorem zero_rtt_payload : PayloadSendOk zeroCtx clientSend frames payload := by
  refine ⟨?_, ?_, by simp [frames], ?_, frames_enc_exists fields⟩
  · refine ⟨by simp [zeroCtx, clientCtx, varintMax, Wire.Varint.max], fun _ => by
      simp [zeroCtx, clientCtx, varintMax, Wire.Varint.max], fun _ => by simp [zeroCtx, clientCtx],
      by simp [zeroCtx, clientCtx]⟩
  · refine ⟨?_, fun _ => by simp [clientSend], fun _ _ => rfl, by simp [clientSend]⟩
    simp only [clientSend]
    exact (sum_zero _).symm
  · refine .cons ?_ .nil
    refine ⟨by simp [Frame.PermittedIn, Frame.pkts, zeroCtx, clientCtx], ?_, ?_⟩
    · intro s hs
      simp only [Frame.streamId?, Option.some.injEq] at hs
      subst hs
      refine ⟨fun _ => by decide, fun h => by simp [zeroCtx, clientCtx, streamInitiator] at h,
        fun _ => ⟨by simp [RecvOnly, streamDir], by simp [clientSend], by simp [clientSend]⟩,
        fun h => h.elim⟩
    · simp only
      refine ⟨by simp [clientSend], by simp [clientSend], by
        simp [request, varintMax, Wire.Varint.max], by simp [zeroCtx, clientCtx, request], ?_,
        by simp [clientSend], fun _ => by simp [clientSend]⟩
      simp [SendState.advance, clientSend, zeroCtx, clientCtx, request]

theorem zero_rtt_sends :
    PayloadSendOk zeroCtx clientSend frames payload ∧ ZeroRttSendCtxOk remembered zeroCtx :=
  ⟨zero_rtt_payload, remembered_limits⟩

/-- The server's transport parameters of this handshake: the remembered
values, with a higher connection data limit. -/
def current : ZeroRttLimits := ⟨2, 4000, 1000, 1000, 1000, 100, 100⟩

/-- RFC 9000 7.4.1: the server restored the remembered values and lowers
none of them, so it may accept the 0-RTT data. -/
theorem server_accepts : ZeroRttAcceptOk (some remembered) current true :=
  fun _ => ⟨remembered, rfl, by simp [ZeroRttLimitsKept, remembered, current]⟩

/-- The server's handshake-only parameters: an ack_delay_exponent of 4, no
max_ack_delay, and its connection IDs and token. -/
def sent : HandshakeOnlyParameters :=
  ⟨some 4, none, some [1, 2, 3, 4], some [5, 6, 7, 8], none, none, some (List.replicate 16 9)⟩

/-- What the client uses: the server's values and the 25 ms default. -/
def used : HandshakeOnlyParameters :=
  ⟨some 4, some 25, some [1, 2, 3, 4], some [5, 6, 7, 8], none, none, some (List.replicate 16 9)⟩

/-- RFC 9000 7.4.1: "The client MUST use the server's new values in the
handshake instead; if the server does not provide new values, the default
values are used." -/
theorem handshake_only_ok : HandshakeOnlyParametersOk sent used :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9000 7.4.1, all three at once. -/
theorem zero_rtt_satisfiable :
    PayloadSendOk zeroCtx clientSend frames payload ∧ ZeroRttSendCtxOk remembered zeroCtx ∧
      ZeroRttAcceptOk (some remembered) current true ∧ HandshakeOnlyParametersOk sent used :=
  ⟨zero_rtt_payload, remembered_limits, server_accepts, handshake_only_ok⟩

/-! ## The rules bind -/

/-- RFC 9000 7.4.1: "it MUST NOT use updated values that it learns from the
server's updated transport parameters or from frames received in 1-RTT
packets": checking 0-RTT frames against a larger MAX_DATA breaks the rule. -/
theorem updated_limit_fails :
    ¬ ZeroRttSendCtxOk remembered { zeroCtx with peerMaxData := 4000 } := by
  intro h
  have := (h rfl).2.1
  simp [remembered] at this

/-- RFC 9000 7.4.1: "a server that accepts 0-RTT data MUST NOT set values for
the following parameters (Section 18.2) that are smaller than the remembered
values of the parameters": lowering initial_max_stream_data_bidi_remote and
accepting breaks the rule. -/
theorem lowered_limit_fails :
    ¬ ZeroRttAcceptOk (some remembered) ⟨2, 4000, 1000, 500, 1000, 100, 100⟩ true := by
  intro h
  obtain ⟨r, hr, kept⟩ := h rfl
  simp only [Option.some.injEq] at hr
  subst hr
  have := kept.2.2.2.1
  simp [remembered] at this

/-- RFC 9000 7.4.1: "A client MUST NOT use remembered values for the
following parameters: ack_delay_exponent, max_ack_delay,
initial_source_connection_id, original_destination_connection_id,
preferred_address, retry_source_connection_id, and stateless_reset_token.":
keeping the remembered
exponent 3 when the server sent 4 breaks the rule. -/
theorem remembered_parameter_fails :
    ¬ HandshakeOnlyParametersOk sent { used with ackDelayExponent := some 3 } := by
  rintro ⟨h, -⟩
  simp [sent] at h

#print axioms zero_rtt_satisfiable
#print axioms updated_limit_fails
#print axioms lowered_limit_fails
#print axioms remembered_parameter_fails

end QuicSpec.ZeroRttSatisfiable
