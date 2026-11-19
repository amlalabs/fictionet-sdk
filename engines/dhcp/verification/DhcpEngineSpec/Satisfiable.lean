import DhcpEngineSpec.Capacity
import DhcpEngineSpec.ClientCapacity
import DhcpEngineSpec.ClientOutputBound
import DhcpEngineSpec.Probes

/-! # A model of the DHCP codec and engine interfaces

A plain Lean model, not the Rust: it imports no translation. It shows
that every obligation of the protocol spec's `Dhcp.Interface` and the
engine spec's `Interface.ClientObligations` and
`Interface.ServerObligations` holds at once, with the specs' own
definitions:

* `decoder` is `Dhcp.decode` with the 'op' mismatch reported, and meets
  `Dhcp.DecoderCorrect`: `decode_error_violates` shows that every reason
  `decode` rejects with is a rule the payload breaks (`Dhcp.Violates`).
  With the protocol spec's `modelEncoder` it meets
  `Dhcp.Interface.CodecObligations` (`codec_obligations`).
* `client c` and `server c` take an allowed transition whenever an action
  is enabled, receive through `decoder` and send through the encoder.
  `dhcp_satisfiable` proves all three structures, for every
  configuration. This theorem does not yet discharge the separate protocol
  behavior contracts in `Behavior.lean`.

The step obligations assume a sound configuration and ask for a
transition only when one is enabled. The rest of the file shows they are
not vacuous: sound configurations exist (`dhcp_hypotheses`), and from
them concrete runs where the example's steps are computed exactly:

* client (`client_example_run`, `client_run_outputs`, `client_release`):
  INIT-REBOOT request, DHCPACK, address check, BOUND, RENEWING at T1,
  DHCPRELEASE; on the wire the DHCPACK is received from its bytes, a
  mismatched 'op' is dropped, and the DHCPREQUEST is sent as a correct
  datagram (`client_receives_ack`, `client_drops_bad_op`,
  `client_sent_request_correct`); every reachable state keeps the offer
  collection within `offerCapacity` (`client_capacity`);
* server (`server_example_run`, `server_run`, `server_release`): probe,
  DHCPOFFER, DHCPREQUEST, durable write with input refused meanwhile,
  DHCPACK, DHCPRELEASE; on the wire the DHCPDISCOVER is received from its
  bytes and each DHCPOFFER the run may send is sent as a correct datagram
  (`server_receives_discover`, `server_sends_offer`); every reachable
  state keeps the output bound (`server_capacity`).
-/

namespace DhcpEngineSpec.Satisfiable

open Dhcp (Bytes IPv4)


syntax "decsimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| decsimp []) =>
    `(tactic| simp only [↓reduceIte, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Except.error.injEq, reduceCtorEq, ne_eq, not_false_eq_true,
      not_true_eq_false] at h)
  | `(tactic| decsimp [$hs,*]) =>
    `(tactic| simp only [$hs,*, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Except.error.injEq, reduceCtorEq, ne_eq, not_false_eq_true,
      not_true_eq_false] at h)

theorem scanOverloaded_error {a : Dhcp.Area} {o e : Dhcp.Reject} {bytes : Bytes}
    (h : Dhcp.scanOverloaded a o bytes = .error e) : e = o ∧ (Dhcp.scan bytes).stop = .overrun := by
  unfold Dhcp.scanOverloaded at h
  dsimp only at h
  rcases hs : (Dhcp.scan bytes).stop with rest | _ | _ <;> simp only [hs, reduceCtorEq,
    Except.error.injEq] at h
  exact ⟨h.symm, rfl⟩

theorem messageType_decode {v : Bytes} {x : Dhcp.Value} (h : Dhcp.Kind.messageType.decode v = some x) :
    ∃ t, x = .messageType t := by
  unfold Dhcp.Kind.decode at h
  split at h
  · cases h
  · revert h
    cases Dhcp.MessageType.ofCode (Dhcp.byteAt v 0).toNat with
    | none => intro h; cases h
    | some t => intro h; cases h; exact ⟨t, rfl⟩

/-- The end of `decode`, after the overloaded fields are scanned: what it
does with the instances of the options field (`insts`), 'file' (`fi`) and
'sname' (`si`), for any reading `f` it builds from the message type. -/
def TailShape (insts fi si : List (UInt8 × Bytes)) (T : Except Dhcp.Reject Dhcp.Reading) : Prop :=
  ∃ f : Dhcp.MessageType → Dhcp.Reading, T =
    if ((fi ++ si).any fun p => p.1 == 52) = true then .error .overloadOutsideOptions
    else match Dhcp.collect (insts ++ fi ++ si) 53 with
      | none => .error .noMessageType
      | some v => match Dhcp.Kind.messageType.decode v with
        | some (.messageType t) => .ok (f t)
        | _ => .error .badMessageType

theorem tail_violates {b : Bytes} {fi si : List (UInt8 × Bytes)} {T : Except Dhcp.Reject Dhcp.Reading}
    {r : Dhcp.Reject} (hx : Dhcp.ExtraInsts b fi si) (hT : TailShape (Dhcp.optScan b).insts fi si T)
    (h : T = .error r) : Dhcp.Violates b r := by
  obtain ⟨f, rfl⟩ := hT
  by_cases h52 : ((fi ++ si).any fun p => p.1 == 52) = true
  · simp only [h52, ↓reduceIte, Except.error.injEq] at h
    subst h
    exact ⟨fi, si, hx, h52⟩
  simp only [h52, Bool.false_eq_true, ↓reduceIte] at h
  rcases hc : Dhcp.collect ((Dhcp.optScan b).insts ++ fi ++ si) 53 with _ | v
  · simp only [hc, Except.error.injEq] at h
    subst h
    exact ⟨fi, si, hx, hc⟩
  simp only [hc] at h
  rcases hk : Dhcp.Kind.messageType.decode v with _ | x
  · simp only [hk, Except.error.injEq] at h
    subst h
    exact ⟨fi, si, v, hx, hc, hk⟩
  obtain ⟨t, rfl⟩ := messageType_decode hk
  simp only [hk, reduceCtorEq] at h

theorem decode_error_violates {b : Bytes} {r : Dhcp.Reject} (h : Dhcp.decode b = .error r) :
    Dhcp.Violates b r := by
  unfold Dhcp.decode at h
  by_cases h1 : b.length < Dhcp.optionsOffset + 4
  · decsimp [h1]
    subst h
    simp only [Dhcp.Violates, Dhcp.lenOk]
    omega
  have hl : Dhcp.lenOk b := by simp only [Dhcp.lenOk]; omega
  by_cases h2 : 65507 < b.length
  · decsimp [h1, h2]
    subst h
    exact h2
  by_cases hop : (Dhcp.byteAt b 0).toNat = 1 ∨ (Dhcp.byteAt b 0).toNat = 2
  swap
  · have hop1 : (Dhcp.byteAt b 0).toNat ≠ 1 := fun e => hop (.inl e)
    have hop2 : (Dhcp.byteAt b 0).toNat ≠ 2 := fun e => hop (.inr e)
    decsimp [h1, h2]
    subst h
    exact ⟨hl, hop1, hop2⟩
  rcases hop with hop | hop <;> decsimp [h1, h2, hop] <;> clear hop
  all_goals
    by_cases h3 : 16 < (Dhcp.byteAt b 2).toNat
    · decsimp [h3]
      subst h
      exact ⟨hl, h3⟩
    by_cases h4 : Dhcp.slice b Dhcp.optionsOffset 4 ≠ Dhcp.cookie
    · decsimp [h3, h4]
      subst h
      exact ⟨hl, h4⟩
    decsimp [h3, h4]
    have hos : Dhcp.optScan b = Dhcp.scan (List.drop (Dhcp.optionsOffset + 4) b) := rfl
    rw [← hos] at h
    rcases hst : (Dhcp.optScan b).stop with rest | _ | _ <;> simp only [hst] at h
    rotate_left 2
    · decsimp []
      subst h
      exact ⟨hl, hst⟩
    all_goals
      have hnov : (Dhcp.optScan b).stop ≠ .overrun := by rw [hst]; simp
      rcases hov : Dhcp.overloadOf (Dhcp.optScan b).insts with e | ov <;> simp only [hov] at h
      · decsimp []
        subst h
        exact ⟨hl, hnov, e, hov⟩
      have hoi : Dhcp.OverloadIs b ov := ⟨hl, hnov, hov⟩
      revert h
      cases huf : Dhcp.usesFile ov <;> cases hus : Dhcp.usesSname ov <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        intro h
      · exact tail_violates ⟨ov, hoi, by simp [huf], by simp [hus]⟩ ⟨_, rfl⟩ h
      · split at h
        next err hss =>
          simp only [Except.error.injEq] at h
          subst h
          obtain ⟨rfl, hso⟩ := scanOverloaded_error hss
          exact ⟨ov, hoi, hus, hso⟩
        next ss hss =>
          exact tail_violates ⟨ov, hoi, by simp [huf], by simp [hus, hss]⟩ ⟨_, rfl⟩ h
      · split at h
        next err hfs =>
          simp only [Except.error.injEq] at h
          subst h
          obtain ⟨rfl, hso⟩ := scanOverloaded_error hfs
          exact ⟨ov, hoi, huf, hso⟩
        next fs hfs =>
          exact tail_violates ⟨ov, hoi, by simp [huf, hfs], by simp [hus]⟩ ⟨_, rfl⟩ h
      · split at h
        next err hfs =>
          simp only [Except.error.injEq] at h
          subst h
          obtain ⟨rfl, hso⟩ := scanOverloaded_error hfs
          exact ⟨ov, hoi, huf, hso⟩
        next fs hfs =>
          split at h
          next err hss =>
            simp only [Except.error.injEq] at h
            subst h
            obtain ⟨rfl, hso⟩ := scanOverloaded_error hss
            exact ⟨ov, hoi, hus, hso⟩
          next ss hss =>
            exact tail_violates ⟨ov, hoi, by simp [huf, hfs], by simp [hus, hss]⟩ ⟨_, rfl⟩ h

#print axioms decode_error_violates

/-! ## The codec

The decoder is the protocol's own reading `Dhcp.decode`: it accepts with
that reading, rejects an unreadable payload with the reason `decode`
gives (which the payload has, `decode_error_violates`), and reports an
'op' that disagrees with the message type as that deviation, the one the
engine's adapter must drop. The encoder is the protocol spec's own
`modelEncoder`. -/

/-- The decoder: `Dhcp.decode`, with `Dhcp.Deviation.opMismatch` reported
as an error. -/
def decoder : Dhcp.Interface.Decoder := fun b =>
  match Dhcp.decode b with
  | .ok rd => if Dhcp.Deviation.opMismatch ∈ rd.deviations then .error (.deviation .opMismatch)
    else .ok rd.msg
  | .error r => .error (.reject r)

theorem decoder_correct : Dhcp.DecoderCorrect decoder := by
  intro b
  unfold decoder
  cases hd : Dhcp.decode b with
  | ok rd =>
    by_cases hm : Dhcp.Deviation.opMismatch ∈ rd.deviations
    · simp only [hm, ↓reduceIte]
      exact ⟨rd, rfl, hm⟩
    · simp only [hm, ↓reduceIte]
      exact ⟨rd, rfl, rfl⟩
  | error r =>
    dsimp only
    exact ⟨fun rd h => (by cases h), decode_error_violates hd⟩

theorem decoder_rejectsOpMismatch : Interface.RejectsOpMismatch decoder := by
  intro b w h
  unfold decoder at h
  revert h
  cases hd : Dhcp.decode b with
  | ok rd =>
    by_cases hm : Dhcp.Deviation.opMismatch ∈ rd.deviations
    · simp only [hm, ↓reduceIte, reduceCtorEq, false_imp_iff]
    · simp only [hm, ↓reduceIte, Except.ok.injEq]
      intro h
      exact ⟨rd, hd, h, hm⟩
  | error r => simp only [reduceCtorEq, false_imp_iff]

/-- The protocol's codec obligations hold for `decoder` and the protocol
spec's `modelEncoder`. -/
theorem codec_obligations : Dhcp.Interface.CodecObligations decoder Dhcp.Interface.modelEncoder :=
  Dhcp.Interface.modelEncoder_obligations decoder decoder_correct

/-! ## The engines

Each engine runs over the spec state. Its step takes a transition the
spec allows whenever the action is enabled (the relations leave real
choices open: which acceptable offer, which reply among the packings
`Packed` allows). The adapter receives through `decoder` and sends through
the codec's encoder. -/

open Classical in
/-- The client step: an allowed transition when the action is enabled. -/
noncomputable def clientStep (c : ClientConfig) (r : Entropy) (s : ClientState)
    (a : ClientAction) : ClientObservation × ClientState :=
  if h : ∃ o t, ClientTransition c r s a o t then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (.consumed, s)

theorem clientStep_spec {c : ClientConfig} {r : Entropy} {s : ClientState} {a : ClientAction}
    (h : ∃ o t, ClientTransition c r s a o t) :
    ClientTransition c r s a (clientStep c r s a).1 (clientStep c r s a).2 := by
  simp only [clientStep, h, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec h)

open Classical in
/-- The client step as the Interface reports it: the observation of
`clientStep` when the action is enabled, a refusal (`none`) otherwise. -/
noncomputable def clientReport (c : ClientConfig) (r : Entropy) (s : ClientState)
    (a : ClientAction) : Option ClientObservation × ClientState :=
  ((if ∃ o t, ClientTransition c r s a o t then some (clientStep c r s a).1 else none),
    (clientStep c r s a).2)

theorem clientReport_enabled {c : ClientConfig} {r : Entropy} {s : ClientState}
    {a : ClientAction} (h : ∃ o t, ClientTransition c r s a o t) :
    clientReport c r s a = (some (clientStep c r s a).1, (clientStep c r s a).2) := by
  simp only [clientReport, h, ↓reduceIte]

theorem clientReport_refused {c : ClientConfig} {r : Entropy} {s : ClientState}
    {a : ClientAction} (h : ¬ ∃ o t, ClientTransition c r s a o t) :
    clientReport c r s a = (none, s) := by
  simp only [clientReport, clientStep, h, ↓reduceIte, ↓reduceDIte]

/-- The Interface step on an enabled action: its observation, with an
allowed transition. -/
theorem clientReport_spec {c : ClientConfig} {r : Entropy} {s : ClientState} {a : ClientAction}
    (h : ∃ o t, ClientTransition c r s a o t) :
    ∃ o, (clientReport c r s a).1 = some o ∧
      ClientTransition c r s a o (clientReport c r s a).2 := by
  rw [clientReport_enabled h]
  exact ⟨_, rfl, clientStep_spec h⟩

open Classical in
/-- The server step: an allowed transition when the action is enabled. -/
noncomputable def serverStep (c : ServerConfig) (r : Entropy) (s : ServerState)
    (a : ServerAction) : ServerObservation × ServerState :=
  if h : ∃ o t, ServerTransition c r s a o t then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (.consumed, s)

theorem serverStep_spec {c : ServerConfig} {r : Entropy} {s : ServerState} {a : ServerAction}
    (h : ∃ o t, ServerTransition c r s a o t) :
    ServerTransition c r s a (serverStep c r s a).1 (serverStep c r s a).2 := by
  simp only [serverStep, h, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec h)

open Classical in
/-- The server step as the Interface reports it: the observation of
`serverStep` when the action is enabled, a refusal (`none`) otherwise. -/
noncomputable def serverReport (c : ServerConfig) (r : Entropy) (s : ServerState)
    (a : ServerAction) : Option ServerObservation × ServerState :=
  ((if ∃ o t, ServerTransition c r s a o t then some (serverStep c r s a).1 else none),
    (serverStep c r s a).2)

theorem serverReport_enabled {c : ServerConfig} {r : Entropy} {s : ServerState}
    {a : ServerAction} (h : ∃ o t, ServerTransition c r s a o t) :
    serverReport c r s a = (some (serverStep c r s a).1, (serverStep c r s a).2) := by
  simp only [serverReport, h, ↓reduceIte]

theorem serverReport_refused {c : ServerConfig} {r : Entropy} {s : ServerState}
    {a : ServerAction} (h : ¬ ∃ o t, ServerTransition c r s a o t) :
    serverReport c r s a = (none, s) := by
  simp only [serverReport, serverStep, h, ↓reduceIte, ↓reduceDIte]

/-- The Interface step on an enabled action: its observation, with an
allowed transition. -/
theorem serverReport_spec {c : ServerConfig} {r : Entropy} {s : ServerState} {a : ServerAction}
    (h : ∃ o t, ServerTransition c r s a o t) :
    ∃ o, (serverReport c r s a).1 = some o ∧
      ServerTransition c r s a o (serverReport c r s a).2 := by
  rw [serverReport_enabled h]
  exact ⟨_, rfl, serverStep_spec h⟩

/-- A computed model step on an enabled action is what the Interface reports. -/
theorem serverReport_of_step {c : ServerConfig} {r : Entropy} {s u : ServerState}
    {a : ServerAction} {o : ServerObservation} (en : ∃ o t, ServerTransition c r s a o t)
    (h : serverStep c r s a = (o, u)) : serverReport c r s a = (some o, u) := by
  rw [serverReport_enabled en, h]

/-- A wire message for the client send `m` that has a conforming encoding. -/
def ClientEncodable (m : Message) (w : Dhcp.Message) : Prop :=
  Interface.ClientWire m w ∧ ∃ b, Dhcp.Conforms b w ∧ b.length ≤ 65507

open Classical in
/-- The client adapter's send: build the wire message, encode it. -/
noncomputable def clientSend (enc : Dhcp.Interface.Encoder) (x : Send) :
    Option Dhcp.Interface.Outgoing :=
  if h : ∃ w, ClientEncodable x.message w then
    (enc.encode 65507 false (Classical.choose h)).map fun b => ⟨b, x.dest.toWire⟩
  else none

/-- A wire message for the server reply `m` to `req` that has an encoding
meeting the reply's byte MUSTs. -/
def ServerEncodable (req : Dhcp.Message) (m : Message) (ws : Dhcp.Message × Dhcp.ServerSend) :
    Prop :=
  Interface.ReplyWire req m ws.1 ∧ Interface.serverSendOf req m = some ws.2 ∧
    (Dhcp.serverOptionRule ws.2 52).mustHold (ws.1.has 52) ∧
    ∃ b, Dhcp.Conforms b ws.1 ∧ Dhcp.ServerBytesMust ws.2 b

open Classical in
/-- The server adapter's send: build the wire reply, encode it for its
kind. -/
noncomputable def serverSend (enc : Dhcp.Interface.Encoder) (req : Dhcp.Message) (x : Send) :
    Option Dhcp.Interface.Outgoing :=
  if h : ∃ ws, ServerEncodable req x.message ws then
    (enc.reply (Classical.choose h).2 false (Classical.choose h).1).map fun b => ⟨b, x.dest.toWire⟩
  else none

/-- The server adapter's receive. -/
def serverReceive (dec : Dhcp.Interface.Decoder) (i : Interface.Inbound) : Option Received :=
  (Interface.receiveWith dec i.payload).map fun m => ⟨m, i.interfaceAddress, i.directUnicastPossible⟩

/-- The client implementation for `c`. -/
noncomputable def client (c : ClientConfig) : Interface.Client ClientState where
  start := {}
  step := clientReport c
  view := id
  receive := Interface.receiveWith decoder
  send := clientSend Dhcp.Interface.modelEncoder

/-- The server implementation for `c`. -/
noncomputable def server (c : ServerConfig) : Interface.Server ServerState where
  start := serverInitial
  step := serverReport c
  view := id
  receive := serverReceive decoder
  send := serverSend Dhcp.Interface.modelEncoder

theorem clientSend_sound {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hc : Dhcp.Interface.CodecObligations dec enc) {x : Send} {o : Dhcp.Interface.Outgoing}
    (h : clientSend enc x = some o) : Interface.ClientDatagram x.message x.dest o := by
  unfold clientSend at h
  split at h
  · rename_i hx
    obtain ⟨b, he, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Interface.clientDatagram_of_codec hc (Classical.choose_spec hx).1 he
  · cases h

theorem clientSend_complete {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hc : Dhcp.Interface.CodecObligations dec enc) {x : Send}
    (h : ∃ o, Interface.ClientDatagram x.message x.dest o) : (clientSend enc x).isSome := by
  obtain ⟨o, w, hw, hcf, _⟩ := h
  have hlen : o.payload.length ≤ 65507 := by
    obtain ⟨rd, hd, _, _⟩ := hcf
    exact Dhcp.Interface.decode_length hd
  have hx : ∃ w, ClientEncodable x.message w := ⟨w, hw, o.payload, hcf, hlen⟩
  unfold clientSend
  simp only [hx, ↓reduceDIte, Option.isSome_map]
  exact hc.encodeComplete _ _ _ (Classical.choose_spec hx).2

theorem serverSend_sound {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hc : Dhcp.Interface.CodecObligations dec enc) {req : Dhcp.Message} {x : Send}
    {o : Dhcp.Interface.Outgoing} (h : serverSend enc req x = some o) :
    Interface.ServerDatagram req x.message x.dest o := by
  unfold serverSend at h
  split at h
  · rename_i hx
    obtain ⟨b, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have hs := Classical.choose_spec hx
    exact Interface.serverDatagram_of_codec hc hs.1 hs.2.1 hs.2.2.1 he
  · cases h

theorem serverSend_complete {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hc : Dhcp.Interface.CodecObligations dec enc) {req : Dhcp.Message} {x : Send}
    (h : ∃ o, Interface.ServerDatagram req x.message x.dest o) : (serverSend enc req x).isSome := by
  obtain ⟨o, w, s, hw, hs, h52, hcf, hbm, _, _⟩ := h
  have hx : ∃ ws, ServerEncodable req x.message ws := ⟨(w, s), hw, hs, h52, o.payload, hcf, hbm⟩
  unfold serverSend
  simp only [hx, ↓reduceDIte, Option.isSome_map]
  exact hc.replyComplete _ _ _ (Classical.choose_spec hx).2.2.2

/-- Every obligation of the client, for every configuration. -/
theorem client_obligations (c : ClientConfig) : Interface.ClientObligations c (client c) where
  start := rfl
  step := fun _ _ _ _ _ _ _ en => clientReport_spec en
  refuse := fun _ _ r st a _ _ hn => by
    show (clientReport c r st a).1 = none ∧ (clientReport c r st a).2 = st
    rw [clientReport_refused (s := st) hn]
    exact ⟨rfl, rfl⟩
  supportsRealistic := fun _ _ => trivial
  admitsRealistic := fun _ _ _ _ _ _ _ _ => trivial
  receiveSound := (Interface.receiveWith_obligations decoder_correct decoder_rejectsOpMismatch).1
  receiveConforming :=
    (Interface.receiveWith_obligations decoder_correct decoder_rejectsOpMismatch).2
  sendSound := fun _ _ h => clientSend_sound codec_obligations h
  sendComplete := fun _ h => clientSend_complete codec_obligations h

/-- Every obligation of the server, for every configuration. -/
theorem server_obligations (c : ServerConfig) : Interface.ServerObligations c (server c) where
  start := fun _ _ _ _ => rfl
  step := fun _ _ _ _ _ _ _ _ _ _ _ _ en => serverReport_spec en
  refuse := fun _ _ r _ _ _ st a _ _ _ _ hn => by
    show (serverReport c r st a).1 = none ∧ (serverReport c r st a).2 = st
    rw [serverReport_refused (s := st) hn]
    exact ⟨rfl, rfl⟩
  supportsRealistic := fun _ _ => trivial
  restoresRealistic := fun _ _ _ _ _ => trivial
  admitsRealistic := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  receiveSound := by
    intro i x h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(Interface.receiveWith_obligations decoder_correct decoder_rejectsOpMismatch).1 _ _ hm,
      rfl, rfl⟩
  receiveConforming := by
    intro i w m hc hw
    show serverReceive decoder i = _
    unfold serverReceive
    rw [(Interface.receiveWith_obligations decoder_correct decoder_rejectsOpMismatch).2 _ _ _ hc hw]
    rfl
  sendSound := fun _ _ _ h => serverSend_sound codec_obligations h
  sendComplete := fun _ _ h => serverSend_complete codec_obligations h

/-! ## The obligations are not vacuous

`ClientObligations.step` and `ServerObligations.step` assume a sound
configuration (and, for the server, a sound restored database), and ask
for an allowed transition only when one is enabled. Below: sound
configurations exist, and from them concrete runs where the example
engines do the work, each step computed exactly. -/

/-- RFC 2131 §4.1: the recommended backoff meets the backoff MUST. -/
theorem recommendedBackoff_sound : BackoffSound recommendedBackoff :=
  ClientCapacity.recommended_sound

/-- RFC 2131 §4.1: the recommended backoff meets the SHOULD from 4 s. -/
theorem recommendedBackoff_recommended : BackoffRecommended 4000 recommendedBackoff :=
  ClientCapacity.recommended_interval

/-- An Ethernet client with the RFC defaults, no stored settings, that
accepts the first offer at once. -/
def exampleClient : ClientConfig where
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  clientId := none
  prl := none
  vendorClass := none
  requestedIp := none
  requestedLease := none
  knownServer := none
  maximumSize := 576
  canReceiveUnconfiguredUnicast := false
  defaults := []
  recognizedVendors := []
  acceptableServers := none
  requiredOfferParameters := []
  minimumOfferLease := .seconds 0
  collectMilliseconds := 0
  requestAttempts := 4
  rebootFallback := false

theorem exampleClient_sound : exampleClient.Sound := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, recommendedBackoff_sound,
    recommendedBackoff_recommended, by decide, ?_, ?_, by decide⟩
  · intro id h; cases h
  · intro p h; cases h

/-- Fixed entropy: every word and every bounded draw. -/
def exampleEntropy : Entropy where
  word := fun _ => 0x12345678
  bounded := fun _ _ => ⟨0, Nat.succ_pos _⟩

/-- One server on 192.0.2.1 with one address, 192.0.2.10, to lend on its
own subnet, probing before it offers. -/
def exampleServer : ServerConfig where
  addresses := [0xc0000201]
  pools := [{
    network := 0xc0000200
    mask := 0xffffff00
    addresses := [0xc000020a]
    defaultLease := .seconds 3600
    maximumLease := .seconds 7200 }]
  interfacePools := [(0xc0000201, 0)]
  relayPools := []
  reachableIdentifiers := [(0, [0xc0000201])]
  registeredClients := none
  addressOverrides := []
  probesDisabled := []
  renewalAuthority := []
  offerMilliseconds := 60000
  explicitDefaults := []
  recognizesHostParameter := fun _ => false
  clientParameters := []
  classParameters := []
  subnetParameters := []

theorem exampleServer_sound : exampleServer.Sound := by
  simp [ServerConfig.Sound, exampleServer, Dhcp.durLe, onSubnet]

theorem empty_database_sound : DatabaseSound 0 [] [] := by
  simp [DatabaseSound]

/-- The example server configuration fits a machine (decision 1). -/
theorem exampleServer_fits : exampleServer.Fits := by
  simp [ServerConfig.Fits, exampleServer, Interface.ListFits, Pool.Fits, Interface.DurationFits,
    Interface.ParametersFit]

/-- The empty restored database fits a machine (decision 1). -/
theorem empty_database_fits : Interface.DatabaseFits 0 [] [] := by
  simp [Interface.DatabaseFits, Interface.ListFits, Interface.ExpiriesFit]

/-! ### Computing the client's steps

A pump at a state with no due timer does nothing. A due timer of a kind
with one rule takes that rule. -/

theorem clientStep_eq {c : ClientConfig} {r : Entropy} {s : ClientState} {a : ClientAction}
    {o : ClientObservation} {u : ClientState} (hex : ClientTransition c r s a o u)
    (huniq : ∀ o' u', ClientTransition c r s a o' u' → o' = o ∧ u' = u) :
    clientStep c r s a = (o, u) := by
  obtain ⟨h1, h2⟩ := huniq _ _ (clientStep_spec ⟨o, u, hex⟩)
  exact Prod.ext h1 h2

/-- The Interface step of an enabled action reports the step's
observation. -/
theorem clientReport_of_step {c : ClientConfig} {r : Entropy} {s : ClientState}
    {a : ClientAction} {o : ClientObservation} {u : ClientState}
    (hex : ClientTransition c r s a o u) (h : clientStep c r s a = (o, u)) :
    clientReport c r s a = (some o, u) := by
  rw [clientReport_enabled ⟨o, u, hex⟩, h]

theorem timer_none {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : timerKind c s = none) : ¬ ClientTimer c r s t := by
  intro ht
  cases ht <;> simp_all

theorem pump_none {c : ClientConfig} {r : Entropy} {s u : ClientState}
    (h : timerKind c s = none) : ClientPump c r s u ↔ u = s := by
  constructor
  · intro hp
    cases hp with
    | done => rfl
    | full => rfl
    | step ht _ => exact absurd ht (timer_none h)
  · rintro rfl
    exact .done _ h

theorem pump_timer {c : ClientConfig} {r : Entropy} {s t u : ClientState}
    (ht : ClientTimer c r s t) (room : ClientOutputRoom c s)
    (huniq : ∀ t', ClientTimer c r s t' → t' = t) :
    ClientPump c r s u ↔ ClientPump c r t u := by
  constructor
  · intro hp
    cases hp with
    | done _ h => exact absurd ht (timer_none h)
    | full _ h _ _ => exact absurd room h
    | step ht' hp => rw [huniq _ ht'] at hp; exact hp
  · exact fun hp => .step ht hp

theorem timer_start {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (hk : timerKind c s = some .start) (room : ClientOutputRoom c s) :
    ClientTimer c r s t ↔ t = startClient c r s := by
  constructor
  · intro ht
    cases ht <;> simp_all
  · rintro rfl
    exact .start _ hk room

theorem timer_renew {c : ClientConfig} {r : Entropy} {s t : ClientState} {l : Lease}
    (hk : timerKind c s = some .renew) (hl : s.lease = some l) :
    ClientTimer c r s t → t = beginRenewal c r s l false := by
  intro ht
  cases ht <;> simp_all

/-! ### A client run: INIT-REBOOT to BOUND, then RENEWING at T1

RFC 2131 §3.2 and §4.4.2: the client boots with a saved lease on
192.0.2.10 from the server 192.0.2.1, broadcasts a DHCPREQUEST at once,
takes the DHCPACK, checks the address (§4.4.1), binds, and at T1 (half
the 3600 s lease, §4.4.5) sends a renewing DHCPREQUEST. Each step below
is the example's own step, computed. -/

/-- The lease the client saved before the reboot. -/
def savedLease : Lease where
  configuration := ⟨0xc000020a, [], 0, [], []⟩
  server := 0xc0000201
  origin := 0
  t1 := some 1800000
  t2 := some 3150000
  expires := some 3600000

/-- After the boot command, before its timers run. -/
def cBooted : ClientState := bootClient exampleEntropy {} (some savedLease)

/-- INIT-REBOOT's DHCPREQUEST is out: REBOOTING. -/
def cRebooting : ClientState := startClient exampleClient exampleEntropy cBooted

/-- The INIT-REBOOT DHCPREQUEST (RFC 2131 Table 5): broadcast, 'requested IP
address' set, no server identifier, 'ciaddr' zero. -/
def rebootRequest : Send where
  message := {
    msgType := .request
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    broadcast := true
    requestedIp := some 0xc000020a
    maximumSize := some 576 }
  dest := { srcIp := some 0, dstIp := 0xffffffff, dstPort := 67, linkBroadcast := true }

/-- After the request is drained. -/
def cDrained : ClientState := { cRebooting with outputs := [] }

/-- The server's DHCPACK (RFC 2131 Table 3). -/
def ackMessage : Message where
  msgType := .ack
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0x12345678
  yiaddr := 0xc000020a
  serverId := some 0xc0000201
  leaseTime := some (.seconds 3600)

/-- The lease the client takes from the ACK, before the probe. -/
def candidateLease : Lease :=
  fuzzLease ackMessage exampleEntropy cDrained.entropyIndex
    { savedLease with configuration := configured exampleClient ackMessage }

/-- The ACK is taken: the address is being checked. -/
def cChecking : ClientState := acceptAck exampleClient exampleEntropy cDrained ackMessage savedLease

/-- The check came back clear: BOUND. -/
def cBound : ClientState := bindClient exampleClient cChecking candidateLease

/-- T1 reached: RENEWING. -/
def cRenewing : ClientState :=
  beginRenewal exampleClient exampleEntropy { cBound with now := cBound.now + 1800000 }
    candidateLease false

theorem cBooted_due : timerKind exampleClient cBooted = some .start := by decide
theorem cRebooting_quiet : timerKind exampleClient cRebooting = none := by decide
theorem cRebooting_outputs : cRebooting.outputs = [.send rebootRequest] := by decide
theorem cDrained_quiet : timerKind exampleClient cDrained = none := by decide
theorem ack_lease : leaseFrom cDrained.requestAt ackMessage = some savedLease := by decide
theorem cChecking_quiet : timerKind exampleClient cChecking = none := by decide
theorem cChecking_candidate : cChecking.candidate = some ⟨candidateLease⟩ := by decide
theorem candidateLease_address : candidateLease.configuration.address = 0xc000020a := by decide
theorem cBound_quiet : timerKind exampleClient cBound = none := by decide
theorem cRenewing_quiet : timerKind exampleClient cRenewing = none := by decide

theorem cBound_lease : cBound.lease = some candidateLease := by decide
theorem candidateLease_timers : candidateLease.t1 = some 1800000 ∧
    candidateLease.t2 = some 3150000 ∧ candidateLease.expires = some 3600000 := by decide

theorem cBound_at_t1 :
    timerKind exampleClient { cBound with now := cBound.now + 1800000 } = some .renew := by decide

theorem h_start_quiet : timerKind exampleClient ({} : ClientState) = none := by decide
theorem h_ack_actionable : actionable exampleClient cDrained ackMessage = true := by decide
theorem h_drained_phase : cDrained.phase = .rebooting := by decide

theorem boot_allowed : ClientTransition exampleClient exampleEntropy {}
    (.command (.boot (some savedLease))) .consumed cRebooting :=
  .step (.boot (.done _ h_start_quiet) rfl (by decide))
    (.step (.start _ cBooted_due (by decide)) (.done _ cRebooting_quiet))

theorem drain_allowed : ClientTransition exampleClient exampleEntropy cRebooting .drain
    (.output (some (.send rebootRequest))) cDrained :=
  .step (.drain _ _ [] cRebooting_outputs) (.done _ cDrained_quiet)

theorem ack_allowed : ClientTransition exampleClient exampleEntropy cDrained
    (.receive ackMessage) .consumed cChecking :=
  .step (.receive (.done _ cDrained_quiet) (by decide)
    (.ack _ _ _ h_ack_actionable (by rw [h_drained_phase]; decide)
      (by rw [h_drained_phase]; decide) rfl ack_lease))
    (.done _ cChecking_quiet)

theorem probe_allowed : ClientTransition exampleClient exampleEntropy cChecking
    (.probe 0xc000020a .clear) .consumed cBound :=
  .step (.clear (.done _ cChecking_quiet) cChecking_candidate candidateLease_address (by decide))
    (.done _ cBound_quiet)

theorem tick_allowed : ClientTransition exampleClient exampleEntropy cBound
    (.tick 1800000) .consumed cRenewing :=
  .step (.tick (.current
    (.step (.renew _ _ cBound_at_t1 cBound_lease) (.done _ cRenewing_quiet))))
    (.done _ cRenewing_quiet)

theorem client_boot :
    clientStep exampleClient exampleEntropy {} (.command (.boot (some savedLease))) =
      (.consumed, cRebooting) := by
  apply clientStep_eq boot_allowed
  intro o u h
  cases h with
  | step op pump =>
    cases op with
    | boot p _ _ =>
      rw [pump_none h_start_quiet] at p
      subst p
      change ClientPump _ _ cBooted u at pump
      rw [pump_timer (.start _ cBooted_due (by decide) : ClientTimer _ _ cBooted cRebooting)
          (by decide) (fun t h => (timer_start cBooted_due (by decide)).1 h)] at pump
      change ClientPump _ _ cRebooting u at pump
      rw [pump_none cRebooting_quiet] at pump
      exact ⟨rfl, pump⟩
    | busy p full =>
      rw [pump_none h_start_quiet] at p
      subst p
      exact absurd (by decide) full

theorem client_drain :
    clientStep exampleClient exampleEntropy cRebooting .drain =
      (.output (some (.send rebootRequest)), cDrained) := by
  apply clientStep_eq drain_allowed
  intro o u h
  cases h with
  | step op pump =>
    cases op with
    | drainEmpty he => rw [cRebooting_outputs] at he; cases he
    | drain o rest he =>
      rw [cRebooting_outputs] at he
      cases he
      exact ⟨rfl, (pump_none cDrained_quiet).1 pump⟩

theorem client_ack :
    clientStep exampleClient exampleEntropy cDrained (.receive ackMessage) =
      (.consumed, cChecking) := by
  apply clientStep_eq ack_allowed
  intro o u h
  cases h with
  | step op pump =>
    cases op with
    | fullReceive p hfull =>
      rw [pump_none cDrained_quiet] at p
      subst p
      exact absurd (by decide) hfull
    | receive p _ hs =>
      rw [pump_none cDrained_quiet] at p
      subst p
      cases hs with
      | discard hd => rw [h_ack_actionable] at hd; cases hd
      | offer _ hp => rw [h_drained_phase] at hp; cases hp
      | inform _ hp => rw [h_drained_phase] at hp; cases hp
      | nak _ _ _ hm => cases hm
      | ack l _ _ _ _ hl =>
        rw [ack_lease] at hl
        cases hl
        exact ⟨rfl, (pump_none cChecking_quiet).1 pump⟩

theorem client_probe :
    clientStep exampleClient exampleEntropy cChecking (.probe 0xc000020a .clear) =
      (.consumed, cBound) := by
  apply clientStep_eq probe_allowed
  intro o u h
  cases h with
  | step op pump =>
    cases op with
    | clear p hc ha _ =>
      rw [pump_none cChecking_quiet] at p
      subst p
      rw [cChecking_candidate] at hc
      cases hc
      exact ⟨rfl, (pump_none cBound_quiet).1 pump⟩
    | fullProbe p _ _ full =>
      rw [pump_none cChecking_quiet] at p
      subst p
      exact absurd (by decide) full
    | staleProbe p hst =>
      rw [pump_none cChecking_quiet] at p
      subst p
      exact absurd candidateLease_address (hst _ cChecking_candidate)

theorem client_tick :
    clientStep exampleClient exampleEntropy cBound (.tick 1800000) = (.consumed, cRenewing) := by
  have ht : ClientTimer exampleClient exampleEntropy { cBound with now := cBound.now + 1800000 }
      cRenewing := .renew _ _ cBound_at_t1 cBound_lease
  have huniq : ∀ t, ClientTimer exampleClient exampleEntropy
      { cBound with now := cBound.now + 1800000 } t → t = cRenewing :=
    fun t h => timer_renew cBound_at_t1 cBound_lease h
  apply clientStep_eq tick_allowed
  intro o u h
  cases h with
  | step op pump =>
    cases op with
    | tick ha =>
      cases ha with
      | current ha' =>
        rw [pump_timer ht (by decide) huniq, pump_none cRenewing_quiet] at ha'
        subst ha'
        exact ⟨rfl, (pump_none cRenewing_quiet).1 pump⟩

/-- What the run does: a broadcast INIT-REBOOT request; on the ACK an ARP
probe of the address with sender IP 0 (RFC 2131 §4.4.1); on a clear probe
BOUND with the lease, a notice and an announcement; at T1 a DHCPREQUEST
unicast from the address to the server, with 'ciaddr' set (Table 5). -/
theorem client_run_outputs :
    cChecking.outputs = [.checkAddress 0xc000020a 0 [2, 0, 0, 0, 0, 1]] ∧
    cBound.phase = .bound ∧
    cBound.outputs = [.checkAddress 0xc000020a 0 [2, 0, 0, 0, 0, 1],
      .notice (.initialized candidateLease.configuration),
      .announceAddress 0xc000020a [2, 0, 0, 0, 0, 1]] ∧
    cRenewing.phase = .renewing ∧
    cRenewing.outputs.getLast? = some (.send {
      message := {
        msgType := .request
        htype := 1
        hwAddr := [2, 0, 0, 0, 0, 1]
        xid := 0x12345678
        secs := 0
        ciaddr := 0xc000020a
        maximumSize := some 576 }
      dest := { srcIp := some 0xc000020a, dstIp := 0xc0000201, dstPort := 67 } }) := by
  decide

/-- The example client's run from its start: each step is the one
computed above, and together they are an accepted client execution. -/
theorem client_example_run :
    let impl := client exampleClient
    impl.step exampleEntropy impl.start (.command (.boot (some savedLease))) =
      (some .consumed, cRebooting) ∧
    impl.step exampleEntropy cRebooting .drain =
      (some (.output (some (.send rebootRequest))), cDrained) ∧
    impl.step exampleEntropy cDrained (.receive ackMessage) = (some .consumed, cChecking) ∧
    impl.step exampleEntropy cChecking (.probe 0xc000020a .clear) = (some .consumed, cBound) ∧
    impl.step exampleEntropy cBound (.tick 1800000) = (some .consumed, cRenewing) ∧
    ClientRun exampleClient exampleEntropy
      [.command (.boot (some savedLease)), .drain, .receive ackMessage,
        .probe 0xc000020a .clear, .tick 1800000]
      [.consumed, .output (some (.send rebootRequest)), .consumed, .consumed, .consumed]
      cRenewing :=
  ⟨clientReport_of_step boot_allowed client_boot, clientReport_of_step drain_allowed client_drain,
    clientReport_of_step ack_allowed client_ack, clientReport_of_step probe_allowed client_probe,
    clientReport_of_step tick_allowed client_tick,
    .append (.append (.append (.append (.append (.nil exampleClient_sound) boot_allowed)
      drain_allowed) ack_allowed) probe_allowed) tick_allowed⟩

#print axioms client_example_run
#print axioms client_run_outputs

/-! ### The client on the wire

Checks of a decoded wire message, run over all 256 option codes, and
their soundness. They let a concrete payload be shown to be a correct
datagram by evaluation. -/

/-- `Interface.ReadsAll`, checked code by code. -/
def readsAllB (w : Dhcp.Message) : Bool :=
  (List.range 256).all fun n =>
    let c := UInt8.ofNat n
    !(w.has c) || c == 52 || c == 53 || c == 55 || c == 60 || c == 61 || (w.value c).isSome

theorem readsAll_of {w : Dhcp.Message} (h : readsAllB w = true) : Interface.ReadsAll w := by
  intro c hc
  have := List.all_eq_true.1 h c.toNat (List.mem_range.2 c.toNat_lt)
  simp only [UInt8.ofNat_toNat, hc, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at this
  rcases this with ((((h52 | h53) | h55) | h60) | h61) | hv
  · exact .inl h52
  · exact .inr (.inl h53)
  · exact .inr (.inr (.inl h55))
  · exact .inr (.inr (.inr (.inl h60)))
  · exact .inr (.inr (.inr (.inr (.inl h61))))
  · exact .inr (.inr (.inr (.inr (.inr hv))))

/-- `Dhcp.Interface.TextNulFree`, checked code by code. -/
def textNulFreeB (w : Dhcp.Message) : Bool :=
  (List.range 256).all fun n =>
    match Dhcp.kindOf (UInt8.ofNat n), w.opts (UInt8.ofNat n) with
    | some (.text true), some v => v.getLast? != some 0
    | _, _ => true

theorem textNulFree_of {w : Dhcp.Message} (h : textNulFreeB w = true) :
    Dhcp.Interface.TextNulFree w := by
  intro c v hk hv
  have := List.all_eq_true.1 h c.toNat (List.mem_range.2 c.toNat_lt)
  simp only [UInt8.ofNat_toNat, hk, hv, bne_iff_ne, ne_eq] at this
  exact this

/-- A payload checked to be a correct datagram for the client send `m`. -/
def clientCheck (m : Message) (b : Bytes) : Bool :=
  match Dhcp.decode b with
  | .ok rd => decide (rd.deviations = []) && decide (Interface.ofWire rd.msg = some m) &&
      readsAllB rd.msg && textNulFreeB rd.msg && decide (rd.msg.op = .bootRequest) &&
      decide (rd.msg.hops = 0) && decide (rd.msg.reservedFlags = 0) &&
      decide (rd.msg.hlen.toNat = m.hwAddr.length)
  | .error _ => false

theorem clientDatagram_of_check {m : Message} {d : Dest} {b : Bytes} (h : clientCheck m b = true) :
    Interface.ClientDatagram m d ⟨b, d.toWire⟩ := by
  unfold clientCheck at h
  split at h
  · rename_i rd hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hdev, hw⟩, hr⟩, ht⟩, hop⟩, hhops⟩, hres⟩, hlen⟩ := h
    exact ⟨rd.msg, ⟨⟨m.parameters, hw, .refl _⟩, readsAll_of hr, textNulFree_of ht, hop, hhops,
      hres, hlen⟩, ⟨rd, hd, rfl, hdev⟩, rfl⟩
  · cases h

/-- The fixed header of an Ethernet payload: 'op', the transaction, the
broadcast bit, 'yiaddr' and 'chaddr' 02:00:00:00:00:01 (RFC 2131 Figure 1). -/
def ethernetPayload (op : UInt8) (broadcast : Bool) (yiaddr : Bytes) (options : Bytes) : Bytes :=
  [op, 1, 6, 0, 0x12, 0x34, 0x56, 0x78, 0, 0, if broadcast then 128 else 0, 0] ++
  List.replicate 4 0 ++ yiaddr ++ List.replicate 8 0 ++
  [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0 ++ List.replicate 192 0 ++ Dhcp.cookie ++ options

/-- The server's DHCPACK on the wire: message type 5, server identifier
192.0.2.1, lease time 3600 s. -/
def ackPayload : Bytes :=
  ethernetPayload 2 false [192, 0, 2, 10] [53, 1, 5, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16, 255]

/-- The same DHCPACK with 'op' BOOTREQUEST (RFC 2131 §3). -/
def ackPayloadBadOp : Bytes :=
  ethernetPayload 1 false [192, 0, 2, 10] [53, 1, 5, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16, 255]

/-- The INIT-REBOOT DHCPREQUEST on the wire. -/
def rebootRequestPayload : Bytes :=
  ethernetPayload 1 true [0, 0, 0, 0] [53, 1, 3, 50, 4, 192, 0, 2, 10, 57, 2, 2, 64, 255]

/-- The client receives the DHCPACK the run takes from its bytes. -/
theorem client_receives_ack : (client exampleClient).receive ackPayload = some ackMessage := by
  decide +kernel

/-- An 'op' that disagrees with the message type is dropped. -/
theorem client_drops_bad_op : (client exampleClient).receive ackPayloadBadOp = none := by
  decide +kernel

/-- The DHCPREQUEST the run drains is sent as a correct datagram. -/
theorem rebootRequest_datagram :
    Interface.ClientDatagram rebootRequest.message rebootRequest.dest
      ⟨rebootRequestPayload, rebootRequest.dest.toWire⟩ :=
  clientDatagram_of_check (by decide +kernel)

theorem client_sends_request : ((client exampleClient).send rebootRequest).isSome :=
  clientSend_complete codec_obligations ⟨_, rebootRequest_datagram⟩

/-- Whatever the client sends for it is a correct datagram for it. -/
theorem client_sent_request_correct :
    ∃ o, (client exampleClient).send rebootRequest = some o ∧
      Interface.ClientDatagram rebootRequest.message rebootRequest.dest o := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 client_sends_request
  exact ⟨o, ho, (client_obligations exampleClient).sendSound _ _ ho⟩

#print axioms client_receives_ack
#print axioms client_drops_bad_op
#print axioms client_sent_request_correct

/-! ### A server run: DHCPDISCOVER, probe, DHCPOFFER, DHCPREQUEST, durable
write, DHCPACK

RFC 2131 §3.1 and §4.3: the server probes the address before it offers
it, offers it on a clear probe, commits the lease on the DHCPREQUEST and
sends the DHCPACK only after the write completes; meanwhile it refuses
new input (busy). The relations leave the DHCPOFFER's message option and
the DHCPACK's advertised lease open, so those steps are stated as what
every allowed choice does. -/

theorem serverStep_eq {c : ServerConfig} {r : Entropy} {s : ServerState} {a : ServerAction}
    {o : ServerObservation} {u : ServerState} (hex : ServerTransition c r s a o u)
    (huniq : ∀ o' u', ServerTransition c r s a o' u' → o' = o ∧ u' = u) :
    serverStep c r s a = (o, u) := by
  obtain ⟨h1, h2⟩ := huniq _ _ (serverStep_spec ⟨o, u, hex⟩)
  exact Prod.ext h1 h2

theorem serverStep_all {c : ServerConfig} {r : Entropy} {s : ServerState} {a : ServerAction}
    {P : ServerObservation → ServerState → Prop} (hex : ∃ o u, ServerTransition c r s a o u)
    (hall : ∀ o u, ServerTransition c r s a o u → P o u) :
    P (serverStep c r s a).1 (serverStep c r s a).2 :=
  hall _ _ (serverStep_spec hex)

/-- The client's DHCPDISCOVER, as the server receives it on 192.0.2.1. -/
def discoverReceived : Received where
  message := {
    msgType := .discover
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    broadcast := true
    maximumSize := some 576 }
  interfaceAddress := 0xc0000201

/-- The client's DHCPREQUEST in SELECTING (RFC 2131 Table 5). -/
def requestReceived : Received where
  message := {
    msgType := .request
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    broadcast := true
    serverId := some 0xc0000201
    requestedIp := some 0xc000020a
    maximumSize := some 576 }
  interfaceAddress := 0xc0000201

def sv0 : ServerState := serverInitial 0 [] []

/-- The address is being checked before the offer (RFC 2131 §3.1 step 2). -/
def svChecking : ServerState :=
  { serverTick sv0 0 with
    checks := ⟨discoverReceived.message, 0xc0000201, true, 0, 0xc000020a⟩ ::
      (serverTick sv0 0).checks.filter (fun old => old.address != 0xc000020a)
    outputs := (serverTick sv0 0).outputs ++ [.checkAddress 0xc000020a] }

theorem server_discover :
    serverStep exampleServer exampleEntropy sv0 (.receive discoverReceived) =
      (.consumed, svChecking) := by
  have hpool : receivePool exampleServer discoverReceived = some 0 := by decide
  have haddr : offerAddresses exampleServer (serverTick sv0 0) discoverReceived.message 0 =
      [0xc000020a] := by decide
  have hnob : bindingFor (serverTick sv0 0) (clientKey discoverReceived.message) = none := by
    decide
  apply serverStep_eq (.receive (.discoverProbe _ _ 0 0xc000020a rfl rfl hpool
    (by rw [haddr]; exact List.mem_singleton.2 rfl) (by decide) (by decide)) rfl (by decide))
  intro o u h
  cases h with
  | receive hr _ _ =>
    cases hr with
    | allocationFull _ full =>
      exact absurd (show OfferRoom exampleServer (serverTick sv0 0)
        discoverReceived.message from .inr (by decide)) full
    | discoverProbe pool a _ _ hp ha _ _ =>
      rw [hpool] at hp
      cases hp
      rw [haddr, List.mem_singleton] at ha
      subst ha
      exact ⟨rfl, rfl⟩
    | _ =>
      all_goals (exfalso; try simp only [hpool, hnob, Option.some.injEq, Option.any_none] at *)
      all_goals (subst_vars; simp_all +decide)
  | busyReceive _ hs => exact absurd rfl hs
  | fullReceive _ hf => exact absurd (show ServerRoom exampleServer sv0 by decide) hf


theorem discover_allowed : ServerTransition exampleServer exampleEntropy sv0
    (.receive discoverReceived) .consumed svChecking :=
  .receive (.discoverProbe _ _ 0 0xc000020a rfl rfl (by decide) (by decide) (by decide) (by decide))
    rfl (by decide)

def svCheckDrained : ServerState := { svChecking with outputs := [] }

theorem svChecking_outputs : svChecking.outputs = [.checkAddress 0xc000020a] := by decide

theorem drainCheck_allowed : ServerTransition exampleServer exampleEntropy svChecking .drain
    (.output (some (.checkAddress 0xc000020a))) svCheckDrained :=
  .drain _ _ [] svChecking_outputs (fun _ _ h => by cases h)

theorem server_drain_check :
    serverStep exampleServer exampleEntropy svChecking .drain =
      (.output (some (.checkAddress 0xc000020a)), svCheckDrained) := by
  apply serverStep_eq drainCheck_allowed
  intro o u h
  cases h with
  | drainEmpty he => rw [svChecking_outputs] at he; cases he
  | drain o rest he _ => rw [svChecking_outputs] at he; cases he; exact ⟨rfl, rfl⟩
  | drainStore bs un rest he _ => rw [svChecking_outputs] at he; cases he

/-- `Fits` with every option whole in the options field. -/
abbrev FitsPlain (m : Message) (maximumIpSize : Nat) : Prop :=
  (∀ x ∈ optionLengths m, x.2 ≤ 255) ∧
    (∀ o ∈ optionLengths m,
      (((optionLengths m).filter (fun x => x.1 == o.1)).map Prod.snd).sum = o.2) ∧
    28 + 240 + fieldLength (optionLengths m) + 1 ≤ maximumIpSize

theorem fits_plain {m : Message} {n : Nat} (h : FitsPlain m n) : Fits m n := by
  refine ⟨⟨optionLengths m, [], []⟩, ?_⟩
  simp only [List.append_nil, List.isEmpty_nil, Bool.and_self, ↓reduceIte, Nat.add_zero]
  refine ⟨fun x hx => ⟨h.1 x hx, List.any_eq_true.2 ⟨x, hx, by simp⟩⟩, h.2.1,
    fun o ho => List.any_eq_true.2 ⟨o, ho, by simp⟩, .inl trivial, .inl trivial, h.2.2⟩

/-- A reply whose wanted parameters are none: every field but the four
`Packed` leaves open is the base's, and it carries no parameters. -/
theorem packed_of_nil {wanted : List Parameter} {req base reply : Message} (hw : wanted = [])
    (h : Packed wanted req base reply) :
    reply = { base with
      parameters := [], diagnostic := reply.diagnostic,
      serverName := reply.serverName, bootFile := reply.bootFile } ∧
    (reply.serverName = base.serverName ∨ reply.serverName = []) ∧
    (reply.bootFile = base.bootFile ∨ reply.bootFile = []) ∧
    (reply.diagnostic = base.diagnostic ∨ reply.diagnostic = none) := by
  obtain ⟨heq, hsn, hbf, hsub, hd, _, _⟩ := h
  subst hw
  have hp : reply.parameters = [] := hsub.of_nil
  refine ⟨?_, hsn, hbf, hd⟩
  rw [← hp]
  exact heq

theorem packed_nil_intro {wanted : List Parameter} {req base : Message} (d : Option Bytes)
    (hd : d = base.diagnostic ∨ d = none) (hw : wanted = [])
    (hfit : Fits { base with parameters := [], diagnostic := d, serverName := [], bootFile := [] }
      (req.maximumSize.map UInt16.toNat |>.getD 576)) :
    Packed wanted req base
      { base with parameters := [], diagnostic := d, serverName := [], bootFile := [] } := by
  subst hw
  refine ⟨rfl, .inr rfl, .inr rfl, Subselection.nil _, hd, hfit, ?_⟩
  intro other _ _ _ hsub _ _
  have hp : other.parameters = [] := hsub.of_nil
  simp [hp]

/-- The DHCPOFFER before the open choices: Table 3's fields, the address,
the 3600 s default lease and the timers `serverTimers` gives. -/
def offerBase : Message :=
  let times := serverTimers (.seconds 3600) none none 0x12345678
  { replyBase exampleServer discoverReceived.message .offer 0xc0000201 with
    yiaddr := 0xc000020a, leaseTime := some (.seconds 3600), renewalTime := times.1,
    rebindingTime := times.2 }

/-- A DHCPOFFER the server may send: with or without its message text. -/
def offerReply (d : Option Bytes) : Message :=
  { offerBase with parameters := [], diagnostic := d, serverName := [], bootFile := [] }

/-- Broadcast to the client, whose DHCPDISCOVER set the broadcast bit
(RFC 2131 §4.1). -/
def offerDest : Dest := ⟨some 0xc0000201, 0xffffffff, 68, true, none⟩

def svOffered (d : Option Bytes) : ServerState :=
  recordOffer exampleServer (serverTick svCheckDrained 0) discoverReceived.message (offerReply d) 0
    offerDest

theorem offer_allowed (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) :
    ServerTransition exampleServer exampleEntropy svCheckDrained (.probe 0xc000020a .clear)
      .consumed (svOffered d) := by
  refine .probe rfl (by decide) (.clear _ _ ⟨discoverReceived.message, 0xc0000201, true, 0,
    0xc000020a⟩ _ (offerReply d) offerDest rfl (by decide) rfl (by decide) (by decide)
    ⟨0xc0000201, by decide, packed_nil_intro d hd (by decide) ?_, ?_⟩ ?_ (.inr (by decide)))
  · rcases hd with rfl | rfl <;> exact fits_plain (by decide +kernel)
  · rcases hd with rfl | rfl <;> decide +kernel
  · exact .inl ⟨by rcases hd with rfl | rfl <;> rfl, fun _ _ hb => absurd hb (by decide)⟩

theorem server_offer :
    ∃ d, (d = some [79, 75] ∨ d = none) ∧
      serverStep exampleServer exampleEntropy svCheckDrained (.probe 0xc000020a .clear) =
        (.consumed, svOffered d) := by
  have hchecks : (serverTick svCheckDrained 0).checks =
      [⟨discoverReceived.message, 0xc0000201, true, 0, 0xc000020a⟩] := by decide
  have := serverStep_all (P := fun o u => o = .consumed ∧ ∃ d, (d = some [79, 75] ∨ d = none) ∧
      u = svOffered d) ⟨_, _, offer_allowed none (.inr rfl)⟩ (by
    intro o u h
    cases h with
    | probe _ _ hp =>
      cases hp with
      | allocationFull pending hmem _ full =>
        rw [hchecks, List.mem_singleton] at hmem
        subst hmem
        exact absurd (show OfferRoom exampleServer (serverTick svCheckDrained 0)
          discoverReceived.message from .inr (by decide)) full
      | clear pending word reply dest hword hmem ha _ _ hlr hroute _ =>
        rw [hchecks, List.mem_singleton] at hmem
        subst hmem hword
        obtain ⟨server, hsrv, hpk, _⟩ := hlr
        have hs : serverIdentifiers exampleServer 0
            ⟨discoverReceived.message, 0xc0000201, true⟩ = [0xc0000201] := by decide
        rw [hs, List.mem_singleton] at hsrv
        subst hsrv
        obtain ⟨heq, hsn, hbf, hd⟩ := packed_of_nil (by decide) hpk
        have hd' : reply.diagnostic = some [79, 75] ∨ reply.diagnostic = none := hd
        have hsn' : reply.serverName = [] := by rcases hsn with h | h <;> exact h
        have hbf' : reply.bootFile = [] := by rcases hbf with h | h <;> exact h
        rw [hsn', hbf'] at heq
        have hr : reply = offerReply reply.diagnostic := heq
        refine ⟨rfl, reply.diagnostic, hd', ?_⟩
        rw [hr] at hroute ⊢
        have hdest : dest = offerDest := by
          rcases hd' with h | h <;> rw [h] at hroute <;>
            rcases hroute with ⟨rfl, _⟩ | ⟨h1, _⟩ <;> first | rfl | cases h1
        subst hdest
        rfl
      | stale _ hst => exact absurd rfl (hst _ (by rw [hchecks]; exact List.mem_singleton.2 rfl))
      | allocated pending hmem ha hav =>
        rw [hchecks, List.mem_singleton] at hmem
        subst hmem
        exact absurd hav (by decide)
    | busyProbe _ _ hs => exact absurd rfl hs
    | fullProbe _ _ hf => exact absurd (show ServerRoom exampleServer svCheckDrained by decide) hf)
  obtain ⟨ho, d, hd, hu⟩ := this
  exact ⟨d, hd, Prod.ext ho hu⟩


def svOfferDrained (d : Option Bytes) : ServerState := { svOffered d with outputs := [] }

theorem svOffered_outputs (d : Option Bytes) :
    (svOffered d).outputs = [.send ⟨offerReply d, offerDest⟩] := rfl

theorem drainOffer_allowed (d : Option Bytes) :
    ServerTransition exampleServer exampleEntropy (svOffered d) .drain
      (.output (some (.send ⟨offerReply d, offerDest⟩))) (svOfferDrained d) :=
  .drain _ _ [] (svOffered_outputs d) (fun _ _ h => by cases h)

theorem server_drain_offer (d : Option Bytes) :
    serverStep exampleServer exampleEntropy (svOffered d) .drain =
      (.output (some (.send ⟨offerReply d, offerDest⟩)), svOfferDrained d) := by
  apply serverStep_eq (drainOffer_allowed d)
  intro o u h
  cases h with
  | drainEmpty he => rw [svOffered_outputs] at he; cases he
  | drain o rest he _ => rw [svOffered_outputs] at he; cases he; exact ⟨rfl, rfl⟩
  | drainStore bs un rest he _ => rw [svOffered_outputs] at he; cases he

/-- The DHCPACK before the open choices. -/
def ackBase : Message :=
  let times := serverTimers (.seconds 3600) none none 0x12345678
  { replyBase exampleServer requestReceived.message .ack 0xc0000201 with
    yiaddr := 0xc000020a, leaseTime := some (.seconds 3600), renewalTime := times.1,
    rebindingTime := times.2 }

/-- One DHCPACK the server may send: the default lease, with its message
text. -/
def ackReply : Message :=
  { ackBase with
    parameters := [], diagnostic := ackBase.diagnostic, serverName := [],
    bootFile := [] }

/-- The lease committed on the DHCPREQUEST, before the DHCPACK. -/
def svAcking (d : Option Bytes) (reply : Message) : ServerState :=
  commitBinding (serverTick (svOfferDrained d) 0) requestReceived.message reply 0
    (deadline (serverTick (svOfferDrained d) 0).now (.seconds 3600))
    offerDest

theorem request_kind :
    requestKind requestReceived.message = some (.selecting 0xc0000201 0xc000020a) := by decide

set_option maxRecDepth 4096 in
theorem request_allowed (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) :
    ServerTransition exampleServer exampleEntropy (svOfferDrained d) (.receive requestReceived)
      .consumed (svAcking d ackReply) := by
  have hdur : AckDuration exampleServer (serverTick (svOfferDrained d) 0) requestReceived.message 0
      (.seconds 3600) (.seconds 3600) := by
    refine ⟨by decide, fun a h _ => ?_, .inl rfl⟩
    rw [request_kind] at h
    cases h
  have hcons : ConsistentOffer (serverTick (svOfferDrained d) 0) requestReceived.message ackReply :=
    fun _ _ _ _ _ _ hp => absurd hp List.not_mem_nil
  rcases hd with rfl | rfl
  all_goals exact .receive (.acknowledge _ _ 0 (.seconds 3600) (.seconds 3600) _ ackReply offerDest
    rfl rfl rfl (by decide) (by decide) hdur
    ⟨0xc0000201, by decide, packed_nil_intro _ (.inl rfl) (by decide)
      (fits_plain (by decide +kernel)), by decide +kernel⟩
    hcons (.inl ⟨rfl, fun _ _ hb => absurd hb (by decide)⟩)) rfl (by decide)

theorem server_request (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) :
    ∃ reply, serverStep exampleServer exampleEntropy (svOfferDrained d) (.receive requestReceived) =
        (.consumed, svAcking d reply) ∧
      reply.msgType = .ack ∧ reply.yiaddr = 0xc000020a ∧ reply.serverId = some 0xc0000201 ∧
      reply.parameters = [] := by
  have := serverStep_all (P := fun o u => o = .consumed ∧ ∃ reply, u = svAcking d reply ∧
      reply.msgType = .ack ∧ reply.yiaddr = 0xc000020a ∧ reply.serverId = some 0xc0000201 ∧
      reply.parameters = []) ⟨_, _, request_allowed d hd⟩ (by
    have hpool : receivePool exampleServer requestReceived = some 0 := by decide
    have hsid : serverIdentifiers exampleServer 0 requestReceived = [0xc0000201] := by decide
    have hmay : mayAcknowledge exampleServer (serverTick (svOfferDrained d) 0)
        requestReceived.message 0 = true := by
      rcases hd with rfl | rfl <;> decide
    have hnak : shouldNak exampleServer (serverTick (svOfferDrained d) 0)
        requestReceived.message 0 = false := by
      rcases hd with rfl | rfl <;> decide
    have hnob : bindingFor (serverTick (svOfferDrained d) 0)
        (clientKey requestReceived.message) = none := by
      rcases hd with rfl | rfl <;> decide
    intro o u h
    cases h with
    | receive hr _ _ =>
      cases hr with
      | allocationFull wrong _ => cases wrong
      | acknowledge pool advertised committed word reply dest _ _ _ hp _ hdur hlr _ hroute =>
        rw [hpool] at hp
        cases hp
        obtain ⟨_, _, hc⟩ := hdur
        have hcommitted : committed = .seconds 3600 := by
          rcases hc with hc | ⟨b, hb, _⟩
          · exact hc
          · rw [hnob] at hb; cases hb
        subst hcommitted
        obtain ⟨server, hsrv, hpk, _⟩ := hlr
        rw [hsid, List.mem_singleton] at hsrv
        subst hsrv
        obtain ⟨heq, _, _, _⟩ := packed_of_nil (by rcases hd with rfl | rfl <;> decide) hpk
        have hdest : dest = offerDest := by
          rcases hroute with ⟨rfl, _⟩ | ⟨h1, _⟩
          · rw [heq]; rfl
          · cases h1
        subst hdest
        refine ⟨rfl, reply, rfl, ?_, ?_, ?_, ?_⟩ <;> rw [heq] <;> rfl
      | _ =>
        all_goals (exfalso; try simp only [hpool, hnob, Option.some.injEq, Option.any_none] at *)
        all_goals (subst_vars; simp_all +decide)
    | busyReceive _ hs => exact absurd rfl hs
    | fullReceive _ hf =>
      exact absurd (show ServerRoom exampleServer (svOfferDrained d) by
        rcases hd with rfl | rfl <;> decide) hf)
  obtain ⟨ho, reply, hu, hr⟩ := this
  exact ⟨reply, Prod.ext ho hu, hr⟩

/-- The binding the DHCPREQUEST commits. -/
def committedBinding (reply : Message) : Binding where
  key := clientKey requestReceived.message
  address := reply.yiaddr
  pool := 0
  committedAt := 0
  expires := some 3600000
  renewalTime := reply.renewalTime
  rebindingTime := reply.rebindingTime
  active := true
  parameters := reply.parameters

theorem svAcking_outputs (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) (reply : Message) :
    (svAcking d reply).outputs = [.persist [committedBinding reply] []] := by
  rcases hd with rfl | rfl <;> rfl

theorem svAcking_room (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) (reply : Message) :
    ServerRoom exampleServer (svAcking d reply) := by
  simp only [ServerRoom, svAcking_outputs d hd reply]
  simp [svAcking, commitBinding, exampleServer]

/-- While the write is outstanding, new input is refused (busy), not
consumed. -/
theorem busy_allowed (d : Option Bytes) (reply : Message) :
    ServerTransition exampleServer exampleEntropy (svAcking d reply) (.receive discoverReceived)
      .blocked (svAcking d reply) :=
  .busyReceive _ _ (fun h => by cases h)

theorem server_busy (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) (reply : Message) :
    serverStep exampleServer exampleEntropy (svAcking d reply) (.receive discoverReceived) =
      (.blocked, svAcking d reply) := by
  apply serverStep_eq (busy_allowed d reply)
  intro o u h
  cases h with
  | receive _ hs _ => cases hs
  | busyReceive _ _ => exact ⟨rfl, rfl⟩
  | fullReceive _ hf => exact absurd (svAcking_room d hd reply) hf

def svWaiting (d : Option Bytes) (reply : Message) : ServerState :=
  { svAcking d reply with outputs := [], storage := .waiting }

theorem drainPersist_allowed (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none)
    (reply : Message) :
    ServerTransition exampleServer exampleEntropy (svAcking d reply) .drain
      (.output (some (.persist [committedBinding reply] []))) (svWaiting d reply) :=
  .drainStore _ _ _ [] (svAcking_outputs d hd reply) rfl

theorem server_drain_persist (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none)
    (reply : Message) :
    serverStep exampleServer exampleEntropy (svAcking d reply) .drain =
      (.output (some (.persist [committedBinding reply] [])), svWaiting d reply) := by
  apply serverStep_eq (drainPersist_allowed d hd reply)
  intro o u h
  cases h with
  | drainEmpty he => rw [svAcking_outputs d hd] at he; cases he
  | drain o rest he hn =>
    rw [svAcking_outputs d hd] at he
    cases he
    exact absurd rfl (hn _ _)
  | drainStore bs un rest he _ =>
    rw [svAcking_outputs d hd] at he
    cases he
    exact ⟨rfl, rfl⟩

def svAcked (d : Option Bytes) (reply : Message) : ServerState :=
  { svWaiting d reply with
    storage := .ready
    outputs := (svWaiting d reply).outputs ++ (svWaiting d reply).afterStored
    afterStored := [] }

theorem stored_allowed (d : Option Bytes) (reply : Message) :
    ServerTransition exampleServer exampleEntropy (svWaiting d reply) .stored .consumed
      (svAcked d reply) :=
  .stored _ rfl

theorem server_stored (d : Option Bytes) (reply : Message) :
    serverStep exampleServer exampleEntropy (svWaiting d reply) .stored =
      (.consumed, svAcked d reply) := by
  apply serverStep_eq (stored_allowed d reply)
  intro o u h
  cases h with
  | stored _ => exact ⟨rfl, rfl⟩

theorem svAcked_outputs (d : Option Bytes) (reply : Message) :
    (svAcked d reply).outputs = [.send ⟨reply, offerDest⟩] := rfl

theorem drainAck_allowed (d : Option Bytes) (reply : Message) :
    ServerTransition exampleServer exampleEntropy (svAcked d reply) .drain
      (.output (some (.send ⟨reply, offerDest⟩))) { svAcked d reply with outputs := [] } :=
  .drain _ _ [] (svAcked_outputs d reply) (fun _ _ h => by cases h)

theorem server_drain_ack (d : Option Bytes) (reply : Message) :
    serverStep exampleServer exampleEntropy (svAcked d reply) .drain =
      (.output (some (.send ⟨reply, offerDest⟩)), { svAcked d reply with outputs := [] }) := by
  apply serverStep_eq (drainAck_allowed d reply)
  intro o u h
  cases h with
  | drainEmpty he => rw [svAcked_outputs] at he; cases he
  | drain o rest he _ => rw [svAcked_outputs] at he; cases he; exact ⟨rfl, rfl⟩
  | drainStore bs un rest he _ => rw [svAcked_outputs] at he; cases he

/-- The example server's run from a restart with an empty database: it
probes before offering, offers, commits on the DHCPREQUEST, refuses input
while the write is outstanding, and sends the DHCPACK only after the
write completes. Every choice the relations leave open is covered: the
offer with or without its message text, and any DHCPACK the relations
allow. -/
theorem server_example_run :
    let impl := server exampleServer
    impl.step exampleEntropy (impl.start 0 [] []) (.receive discoverReceived) =
      (some .consumed, svChecking) ∧
    impl.step exampleEntropy svChecking .drain =
      (some (.output (some (.checkAddress 0xc000020a))), svCheckDrained) ∧
    ∃ d, (d = some [79, 75] ∨ d = none) ∧
      impl.step exampleEntropy svCheckDrained (.probe 0xc000020a .clear) =
        (some .consumed, svOffered d) ∧
      impl.step exampleEntropy (svOffered d) .drain =
        (some (.output (some (.send ⟨offerReply d, offerDest⟩))), svOfferDrained d) ∧
      ∃ reply, reply.msgType = .ack ∧ reply.yiaddr = 0xc000020a ∧
        reply.serverId = some 0xc0000201 ∧ reply.parameters = [] ∧
        impl.step exampleEntropy (svOfferDrained d) (.receive requestReceived) =
          (some .consumed, svAcking d reply) ∧
        impl.step exampleEntropy (svAcking d reply) (.receive discoverReceived) =
          (some .blocked, svAcking d reply) ∧
        impl.step exampleEntropy (svAcking d reply) .drain =
          (some (.output (some (.persist [committedBinding reply] []))), svWaiting d reply) ∧
        impl.step exampleEntropy (svWaiting d reply) .stored =
          (some .consumed, svAcked d reply) ∧
        impl.step exampleEntropy (svAcked d reply) .drain =
          (some (.output (some (.send ⟨reply, offerDest⟩))),
            { svAcked d reply with outputs := [] }) := by
  obtain ⟨d, hd, hoffer⟩ := server_offer
  obtain ⟨reply, hreq, h1, h2, h3, h4⟩ := server_request d hd
  exact ⟨serverReport_of_step ⟨_, _, discover_allowed⟩ server_discover,
    serverReport_of_step ⟨_, _, drainCheck_allowed⟩ server_drain_check, d, hd,
    serverReport_of_step ⟨_, _, offer_allowed d hd⟩ hoffer,
    serverReport_of_step ⟨_, _, drainOffer_allowed d⟩ (server_drain_offer d), reply, h1, h2, h3,
    h4, serverReport_of_step ⟨_, _, request_allowed d hd⟩ hreq,
    serverReport_of_step ⟨_, _, busy_allowed d reply⟩ (server_busy d hd reply),
    serverReport_of_step ⟨_, _, drainPersist_allowed d hd reply⟩
      (server_drain_persist d hd reply),
    serverReport_of_step ⟨_, _, stored_allowed d reply⟩ (server_stored d reply),
    serverReport_of_step ⟨_, _, drainAck_allowed d reply⟩ (server_drain_ack d reply)⟩

/-- The same run is an accepted server execution. -/
theorem server_run :
    ServerRun exampleServer exampleEntropy 0 [] []
      [.receive discoverReceived, .drain, .probe 0xc000020a .clear, .drain,
        .receive requestReceived, .receive discoverReceived, .drain, .stored, .drain]
      [.consumed, .output (some (.checkAddress 0xc000020a)), .consumed,
        .output (some (.send ⟨offerReply (some [79, 75]), offerDest⟩)), .consumed, .blocked,
        .output (some (.persist [committedBinding ackReply] [])), .consumed,
        .output (some (.send ⟨ackReply, offerDest⟩))]
      { svAcked (some [79, 75]) ackReply with outputs := [] } :=
  .append (.append (.append (.append (.append (.append (.append (.append (.append
    (.nil exampleServer_sound empty_database_sound) discover_allowed) drainCheck_allowed)
    (offer_allowed _ (.inl rfl))) (drainOffer_allowed _)) (request_allowed _ (.inl rfl)))
    (busy_allowed _ _)) (drainPersist_allowed _ (.inl rfl) _)) (stored_allowed _ _))
    (drainAck_allowed _ _)

#print axioms server_example_run
#print axioms server_run

/-! ### The server on the wire -/

theorem rule52_absent (s : Dhcp.ServerSend) : (Dhcp.serverOptionRule s 52).mustHold false := by
  cases s <;> simp [Dhcp.serverOptionRule, Dhcp.Req.mustHold]

/-- A payload checked to be a correct datagram for the reply `m` to the
wire request `req`: it carries no option 52, no subnet mask (so the
mask-before-router MUST is met), fits the request's limit, and the
request has no parameter request list (so the order MUST is met). -/
def serverCheck (req : Dhcp.Message) (m : Message) (b : Bytes) : Bool :=
  match Dhcp.decode b, Interface.serverSendOf req m with
  | .ok rd, some s => decide (rd.deviations = []) && decide (Interface.ofWire rd.msg = some m) &&
      readsAllB rd.msg && textNulFreeB rd.msg && decide (rd.msg.op = .bootReply) &&
      decide (rd.msg.hops = 0) && decide (rd.msg.hlen = req.hlen) &&
      decide (rd.msg.chaddr = req.chaddr) && decide (rd.msg.reservedFlags = req.reservedFlags) &&
      !(rd.msg.has 52) && !(rd.msg.has 1) &&
      (match s.req.u16Opt 57 with
       | some n => decide (b.length + Dhcp.ipUdpHeaders ≤ n.toNat)
       | none => decide (b.length + Dhcp.ipUdpHeaders ≤ 576)) &&
      decide (s.req.prl = none)
  | _, _ => false

theorem serverDatagram_of_check {req : Dhcp.Message} {m : Message} {d : Dest} {b : Bytes}
    (h : serverCheck req m b = true) : Interface.ServerDatagram req m d ⟨b, d.toWire⟩ := by
  unfold serverCheck at h
  split at h
  · rename_i rd s hd hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdev, hw⟩, hr⟩, ht⟩, hop⟩, hhops⟩, hhlen⟩, hch⟩, hres⟩, h52⟩, h1⟩, hsize⟩,
      hprl⟩ := h
    refine ⟨rd.msg, s, ⟨⟨m.parameters, hw, .refl _⟩, readsAll_of hr, textNulFree_of ht, hop, hhops,
      hhlen, hch, hres⟩, hs, by rw [h52]; exact rule52_absent s, ⟨rd, hd, rfl, hdev⟩, ⟨?_, ?_⟩,
      ?_, rfl⟩
    · intro rd' hd' h1' _
      rw [hd] at hd'
      cases hd'
      rw [h1] at h1'
      cases h1'
    · revert hsize
      cases s.req.u16Opt 57 <;> simp
    · intro l hl
      rw [hprl] at hl
      cases hl
  · cases h

/-- The client's DHCPDISCOVER on the wire. -/
def discoverPayload : Bytes := ethernetPayload 1 true [0, 0, 0, 0] [53, 1, 1, 57, 2, 2, 64, 255]

/-- Its reading, the wire request the DHCPOFFER answers. -/
def discoverWire : Dhcp.Message where
  op := .bootRequest
  htype := 1
  hlen := 6
  hops := 0
  xid := 0x12345678
  secs := 0
  broadcast := true
  reservedFlags := 0
  ciaddr := 0
  yiaddr := 0
  siaddr := 0
  giaddr := 0
  chaddr := [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0
  sname := .text []
  file := .text []
  opts := Dhcp.collect [(53, [1]), (57, [2, 64])]

/-- The DHCPOFFER on the wire, with or without its message text: lease
3600 s, T1 1971 s and T2 3321 s (`serverTimers` with the entropy word). -/
def offerPayload (d : Option Bytes) : Bytes :=
  ethernetPayload 2 true [192, 0, 2, 10]
    ([53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16, 58, 4, 0, 0, 7, 179,
      59, 4, 0, 0, 12, 249] ++ (match d with | some t => [56, t.length.toUInt8] ++ t | none => []) ++
      [255])

/-- The server receives the client's DHCPDISCOVER from its bytes. -/
theorem server_receives_discover :
    (server exampleServer).receive ⟨discoverPayload, 0xc0000201, true⟩ = some discoverReceived := by
  decide +kernel

/-- Each DHCPOFFER the run may send is sent as a correct datagram. -/
theorem server_sends_offer (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) :
    ∃ o, (server exampleServer).send discoverWire ⟨offerReply d, offerDest⟩ = some o ∧
      Interface.ServerDatagram discoverWire (offerReply d) offerDest o := by
  have hdg : Interface.ServerDatagram discoverWire (offerReply d) offerDest
      ⟨offerPayload d, offerDest.toWire⟩ := by
    apply serverDatagram_of_check
    rcases hd with rfl | rfl <;> decide +kernel
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1
    ((server_obligations exampleServer).sendComplete discoverWire ⟨offerReply d, offerDest⟩
      ⟨_, hdg⟩)
  exact ⟨o, ho, (server_obligations exampleServer).sendSound _ _ _ ho⟩

#print axioms server_receives_discover
#print axioms server_sends_offer

/-! ### Closing: DHCPRELEASE (RFC 2131 §4.4.6, §4.3.4) -/

/-- The client released its lease. The address leaves its view when the
DHCPRELEASE is drained (`AddressWithdrawal.release_drain_withdraws`). -/
def cReleased : ClientState := releaseClient exampleClient cBound candidateLease

theorem cReleased_quiet : timerKind exampleClient cReleased = none := by decide

theorem release_allowed : ClientTransition exampleClient exampleEntropy cBound
    (.command .release) .consumed cReleased :=
  .step (.release (.done _ cBound_quiet) cBound_lease (by decide)) (.done _ cReleased_quiet)

theorem client_release :
    clientStep exampleClient exampleEntropy cBound (.command .release) = (.consumed, cReleased) := by
  apply clientStep_eq release_allowed
  intro o u h
  cases h with
  | step op pump =>
    cases op with
    | release p hl _ =>
      rw [pump_none cBound_quiet] at p
      subst p
      rw [cBound_lease] at hl
      cases hl
      exact ⟨rfl, (pump_none cReleased_quiet).1 pump⟩
    | busy p full =>
      rw [pump_none cBound_quiet] at p
      subst p
      exact absurd (by decide) full

/-- The release is unicast to the server from the address, and the
client reports that it stopped using the address (RFC 2131 §4.4.6). -/
theorem client_release_outputs :
    cReleased.phase = .stopped ∧ cReleased.lease = none ∧
    cReleased.outputs.drop 3 = [
      .send {
        message := {
          msgType := .release
          htype := 1
          hwAddr := [2, 0, 0, 0, 0, 1]
          xid := 0x12345678
          ciaddr := 0xc000020a
          serverId := some 0xc0000201
          diagnostic := some [82, 101, 108, 101, 97, 115, 101, 100] }
        dest := { srcIp := some 0xc000020a, dstIp := 0xc0000201, dstPort := 67 } },
      .notice (.stopAddress 0xc000020a)] := by
  decide

/-- The client's DHCPRELEASE as the server receives it. -/
def releaseReceived : Received where
  message := {
    msgType := .release
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    ciaddr := 0xc000020a
    serverId := some 0xc0000201 }
  interfaceAddress := 0xc0000201

/-- After the DHCPACK is sent. -/
def svDone (d : Option Bytes) (reply : Message) : ServerState := { svAcked d reply with outputs := [] }

/-- The server ends the lease and persists that. -/
def svReleased (d : Option Bytes) (reply : Message) : ServerState :=
  serverRelease (serverTick (svDone d reply) 0) releaseReceived.message

theorem svDone_room (d : Option Bytes) (reply : Message) : ServerRoom exampleServer (svDone d reply) := by
  simp [ServerRoom, svDone, svAcked, svWaiting, exampleServer]

theorem releaseServer_allowed (d : Option Bytes) (reply : Message) :
    ServerTransition exampleServer exampleEntropy (svDone d reply) (.receive releaseReceived)
      .consumed (svReleased d reply) :=
  .receive (.release _ _ 0xc0000201 rfl rfl (by decide)) rfl (svDone_room d reply)

theorem server_release (d : Option Bytes) (reply : Message) :
    serverStep exampleServer exampleEntropy (svDone d reply) (.receive releaseReceived) =
      (.consumed, svReleased d reply) := by
  apply serverStep_eq (releaseServer_allowed d reply)
  intro o u h
  cases h with
  | receive hr _ _ =>
    cases hr with
    | release server _ hs _ =>
      cases hs
      exact ⟨rfl, rfl⟩
    | notAddressed server _ hs hn =>
      cases hs
      exact absurd (by decide) hn
    | _ => all_goals (exfalso; simp_all +decide)
  | busyReceive _ hs => exact absurd rfl hs
  | fullReceive _ hf => exact absurd (svDone_room d reply) hf

/-- The binding is no longer active, and the change is queued for
durable storage. -/
theorem server_release_outputs (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none)
    (reply : Message) (hy : reply.yiaddr = 0xc000020a) :
    (svReleased d reply).bindings.map (·.active) = [false] ∧
    (svReleased d reply).storage = .queued ∧
    (svReleased d reply).afterStored = [.released (clientKey releaseReceived.message) 0xc000020a] := by
  rcases hd with rfl | rfl <;>
    simp [svReleased, svDone, svAcked, svWaiting, svAcking, serverRelease, commitBinding, serverTick,
      hy, releaseReceived, requestReceived, clientKey, reached, deadline, svOfferDrained, svOffered,
      recordOffer, svCheckDrained, svChecking, sv0, serverInitial]

/-! ### Capacity

`Capacity.output_bounded` holds for every accepted run, so it holds at
every state the example server reaches. -/

theorem server_reachable_run {c : ServerConfig} {r : Entropy} {now : Nat} {committed : List Binding}
    {unavailable : List IPv4} (hc : c.Sound) (hdb : DatabaseSound now committed unavailable)
    {st : ServerState} (h : (server c).Reachable c r now committed unavailable st) :
    ∃ acts obs, ServerRun c r now committed unavailable acts obs st := by
  induction h with
  | start => exact ⟨[], [], .nil hc hdb⟩
  | step _ _ en ih =>
    obtain ⟨acts, obs, run⟩ := ih
    exact ⟨_, _, .append run (serverStep_spec en)⟩
  | @refused st a _ _ dis ih =>
    have unchanged : ((server c).step r st a).2 = st :=
      congrArg Prod.snd (serverReport_refused (c := c) (r := r) (s := st) (a := a) dis)
    rw [unchanged]
    exact ih

theorem server_capacity {c : ServerConfig} {r : Entropy} {now : Nat} {committed : List Binding}
    {unavailable : List IPv4} (hc : c.Sound) (hdb : DatabaseSound now committed unavailable)
    {st : ServerState} (h : (server c).Reachable c r now committed unavailable st) :
    Capacity.outputSize st ≤ c.outputCapacity := by
  obtain ⟨_, _, run⟩ := server_reachable_run hc hdb h
  exact Capacity.output_bounded run

theorem client_reachable_run {c : ClientConfig} {r : Entropy} (hc : c.Sound) {st : ClientState}
    (h : (client c).Reachable c r st) : ∃ acts obs, ClientRun c r acts obs st := by
  induction h with
  | start => exact ⟨[], [], .nil hc⟩
  | step _ _ en ih =>
    obtain ⟨acts, obs, run⟩ := ih
    exact ⟨_, _, .append run (clientStep_spec en)⟩
  | @refused st a _ _ dis ih =>
    have unchanged : ((client c).step r st a).2 = st :=
      congrArg Prod.snd (clientReport_refused (c := c) (r := r) (s := st) (a := a) dis)
    rw [unchanged]
    exact ih

/-- Every state the example client reaches keeps the offer collection
within `offerCapacity` (`ClientCapacity.offers_bounded`). -/
theorem client_capacity {c : ClientConfig} {r : Entropy} (hc : c.Sound) {st : ClientState}
    (h : (client c).Reachable c r st) : st.offers.length ≤ c.offerCapacity := by
  obtain ⟨_, _, run⟩ := client_reachable_run hc h
  exact ClientCapacity.offers_bounded run

#print axioms client_capacity

/-- The live lease's reserved expiry notice is counted with queued output. -/
theorem client_output_capacity {c : ClientConfig} {r : Entropy} (hc : c.Sound)
    {st : ClientState} (h : (client c).Reachable c r st) :
    ClientOutputBound.charge st ≤ c.outputCapacity := by
  obtain ⟨_, _, run⟩ := client_reachable_run hc h
  exact ClientOutputBound.output_bounded run

/-- Pending server probes are bounded by the trusted address catalog. -/
theorem server_probe_capacity {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List IPv4} (hc : c.Sound)
    (hdb : DatabaseSound now committed unavailable) {st : ServerState}
    (h : (server c).Reachable c r now committed unavailable st) :
    st.checks.length ≤ (Probes.addresses c).length := by
  obtain ⟨_, _, run⟩ := server_reachable_run hc hdb h
  exact Probes.pending_bounded run

/-- Every reachable state bounds allocation records created from the
network by the configured addresses, and bounds held offers and quarantine
marks. Trusted restored records remain unrestricted. -/
theorem server_record_capacity {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List IPv4} (hc : c.Sound)
    (hdb : DatabaseSound now committed unavailable) {st : ServerState}
    (h : (server c).Reachable c r now committed unavailable st) :
    st.bindings.length ≤ committed.length + (c.pools.flatMap (·.addresses)).length ∧
    st.offers.length ≤ c.offerCapacity ∧
    st.unavailable.length ≤ unavailable.length + (c.pools.flatMap (·.addresses)).length + committed.length := by
  obtain ⟨_, _, run⟩ := server_reachable_run hc hdb h
  exact ⟨(Capacity.records_bounded run).1, (Capacity.records_bounded run).2,
    Capacity.unavailable_bounded run⟩

/-- The same client step meets the engine's run-based progress contract. -/
theorem client_correct {c : ClientConfig} (hc : c.Sound) :
    ClientCorrect c (clientStep c) :=
  ⟨hc, fun _ _ _ _ _ _ enabled => clientStep_spec enabled,
    fun _ _ _ _ _ _ disabled => by simp only [clientStep, disabled, ↓reduceDIte]⟩

/-- `ClientObligations.of_correct` applies to the model step: its wrapper
is the client implementation's step, `clientReport`, so the model's
`start`, `step` and `refuse` laws follow from `ClientCorrect` alone. -/
theorem client_of_correct {c : ClientConfig} (hc : c.Sound) :
    (client c).view (client c).start = {} ∧
    (∀ r st a, (client c).Reachable c r st →
      (∃ o t, ClientTransition c r ((client c).view st) a o t) →
      ∃ o, ((client c).step r st a).1 = some o ∧
        ClientTransition c r ((client c).view st) a o ((client c).view ((client c).step r st a).2)) ∧
    ∀ r st a, (client c).Reachable c r st →
      (¬ ∃ o t, ClientTransition c r ((client c).view st) a o t) →
      ((client c).step r st a).1 = none ∧
        (client c).view ((client c).step r st a).2 = (client c).view st :=
  Interface.ClientObligations.of_correct (Interface.receiveWith decoder)
    (clientSend Dhcp.Interface.modelEncoder) (client_correct hc)

/-- The same server step meets the engine's run-based progress contract. -/
theorem server_correct {c : ServerConfig} {now : Nat} {committed : List Binding}
    {unavailable : List IPv4} (hc : c.Sound) (hdb : DatabaseSound now committed unavailable) :
    ServerCorrect c now committed unavailable (serverStep c) :=
  ⟨hc, hdb, fun _ _ _ _ _ _ enabled => serverStep_spec enabled,
    fun _ _ _ _ _ _ disabled => by simp only [serverStep, disabled, ↓reduceDIte]⟩

/-- `ServerObligations.of_correct` applies to the model step: its wrapper
is the server implementation's step, `serverReport`, so the model's
`start`, `step` and `refuse` laws follow from `ServerCorrect` alone. -/
theorem server_of_correct {c : ServerConfig} {now : Nat} {committed : List Binding}
    {unavailable : List IPv4} (hc : c.Sound) (hdb : DatabaseSound now committed unavailable) :
    (server c).view ((server c).start now committed unavailable) =
      serverInitial now committed unavailable ∧
    (∀ r st a, (server c).Reachable c r now committed unavailable st →
      (∃ o t, ServerTransition c r ((server c).view st) a o t) →
      ∃ o, ((server c).step r st a).1 = some o ∧
        ServerTransition c r ((server c).view st) a o ((server c).view ((server c).step r st a).2)) ∧
    ∀ r st a, (server c).Reachable c r now committed unavailable st →
      (¬ ∃ o t, ServerTransition c r ((server c).view st) a o t) →
      ((server c).step r st a).1 = none ∧
        (server c).view ((server c).step r st a).2 = (server c).view st :=
  Interface.ServerObligations.of_correct (serverReceive decoder)
    (serverSend Dhcp.Interface.modelEncoder) (server_correct hc hdb)

/-! ### Summary -/

/-- The hypotheses of the step obligations hold for the example
configurations, so the obligations are not vacuous there. -/
theorem dhcp_hypotheses :
    exampleClient.Sound ∧ exampleServer.Sound ∧ DatabaseSound 0 [] [] :=
  ⟨exampleClient_sound, exampleServer_sound, empty_database_sound⟩

/-- One codec and its client/server models meet the codec interface,
both engine interfaces, progress and the stated capacity bounds together.
The same models release leases, and have sound nonempty configurations. -/
theorem dhcp_satisfiable :
    Dhcp.Interface.CodecObligations decoder Dhcp.Interface.modelEncoder ∧
    (∀ c, Interface.ClientObligations c (client c)) ∧
    (∀ c, Interface.ServerObligations c (server c)) ∧
    (∀ c : ClientConfig, c.Sound → ClientCorrect c (clientStep c)) ∧
    (∀ (c : ServerConfig) now committed unavailable, c.Sound → DatabaseSound now committed unavailable →
      ServerCorrect c now committed unavailable (serverStep c)) ∧
    (∀ (c : ClientConfig) r st, c.Sound → (client c).Reachable c r st →
      st.offers.length ≤ c.offerCapacity ∧ ClientOutputBound.charge st ≤ c.outputCapacity) ∧
    (∀ (c : ServerConfig) r now committed unavailable st, c.Sound → DatabaseSound now committed unavailable →
      (server c).Reachable c r now committed unavailable st →
      Capacity.outputSize st ≤ c.outputCapacity ∧ st.checks.length ≤ (Probes.addresses c).length ∧
      st.bindings.length ≤ committed.length + (c.pools.flatMap (·.addresses)).length ∧
      st.offers.length ≤ c.offerCapacity ∧
      st.unavailable.length ≤ unavailable.length + (c.pools.flatMap (·.addresses)).length + committed.length) ∧
    exampleClient.Sound ∧ exampleServer.Sound ∧ DatabaseSound 0 [] [] ∧
    clientStep exampleClient exampleEntropy cBound (.command .release) = (.consumed, cReleased) ∧
    cReleased.phase = .stopped ∧ cReleased.lease = none ∧
    (∀ d reply, serverStep exampleServer exampleEntropy (svDone d reply)
      (.receive releaseReceived) = (.consumed, svReleased d reply)) ∧
    (∀ d, d = some [79, 75] ∨ d = none → ∀ reply : Message, reply.yiaddr = 0xc000020a →
      (svReleased d reply).bindings.map (·.active) = [false] ∧
      (svReleased d reply).storage = .queued ∧
      (svReleased d reply).afterStored = [.released (clientKey releaseReceived.message) 0xc000020a]) := by
  exact ⟨codec_obligations, client_obligations, server_obligations,
    fun _ hc => client_correct hc, fun _ _ _ _ hc hdb => server_correct hc hdb,
    fun _ _ _ hc h => ⟨client_capacity hc h, client_output_capacity hc h⟩,
    fun _ _ _ _ _ _ hc hdb h => ⟨server_capacity hc hdb h, server_probe_capacity hc hdb h,
      server_record_capacity hc hdb h⟩,
    exampleClient_sound, exampleServer_sound, empty_database_sound,
    client_release, client_release_outputs.1, client_release_outputs.2.1,
    server_release, server_release_outputs⟩

#print axioms dhcp_satisfiable
#print axioms codec_obligations
#print axioms client_obligations
#print axioms server_obligations
#print axioms client_correct
#print axioms server_correct
#print axioms client_output_capacity
#print axioms server_probe_capacity
#print axioms server_record_capacity
#print axioms dhcp_hypotheses
#print axioms client_release
#print axioms client_release_outputs
#print axioms server_release
#print axioms server_release_outputs
#print axioms server_capacity

end DhcpEngineSpec.Satisfiable
