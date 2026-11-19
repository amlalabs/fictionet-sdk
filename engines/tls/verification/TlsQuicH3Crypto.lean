import TlsQuicH3CryptoFinished

namespace TlsEngine.QuicExample.H3.Real

open HandshakeExample

noncomputable section

set_option maxRecDepth 10000

theorem walk_cons {k : Crypto} {cfg : Config} {c d : State} {cs : List State}
    {event : QuicEvent} {events : List QuicEvent}
    (head : EventStep h3Codec k cfg c event d)
    (tail : Walk h3Codec k cfg (d :: cs) events) :
    Walk h3Codec k cfg (c :: d :: cs) (event :: events) := by
  refine ⟨by have length := tail.1; simp only [List.length_cons] at *; omega, ?_⟩
  intro i e at_
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
    subst e
    exact ⟨c, d, rfl, rfl, head⟩
  | succ i => exact tail.2 i e at_

theorem walk_single (k : Crypto) (cfg : Config) (c : State) :
    Walk h3Codec k cfg [c] [] := ⟨rfl, by intro i e at_; simp at at_⟩

theorem certificate_encodable : h3Codec.encodable (.certificate certificate) := by
  have length : Credential.leaf.encode.length = 171 := by decide +kernel
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.Body.enc, Tls.certificateG, certificate,
    Tls.Bound.Holds, Tls.listVec, Tls.certificateEntryG, Tls.extsG, Tls.extensionG,
    Tls.vec, Tls.length_be, length]

theorem verify_encodable : h3Codec.encodable (.certificateVerify verify) := by
  have length : verify.signature.length = 64 := by rw [signature_known]; decide +kernel
  simp [Codec.encodable, Tls.Body.syn, Tls.Body.enc, Tls.certificateVerifyG,
    Tls.Bound.Holds, Tls.vec, Tls.length_be, length]

theorem changed_verify_encodable : h3Codec.encodable (.certificateVerify changedVerify) := by
  have length : changedVerify.signature.length = 64 := by
    rw [changed_signature_known]
    decide +kernel
  simp [Codec.encodable, Tls.Body.syn, Tls.Body.enc, Tls.certificateVerifyG,
    Tls.Bound.Holds, Tls.vec, Tls.length_be, length]

theorem server_fin_length : serverFin.length = 32 := records.hmacLength _ _ _

theorem client_fin_length : clientFin.length = 32 := records.hmacLength _ _ _

theorem server_fin_checks :
    Good (handshakeChecks h3Codec crypto config state5 .server (.finished serverFin)) := by
  simp only [handshakeChecks, List.singleton_append, messageChecks, goodCons, goodNil]
  exact ⟨rfl, server_fin_length, rfl, trivial⟩

theorem client_fin_checks :
    Good (handshakeChecks h3Codec crypto config state6 .client (.finished clientFin)) := by
  simp only [handshakeChecks, List.singleton_append, messageChecks, goodCons, goodNil]
  exact ⟨rfl, client_fin_length, rfl, trivial⟩

theorem handshake_secrets :
    state2.serverHandshakeSecret ≠ [] ∧ state2.clientHandshakeSecret ≠ [] := by
  rw [handshake_values.1, handshake_values.2]
  decide +kernel

theorem application_secrets :
    state6.serverApplicationSecret ≠ [] ∧ state7.clientApplicationSecret ≠ [] := by
  constructor <;> exact derive_ne records _ _ _ _

def events : List QuicEvent :=
  [.sent .initial (.clientHello h3Hello), .took .initial (.serverHello serverHello),
   .secret .handshake false state2.serverHandshakeSecret,
   .secret .handshake true state2.clientHandshakeSecret,
   .took .handshake (.encryptedExtensions h3EE), .took .handshake (.certificate certificate),
   .took .handshake (.certificateVerify verify), .took .handshake (.finished serverFin),
   .secret .oneRtt false state6.serverApplicationSecret, .sent .handshake (.finished clientFin),
   .secret .oneRtt true state7.clientApplicationSecret]

def states : List State :=
  [state0, state1, state2, state2, state2, state3, state4, state5, state6, state6, state7, state7]

theorem hello_step :
    EventStep h3Codec crypto config state0 (.sent .initial (.clientHello h3Hello)) state1 :=
  .sent rfl rfl sent_hello_checks.1 sent_hello_checks.2 h3Encodable rfl h3Hello_short

theorem server_hello_step :
    EventStep h3Codec crypto config state1 (.took .initial (.serverHello serverHello)) state2 :=
  .took rfl (by decide +kernel) server_hello_checks serverHello_encodable rfl

theorem server_secret_step :
    EventStep h3Codec crypto config state2 (.secret .handshake false state2.serverHandshakeSecret)
      state2 := .secret (by simp [levelSecret, handshake_secrets.1])

theorem client_secret_step :
    EventStep h3Codec crypto config state2 (.secret .handshake true state2.clientHandshakeSecret)
      state2 := .secret (by simp [levelSecret, handshake_secrets.2])

theorem ee_step :
    EventStep h3Codec crypto config state2 (.took .handshake (.encryptedExtensions h3EE)) state3 :=
  .took rfl rfl ee_checks (took_encodable _ (by simp)) rfl

theorem certificate_step :
    EventStep h3Codec crypto config state3 (.took .handshake (.certificate certificate)) state4 :=
  .took rfl rfl (certificate_checks state3 rfl rfl rfl) certificate_encodable rfl

theorem verify_step :
    EventStep h3Codec crypto config state4 (.took .handshake (.certificateVerify verify)) state5 :=
  .took rfl rfl (verify_checks state4 verify rfl rfl state4_key rfl signature_checked)
    verify_encodable rfl

theorem server_finished_step :
    EventStep h3Codec crypto config state5 (.took .handshake (.finished serverFin)) state6 :=
  .took rfl rfl server_fin_checks
    ⟨trivial, by simp [Tls.Body.enc, server_fin_length]⟩ rfl

theorem server_application_step :
    EventStep h3Codec crypto config state6 (.secret .oneRtt false state6.serverApplicationSecret)
      state6 := .secret (by simp [levelSecret, application_secrets.1])

theorem client_finished_step :
    EventStep h3Codec crypto config state6 (.sent .handshake (.finished clientFin)) state7 :=
  .sent rfl rfl client_fin_checks trivial
    ⟨trivial, by simp [Tls.Body.enc, client_fin_length]⟩ rfl
    (by simp [Tls.Body.enc, client_fin_length])

theorem client_application_step :
    EventStep h3Codec crypto config state7 (.secret .oneRtt true state7.clientApplicationSecret)
      state7 := .secret (by simp [levelSecret, application_secrets.2])

theorem walk : Walk h3Codec crypto config states events :=
  walk_cons hello_step (walk_cons server_hello_step (walk_cons server_secret_step
    (walk_cons client_secret_step (walk_cons ee_step (walk_cons certificate_step
      (walk_cons verify_step (walk_cons server_finished_step (walk_cons server_application_step
        (walk_cons client_finished_step (walk_cons client_application_step
          (walk_single crypto config state7)))))))))))

theorem changed_ee_encodable : h3Codec.encodable (.encryptedExtensions changedEE) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.Body.enc, Tls.encryptedExtensionsG,
    changedEE, h3EE, serverParams, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds,
    Tls.vec, Tls.length_be]

theorem changed_prefix :
    Walk h3Codec crypto config
      [state0, state1, state2, state2, state2, changed3, changed4, changed5]
      [.sent .initial (.clientHello h3Hello), .took .initial (.serverHello serverHello),
       .secret .handshake false state2.serverHandshakeSecret,
       .secret .handshake true state2.clientHandshakeSecret,
       .took .handshake (.encryptedExtensions changedEE),
       .took .handshake (.certificate certificate),
       .took .handshake (.certificateVerify changedVerify)] :=
  walk_cons hello_step (walk_cons server_hello_step (walk_cons server_secret_step
    (walk_cons client_secret_step (walk_cons
      (.took rfl rfl changed_ee_checks changed_ee_encodable rfl)
      (walk_cons (.took rfl rfl (certificate_checks changed3 rfl rfl rfl)
        certificate_encodable rfl)
        (walk_cons (.took rfl rfl
          (verify_checks changed4 changedVerify rfl rfl changed4_key rfl changed_signature_checked)
          changed_verify_encodable rfl) (walk_single crypto config changed5)))))))

def h3KdfService : QuicTlsService h3Codec where
  k := crypto
  cfg := config
  states := states
  events := events
  walk := walk
  fresh := ⟨state0, rfl, .share .start (Step.share start 29 rfl (Or.inl rfl) (by decide)),
    by decide⟩
  completed := true
  keysFirst := by
    intro i level message noninitial
    constructor <;> intro at_
    all_goals
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [events] at at_
    all_goals first
      | exact False.elim (noninitial at_.1.symm)
      | (obtain ⟨rfl, rfl⟩ := at_
         exact ⟨3, state2.clientHandshakeSecret, by decide, rfl⟩)
      | (obtain ⟨rfl, rfl⟩ := at_
         exact ⟨2, state2.serverHandshakeSecret, by decide, rfl⟩)
  handshakeFirst := by
    intro j fromClient secret at_
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [events] at at_
    · obtain ⟨rfl, rfl⟩ := at_
      exact ⟨2, state2.serverHandshakeSecret, by decide, rfl⟩
    · obtain ⟨rfl, rfl⟩ := at_
      exact ⟨3, state2.clientHandshakeSecret, by decide, rfl⟩
  secretOnce := by
    intro i j level fromClient secret other first second
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [events] at first
    all_goals
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [events] at second
    all_goals simp_all
  zeroRtt := false
  ticketEarlyData := by
    intro level bytes ticket member encoded _
    simp only [eventsSent, events, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have kind := encode_type_eq encoded <;>
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
        Tls.HsType.newSessionTicket] at kind
  noEarlyKeys := by
    intro _ c member
    simp only [states, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, rfl⟩
  noCompatibility := by
    intro level bytes hello member encoded syntax
    simp only [eventsSent, events, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h3Hello_unique syntax encoded.symm]
      rfl
    · have kind := encode_type_eq encoded
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at kind
  noPostHandshakeAuth := by
    intro level bytes request member encoded
    simp only [eventsSent, events, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have kind := encode_type_eq encoded <;>
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
        Tls.HsType.certificateRequest] at kind
  transportParameters := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro level bytes hello member encoded syntax
      simp only [eventsSent, events, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h3Hello_unique syntax encoded.symm]
        change Has h3Hello.exts 57
        simp only [Has, h3Hello_extensions.2]
        rfl
      · have kind := encode_type_eq encoded
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished] at kind
    · intro level bytes ee member encoded _
      simp only [eventsSent, events, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        have kind := encode_type_eq encoded <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.finished,
          Tls.HsType.encryptedExtensions] at kind
    · intro level hello member _ _
      simp only [eventsReceived, events, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ <;>
        have kind := encode_type_eq same <;>
        simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
          Tls.HsType.encryptedExtensions, Tls.HsType.certificate, Tls.HsType.certificateVerify,
          Tls.HsType.finished] at kind
    · intro level ee member syntax missing
      simp only [eventsReceived, events, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩
      · have kind := encode_type_eq same
        simp [Tls.Body.msgType, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions] at kind
      · have exactEE := encode_inj ⟨.sha256, syntax⟩
          (took_syn _ (by simp)).1 (took_syn _ (by simp)).2 same
        cases Tls.Body.encryptedExtensions.inj exactEE
        exact missing (by simp [Has, h3EE, findExt, transportParametersType])
      all_goals
        have kind := encode_type_eq same
        simp [Tls.Body.msgType, Tls.HsType.encryptedExtensions, Tls.HsType.certificate,
          Tls.HsType.certificateVerify, Tls.HsType.finished] at kind
  complete := by
    simp only [true_iff]
    exact ⟨state7, by simp [states], rfl, rfl⟩

theorem service_completed : h3KdfService.completed = true := rfl

theorem service_finished_value :
    h3KdfService.events[7]? = some (.took .handshake (.finished serverFinishedValue)) := by
  change some (.took .handshake (.finished serverFin)) = _
  rw [server_finished_known]

#print axioms walk_cons
#print axioms walk_single
#print axioms certificate_encodable
#print axioms verify_encodable
#print axioms changed_verify_encodable
#print axioms server_fin_length
#print axioms client_fin_length
#print axioms server_fin_checks
#print axioms client_fin_checks
#print axioms handshake_secrets
#print axioms application_secrets
#print axioms hello_step
#print axioms server_hello_step
#print axioms server_secret_step
#print axioms client_secret_step
#print axioms ee_step
#print axioms certificate_step
#print axioms verify_step
#print axioms server_finished_step
#print axioms server_application_step
#print axioms client_finished_step
#print axioms client_application_step
#print axioms walk
#print axioms changed_ee_encodable
#print axioms changed_prefix
#print axioms h3KdfService
#print axioms service_completed
#print axioms service_finished_value

end

end TlsEngine.QuicExample.H3.Real
