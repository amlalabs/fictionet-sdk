import TlsTicketExample
import TlsAlertRoom
import TlsFlightEnabled

/-! # Decision 1: both cancel branches at the record boundary

RFC 8446 sections 5.5 and 6.1. The server of `ticketRun`, after its
Finished (`pskFinished`, its application key at sequence 0), sends
application records. `appPath n` is the induction: n application sends,
each drained, reach `appAt n`, the same server with its application key at
sequence n. The example suite's record limit is 2^24, so the boundary is
reached by this induction, not by a run written out.

At `appAt (2^24 - 2)` the application key has two records left:
- with no ticket, `.cancel` is the ordinary cancel (user_canceled, the
  write side stays open, one record left) and `.close` follows with
  close_notify on the last record (`boundary_cancel_then_close`);
- after one NewSessionTicket record (sequence 2^24 - 1) one record is left,
  and every `.cancel` is `cancelClose`: close_notify alone, both flags set
  (`boundary_ticket_cancelClose`).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The server of `ticketRun` after its Finished, with its application key
at sequence `n`. Reached by `appPath`. -/
def appAt (n : Nat) : State := { pskFinished with write := { pskFinished.write with sequence := n } }

/-- The application bytes the server sends. -/
def appBytes : Bytes := [1]

/-- Its record (the example's AEAD returns its input, so every one is the same). -/
def appWire : Bytes := recordBytes ⟨23, 0x0303, inner 23 appBytes 0⟩

theorem alert_ne_nil (a : Tls.AlertMsg) : Tls.alertG.enc a ≠ [] := fun empty => by
  have two : (Tls.alertG.enc a).length = 2 := rfl
  rw [empty] at two
  cases two

attribute [local simp] appAt pskConfig serverConfig config recordTraffic writeTraffic trafficSuite
  bumpWrite bump
attribute [local simp] pskCodec pskExtension pskHello externalPsk offered offeredBytes
  ticketCodec ticketExtension ticketMessage pskReply ticket
attribute [local simp] crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec
  retryExtension extension findExt Has ExtIs grouped modes helloOf Tls.HashAlg.length
  Tls.suiteHash Side.peer
attribute [local simp] placeVersions placeGroups placeSchemes placeShares placeCertificateTypes
  placeVersion placeShare placeCertificateType placeOffered placeModes placeSelected
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks extChecks extTypes placements interpreted Responses nextPhase
  SenderChecks selectedIndex selectedShare selectedPsk selectedIdentity SelectedBinder
  recordChecks contentChecks boundaryMessage

set_option linter.unusedSimpArgs false

theorem pskFinished_more : pskFinished.outgoing = [] ∧ pskFinished.updatePending = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := pskFinishedIs
  constructor
  · simp only [pskFinished, bumpWrite_outgoing, pskExtended, pskAnswered, pskHeard,
      commitMessage_outgoing]; rfl
  · simp +decide [pskFinished, pskExtended, pskAnswered, pskHeard, serverStart, commitMessage,
      applyMessage, installApplication, installHandshake, setTraffic, append]

theorem appAt_zero : appAt 0 = pskFinished := by
  have h : appAt pskFinished.write.sequence = pskFinished := rfl
  rwa [pskFinishedIs.2.2.2.2.2.2.1] at h

theorem appAt_bump (n : Nat) (kind : UInt8) : bumpWrite pskConfig (appAt n) kind = appAt (n + 1) := by
  simp [pskFinishedIs.2.2.2.2.2.1]

/-- A record of any kind under the application key at sequence `n`, with
the kind's reserve left (decision 1). -/
theorem appAt_record (n : Nat) (kind : UInt8) (bytes : Bytes) (notCcs : kind ≠ 20)
    (room : n + recordReserve kind < 16777216) (fits : (inner kind bytes 0).length ≤ 16385)
    (nonempty : kind = 22 ∨ kind = 21 → bytes ≠ []) (content : SendContentOk kind bytes) :
    SendRecord ticketCodec crypto pskConfig (appAt n) kind bytes (appAt (n + 1))
      (recordBytes ⟨23, 0x0303, inner kind bytes 0⟩) := by
  obtain ⟨_, _, _, _, suite, epoch, _⟩ := pskFinishedIs
  rw [← appAt_bump n kind]
  apply SendRecord.encrypted (padding := 0) (info := info)
  · simp +decide [suite, epoch]
  · simp [epoch]
  · exact notCcs
  · simp; omega
  · simp [epoch]; simpa [info] using room
  · exact fits
  · exact nonempty
  · rfl
  · exact Nat.le_trans fits (by decide)
  · exact content

/-- One application record from `appAt n`, two records still left after it. -/
theorem appStep (n : Nat) (room : n + 2 < 16777216) :
    Step ticketCodec crypto pskConfig (appAt n) (.application appBytes) (appAt (n + 1)) [.wire appWire] := by
  obtain ⟨failed, closed, canceled, _, _, _, _, _, _, _, _, server, _⟩ := pskFinishedIs
  obtain ⟨outgoing, pending⟩ := pskFinished_more
  exact Step.application _ _ _ _ failed closed canceled
    (by simp [appAllowed, pending, server])
    (appAt_record n 23 appBytes (by decide) (by simpa [recordReserve] using room)
      (by decide) (by decide) (by simp [SendContentOk, appBytes]))
    outgoing

/-- The induction: n application records, each drained, from `pskFinished`
to `appAt n`. -/
theorem appPath (n : Nat) (room : n + 2 ≤ 16777216) :
    Path ticketCodec crypto pskConfig ⟨appAt 0, []⟩
      (List.replicate n [.input (.application appBytes), .drain]).flatten
      (List.replicate n [.silent, .output (some (.wire appWire))]).flatten ⟨appAt n, []⟩ := by
  induction n with
  | zero => exact Path.nil _
  | succ n ih =>
    have t := Transition.input (appAt n) (appAt (n + 1)) [] [.wire appWire] (.application appBytes)
      (appStep n (by omega)) (by simp)
    rw [queueAfter_nil] at t
    rw [List.replicate_succ', List.flatten_append, List.replicate_succ', List.flatten_append]
    exact (ih (by omega)).append (Path.cons t (Path.cons (Transition.drain _ _ _) (Path.nil _)))

theorem pskFinished_reachable : Reachable ticketCodec crypto pskConfig ⟨pskFinished, []⟩ :=
  Run.reachable_of_fits ticketRun 4 (by
    intro i lt
    match i, lt with
    | 0, _ | 2, _ | 3, _ =>
      simp [ticketRun, ticketEffectsAt, pskReceiveEffects, pskReplyEffects, pskExtensionsEffects,
        pskFinishedEffects, compatibilityEffects, messageEffects]
    | 1, _ =>
      simp [ticketRun, ticketEffectsAt, pskReplyEffects, compatibilityEffects, messageEffects]
      split <;> simp)

theorem appAt_reachable (n : Nat) (room : n + 2 ≤ 16777216) :
    Reachable ticketCodec crypto pskConfig ⟨appAt n, []⟩ :=
  (appPath n room).reachable (appAt_zero ▸ pskFinished_reachable)

/-- The boundary: two records left under the application key. -/
abbrev edge : Nat := 16777214

/-! ## No ticket: the ordinary cancel, then close -/

theorem edge_room : AlertRoom crypto pskConfig (appAt edge) 2 := by
  obtain ⟨_, _, _, _, suite, epoch, _⟩ := pskFinishedIs
  right
  exact ⟨info, by simp +decide [suite, epoch], by simp [info]⟩

theorem edge_cancelRecord :
    SendRecord ticketCodec crypto pskConfig (appAt edge) 21 (Tls.alertG.enc ⟨1, 90⟩) (appAt (edge + 1))
      (recordBytes ⟨23, 0x0303, inner 21 (Tls.alertG.enc ⟨1, 90⟩) 0⟩) :=
  appAt_record edge 21 _ (by decide) (by decide) (by decide) (fun _ => alert_ne_nil _)
    (by simp [SendContentOk]; rfl)

/-- After the ordinary cancel. -/
def edgeCanceled : State := { appAt (edge + 1) with writeCanceled := true }

theorem edge_cancel :
    Step ticketCodec crypto pskConfig (appAt edge) .cancel edgeCanceled
      [.wire (recordBytes ⟨23, 0x0303, inner 21 (Tls.alertG.enc ⟨1, 90⟩) 0⟩)] := by
  obtain ⟨failed, closed, canceled, _⟩ := pskFinishedIs
  exact Step.cancel _ _ _ failed closed canceled edge_room edge_cancelRecord pskFinished_more.1

/-- Every cancel there is the ordinary one: the write side stays open and
one record is left. -/
theorem edge_cancel_only {d : State} {effects : List Effect}
    (step : Step ticketCodec crypto pskConfig (appAt edge) .cancel d effects) :
    d.writeClosed = false ∧ ∃ wire, effects = [.wire wire] := by
  rcases step.cancel_cases with ⟨_, d', wire, record, rfl, rfl⟩ | ⟨room, _⟩
  · have same := record.same
    unfold SameButWrite at same
    refine ⟨?_, wire, rfl⟩
    show d'.writeClosed = false
    rw [same]; exact pskFinishedIs.2.1
  · exact absurd edge_room room

/-- The cancel and its drain, from the boundary. -/
theorem edge_cancelPath :
    Path ticketCodec crypto pskConfig ⟨appAt edge, []⟩ [.input .cancel, .drain]
      [.silent, .output (some (.wire (recordBytes ⟨23, 0x0303, inner 21 (Tls.alertG.enc ⟨1, 90⟩) 0⟩)))]
      ⟨edgeCanceled, []⟩ := by
  have cancel := Transition.input (w := ticketCodec) (k := crypto) (cfg := pskConfig) _ _ [] _
    .cancel edge_cancel (by simp)
  rw [queueAfter_nil] at cancel
  exact Path.cons cancel (Path.cons (Transition.drain _ _ _) (Path.nil _))

/-- After the ordinary cancel one record is left, exactly: the alert key is
at sequence 2^24 - 1. -/
theorem edgeCanceled_last : (recordTraffic pskConfig edgeCanceled 21).sequence + 1 = 16777216 := by
  simp [edgeCanceled]

/-- Section 6.1: with no ticket, the ordinary cancel and then close_notify,
on the last record of the key, from a reachable endpoint. -/
theorem boundary_cancel_then_close :
    Reachable ticketCodec crypto pskConfig ⟨appAt edge, []⟩ ∧
    ∃ d wire, SendRecord ticketCodec crypto pskConfig edgeCanceled 21 (Tls.alertG.enc ⟨1, 0⟩) d wire ∧
    Path ticketCodec crypto pskConfig ⟨appAt edge, []⟩
      [.input .cancel, .drain, .input .close, .drain, .drain]
      [.silent, .output (some (.wire (recordBytes ⟨23, 0x0303, inner 21 (Tls.alertG.enc ⟨1, 90⟩) 0⟩))),
        .silent, .output (some (.wire wire)), .output (some .closeWrite)]
      ⟨{ d with writeClosed := true }, []⟩ := by
  obtain ⟨failed, closed, _⟩ := pskFinishedIs
  have reach := appAt_reachable edge (by decide)
  have canceledReach := edge_cancelPath.reachable reach
  obtain ⟨d, wire, record⟩ := reachable_alert_record ticketSupported canceledReach failed closed ⟨1, 0⟩
  refine ⟨reach, d, wire, record, ?_⟩
  have close := Transition.input (w := ticketCodec) (k := crypto) (cfg := pskConfig) _ _ [] _ .close
    (Step.close edgeCanceled _ _ failed closed record pskFinished_more.1) (by simp)
  rw [queueAfter_nil] at close
  exact edge_cancelPath.append (Path.cons close
    (Path.cons (Transition.drain _ _ _) (Path.cons (Transition.drain _ _ _) (Path.nil _))))

/-! ## After a ticket: the last record, and `cancelClose` -/

/-- The server after its NewSessionTicket at the boundary: one record left. -/
def edgeTicketed : State :=
  commitMessage ticketCodec crypto pskConfig (appAt (edge + 1)) .server (.newSessionTicket ticket)
    .clientStart

def edgeTicketEffects : List Effect :=
  [.wire ticketWire] ++
    compatibilityEffects ticketCodec pskConfig (appAt edge) [.newSessionTicket ticket] ++
    messageEffects ticketCodec crypto pskConfig (appAt edge) .server (.newSessionTicket ticket)

/-- The ticket of `ticketStep`, sent at the boundary: a handshake record
leaves one record (decision 1). -/
theorem edge_ticket :
    Step ticketCodec crypto pskConfig (appAt edge) (.send (.newSessionTicket ticket)) edgeTicketed
      edgeTicketEffects := by
  obtain ⟨failed, closed, canceled, phase, suite, epoch, sequence, _, _, request, client, server,
    nonces, _⟩ := pskFinishedIs
  have record : SendRecord ticketCodec crypto pskConfig (appAt edge) 22
      (encode (.newSessionTicket ticket)) (appAt (edge + 1)) ticketWire :=
    appAt_record edge 22 _ (by decide) (by simp [recordReserve]) (by decide +kernel)
      (by decide +kernel) (by simp +decide [SendContentOk])
  have chunk : SendChunks ticketCodec crypto pskConfig (appAt edge)
      (encode (.newSessionTicket ticket)) (appAt (edge + 1)) [.wire ticketWire] := by
    simpa only [List.append_nil] using
      SendChunks.more (appAt edge) _ _ (encode (.newSessionTicket ticket)) []
        ticketWire [] (by decide +kernel) record (SendChunks.done _)
  exact Step.send (appAt edge) _ (.newSessionTicket ticket) .clientStart _ failed closed canceled
    (by simp [phase, request, client, server])
    (by simp +decide [request, client, server, phase])
    (by simp +decide [nonces, request, client, server, phase])
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.newSessionTicketG, Tls.extsG,
      Tls.listVec, Tls.Bound.Holds, Tls.vec])
    chunk chunk.one_record pskFinished_more.1 _ _ (Emit.all _ _)

theorem pskFinished_nonces : pskFinished.ticketNonces = [] :=
  pskFinishedIs.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem edgeTicketed_write : edgeTicketed.write = (appAt (edge + 1)).write := by
  simp [edgeTicketed, commitMessage, applyMessage, append, pskFinished_nonces]

theorem edgeTicketed_flags :
    edgeTicketed.failed = false ∧ edgeTicketed.writeClosed = false ∧
    edgeTicketed.writeCanceled = false ∧ edgeTicketed.outgoing = [] ∧
    edgeTicketed.suite = 0x1301 := by
  obtain ⟨failed, closed, canceled, _, suite, _⟩ := pskFinishedIs
  refine ⟨by rw [edgeTicketed, commit_failed]; exact failed,
    by rw [edgeTicketed, commit_writeClosed]; exact closed,
    by rw [edgeTicketed, commit_writeCanceled]; exact canceled,
    by rw [edgeTicketed, commitMessage_outgoing]; exact pskFinished_more.1, ?_⟩
  simp [edgeTicketed, commitMessage, applyMessage, append, suite, pskFinished_nonces]

theorem edgeTicketed_no_room : ¬ AlertRoom crypto pskConfig edgeTicketed 2 := by
  obtain ⟨_, _, _, _, _, epoch, _⟩ := pskFinishedIs
  rintro (plain | ⟨found, lookup, room⟩)
  · simp [edgeTicketed_write, epoch] at plain
  · have seq : (recordTraffic pskConfig edgeTicketed 21).sequence = edge + 1 := by
      simp [edgeTicketed_write]
    have lim : found.recordLimit = 16777216 := by
      have known : crypto.suite (trafficSuite edgeTicketed (recordTraffic pskConfig edgeTicketed 21)) =
          some info := by
        simp +decide [edgeTicketed_write, edgeTicketed_flags.2.2.2.2, epoch]
      rw [known] at lookup
      rw [← Option.some.inj lookup]
      rfl
    rw [seq, lim] at room
    have : edge = 16777214 := rfl
    omega


/-- Sections 5.5 and 6.1: after the ticket takes the next-to-last record,
`.cancel` is `cancelClose` (close_notify alone on the last record, both
flags set), it exists, and every cancel there is that one. -/
theorem boundary_ticket_cancelClose :
    Reachable ticketCodec crypto pskConfig ⟨edgeTicketed, []⟩ ∧
    (∃ d wire, Step ticketCodec crypto pskConfig edgeTicketed .cancel d [.wire wire, .closeWrite] ∧
      d.writeClosed = true ∧ d.writeCanceled = true) ∧
    ∀ d effects, Step ticketCodec crypto pskConfig edgeTicketed .cancel d effects →
      d.writeClosed = true ∧ ∃ wire, effects = [.wire wire, .closeWrite] := by
  obtain ⟨failed, closed, canceled, outgoing, _⟩ := edgeTicketed_flags
  have reach : Reachable ticketCodec crypto pskConfig ⟨edgeTicketed, []⟩ := by
    have t := Transition.input (w := ticketCodec) (k := crypto) (cfg := pskConfig) _ _ [] _ _
      edge_ticket (by simp [edgeTicketEffects, compatibilityEffects, messageEffects])
    rw [queueAfter_nil] at t
    exact (Path.drain _ _ _ _ _).reachable (Reachable.step (appAt_reachable edge (by decide)) t)
  refine ⟨reach, ?_, ?_⟩
  · obtain ⟨d, wire, record⟩ := reachable_alert_record ticketSupported reach failed closed ⟨1, 0⟩
    exact ⟨_, wire, Step.cancelClose _ d wire failed closed canceled edgeTicketed_no_room record
      outgoing, rfl, rfl⟩
  · intro d effects step
    rcases step.cancel_cases with ⟨room, _⟩ | ⟨_, _, wire, _, rfl, rfl⟩
    · exact absurd room edgeTicketed_no_room
    · exact ⟨rfl, wire, rfl⟩

#print axioms appPath
#print axioms boundary_cancel_then_close
#print axioms edge_cancel_only
#print axioms boundary_ticket_cancelClose

end

end HandshakeExample

end TlsEngine
