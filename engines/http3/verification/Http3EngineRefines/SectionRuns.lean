import Http3EngineRefines.CancelRuns
import Http3EngineRefines.Sections
import Http3EngineRefines.Terminal
import Http3EngineRefines.DecoderRuns
import Http3EngineRefines.TooLarge

/-! # Witness runs: a field section begins, is cut short, and blocks

From the engine `new` returns, through `handle`, each state related to a
named spec state, and the spec's `Run` from `initial` (RFC 9204 sections
2.1.2, 2.2.1 and 4.5.1.1; RFC 9114 sections 4.1 and 7.1).

`section_run`, on any server: the client's request stream `0` opens
(`server_open_run`), then the header of a HEADERS frame whose section
prefix encodes Required Insert Count 0 (`SectionRequired 0 None 0`). The
row keeps the section (`pending = [.required ⟨0, 0, 0, none⟩]`). Then FIN
on stream `0`, inside the section, closes the connection with
H3_FRAME_ERROR.

`blocked_run`, on a server that advertises a dynamic table of 34 octets
(one entry) and SETTINGS_QPACK_BLOCKED_STREAMS 1 (`blockedServerConfig`):
the section on stream `0` encodes 2, which is Required Insert Count 1, one
insert the decoder has not had. The row is kept, blocked. A second request
stream `4` with the same prefix would be a second blocked stream, past the
limit: QPACK_DECOMPRESSION_FAILED. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-! ## Shared pieces -/

/-- A quiet state closed by a connection error fits every capacity that
meets the floor: one CONNECTION_CLOSE and one notice. -/
theorem quiet_error_bounded {c : Http3Engine.Config} {a : Http3Engine.Connection} (q : Quiet a)
    (err : Http3Engine.Error) {cap : Output.Capacity} (floor : Output.Floor c cap) :
    Output.Bounded cap (Http3Engine.connectionError a err) := by
  have hl : (Http3Engine.connectionError a err).lower = [.close err] := by
    simp [Http3Engine.connectionError, Http3Engine.emit, q.lower]
  have hu : (Http3Engine.connectionError a err).upper = [.closed (.application err.code)] := by
    simp [Http3Engine.connectionError, Http3Engine.emit, q.upper]
  have hd : Output.deferred (Http3Engine.connectionError a err) = 0 := by
    simp [Output.deferred, Http3Engine.connectionError, Http3Engine.emit, q.deferred, q.feedback]
  have ho : (Http3Engine.connectionError a err).qpack.outstanding = [] := by
    simp [Http3Engine.connectionError, Http3Engine.emit, q.outstanding]
  have m : Output.mandatoryCharge [Http3Engine.Lower.close err] = 1 := rfl
  have ap : Output.applicationCharge [Http3Engine.Lower.close err] = 0 := rfl
  have up : ([Http3Engine.Upper.closed (.application err.code)].map Output.upper).sum = 1 := rfl
  have fl := floor.1
  have fu := floor.2.1
  have fi := floor.2.2.1
  unfold Output.startupCharge at fl
  unfold Output.receiveCharge at fu
  unfold Output.receiveItems at fi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; omega
  · rw [hu, up]; omega
  · refine ⟨by rw [ho]; simp [Http3Engine.outstandingStorage], ?_, ?_⟩
    · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
    · rw [hu]; simp; omega

/-- A peer request row whose section has begun: encoded Required Insert
Count `enc`, reconstructed `req`, while the decoder had no insert. -/
def begunRow (enc req : Nat) : Http3Engine.Stream :=
  { requestRow with pending := [.required ⟨enc, req, 0, none⟩] }

/-- The same row in the engine. -/
def engineBegunRow (enc req : U64) : fictionet_engine_http3.Row :=
  { engineRequestRow with pending := .Required ⟨enc, req, 0#u64, none⟩ }

theorem engine_begun_row (enc req : U64) : row (engineBegunRow enc req) = begunRow enc.val req.val := by
  simp [row, engineBegunRow, engineRequestRow, begunRow, requestRow, kind, requiredSection]

theorem quiet_opened (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Quiet (serverOpened c n) :=
  quiet_put (quiet_sent c n 3) 0 requestRow

theorem opened_streams (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) :
    (serverOpened c n).streams id = if id = 0 then some requestRow else if id = 3 then some controlRow else none := by
  by_cases h0 : id = 0
  · simp [serverOpened, Http3Engine.putStream, h0]
  · by_cases h3 : id = 3
    · simp [serverOpened, Http3Engine.putStream, controlSent, controlOpened, h3]
    · simp [serverOpened, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, h0, h3]

theorem opened_inserts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (serverOpened c n).qpack.decoding.insertCount = 0 := by
  simp [serverOpened, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial]

theorem opened_request_reads : (!requestRow.receivingOpen || requestRow.kind == .ignored) = false := rfl

/-- A HEADERS frame is in place on a fresh request row (RFC 9114 section
4.1). -/
theorem opened_headers_placed (c : Http3Engine.Config) (s : Http3Engine.Connection) :
    Http3Engine.placementError c s requestRow (.headers ⟨0, 0, 0, false, 0, []⟩) = none := by
  simp [Http3Engine.placementError, requestRow]

/-- `receiveSectionRequired` on request stream `0` of `serverOpened` when
the reconstructed count is `req` and the blocked-stream limit holds. -/
theorem receive_section_opened {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (enc req : Nat)
    (hreq : Http3Engine.reconstructRequired (Http3Engine.settingsValues c.localSettings).table 0 enc = some req)
    (hnb : ¬ Http3Engine.BlockedLimitExceeded (Http3Engine.settingsValues c.localSettings).blocked
      (Http3Engine.Blocked (Http3Engine.putStream (serverOpened c n) 0 (begunRow enc req)))) :
    Http3Engine.receiveSectionRequired c (serverOpened c n) 0 none enc =
      Http3Engine.putStream (serverOpened c n) 0 (begunRow enc req) := by
  have h0 : (serverOpened c n).streams 0 = some requestRow := by simp [opened_streams]
  simp only [Http3Engine.receiveSectionRequired, h0, opened_request_reads, opened_headers_placed,
    opened_inserts, hreq, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hx
    exact absurd (by rw [opened_inserts] at hx; exact hx) hnb
  · simp [begunRow, opened_inserts]

/-- A row that receives, with no section begun, is a framed source ready
for a section. -/
theorem opened_core_step (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (enc : Nat) :
    Http3Engine.CoreStep c (serverOpened c n) (.sectionRequired 0 none enc)
      (Http3Engine.receiveSectionRequired c (serverOpened c n) 0 none enc) := by
  have h0 : (serverOpened c n).streams 0 = some requestRow := by simp [opened_streams]
  exact .sectionRequired _ 0 none enc (fun _ h => by cases h)
    ⟨requestRow, h0, by simp [Http3Engine.FramedSource, requestRow]⟩
    (fun r hr => by rw [h0] at hr; cases hr; rfl)

/-- From `serverOpened`, `handle` takes `SectionRequired 0 None enc` to the
named successor `a1`. -/
theorem section_taken {c : Http3Engine.Config} {n : Http3Engine.Negotiated} {s : Engine ROWS LOWER UPPER}
    (rel : Rel c s (serverOpened c n)) (server : c.role = .server) (enc : U64) {a1 : Http3Engine.Connection}
    (e1 : Http3Engine.receiveSectionRequired c (serverOpened c n) 0 none enc.val = a1)
    (live : a1.closed = false ∨ a1.streams = (serverOpened c n).streams)
    (bounded : Output.Bounded (capacity s.config) a1) :
    ∃ s', Http3.handle s (.SectionRequired 0#u64 none enc) = ok (.Ok (), s') ∧ Rel c s' a1 ∧
      Http3Engine.Step c (serverOpened c n) (.sectionRequired 0 none enc.val) a1 := by
  have qo := quiet_opened c n
  have ready : Http3Engine.InputReady c (serverOpened c n)
      (.sectionRequired (0#u64).val ((none : Option U64).map (·.val)) enc.val) := by
    simp [Http3Engine.InputReady, qo.restart, server]
  have st : Http3Engine.Step c (serverOpened c n) (.sectionRequired 0 none enc.val) a1 := by
    rw [← e1]
    exact step_core rel.toCore qo.closed ready (opened_core_step c n enc.val) (by rw [e1]; exact live)
  obtain ⟨o, ho, hp, hto⟩ := live_section_required rel qo.closed 0#u64 none enc ready
  cases o with
  | none => exact absurd ⟨_, st⟩ hp
  | some p =>
    obtain ⟨_, charge, commit⟩ := hto _ rfl
    have e1' : Http3Engine.receiveSectionRequired c (serverOpened c n) (0#u64).val
        ((none : Option U64).map (·.val)) enc.val = a1 := e1
    rw [e1'] at charge commit
    obtain ⟨s', h', rel'⟩ := handle_taken (ev := .SectionRequired 0#u64 none enc)
      (e := .sectionRequired (0#u64).val ((none : Option U64).map (·.val)) enc.val)
      rel qo.closed rfl trivial ready ho charge commit bounded
    exact ⟨s', h', rel', st⟩

/-! ## A section begins, and FIN cuts it short -/

/-- After the section prefix on stream `0` encoded Required Insert Count
0: the row keeps the section. -/
def sectionBegun (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (serverOpened c n) 0 (begunRow 0 0)

/-- Then after FIN on stream `0` inside the section: the row stops
receiving and forgets the section, and the connection closes with
H3_FRAME_ERROR. -/
def sectionTruncated (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.connectionError
    (Http3Engine.putStream (sectionBegun c n) 0 (row (truncRow (engineBegunRow 0#u64 0#u64)))) (error .Frame)

theorem begun_not_blocked (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) :
    ¬ Http3Engine.Blocked (sectionBegun c n) id := by
  rintro ⟨r, hr, hb⟩
  have hi : (sectionBegun c n).qpack.decoding.insertCount = 0 := by
    simp [sectionBegun, Http3Engine.putStream, opened_inserts]
  simp only [Http3Engine.DependenciesPresent, Http3Engine.PrefixDependenciesPresent, hi] at hb
  simp only [sectionBegun, Http3Engine.putStream, opened_streams] at hr
  split_ifs at hr <;> cases hr <;>
    simp [Http3Engine.DependenciesPresent, Http3Engine.PrefixDependenciesPresent, begunRow, requestRow,
      controlRow] at hb

theorem section_begun_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.receiveSectionRequired c (serverOpened c n) 0 none 0 = sectionBegun c n := by
  apply receive_section_opened n 0 0 (by simp [Http3Engine.reconstructRequired, Qpack.decodeRequiredInsertCount])
  rintro ⟨ids, -, hlen, hall⟩
  obtain ⟨id, hid⟩ : ∃ id, id ∈ ids := ⟨ids[0]'(by omega), List.getElem_mem _⟩
  exact begun_not_blocked c n id (hall id hid)

theorem section_begun_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (sectionBegun c n).streams 0 = some (begunRow 0 0) ∧
    (begunRow 0 0).pending = [.required ⟨0, 0, 0, none⟩] ∧ (sectionBegun c n).closed = false ∧
    (sectionBegun c n).lower = [] ∧ (sectionBegun c n).upper = [] := by
  have qo := quiet_opened c n
  simp [sectionBegun, Http3Engine.putStream, begunRow, qo.closed, qo.lower, qo.upper]

theorem section_truncated_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (sectionTruncated c n).closed = true ∧ (sectionTruncated c n).lower = [.close .frame] ∧
    (sectionTruncated c n).upper = [.closed (.application Http3Engine.Error.frame.code)] ∧
    (sectionTruncated c n).streams 0 = some { requestRow with receivingOpen := false } := by
  have qo := quiet_opened c n
  simp [sectionTruncated, sectionBegun, Http3Engine.connectionError, Http3Engine.emit, Http3Engine.putStream,
    qo.lower, qo.upper, error, row, truncRow, engineBegunRow, engineRequestRow, requestRow, kind]

/-- A server takes the client's request stream `0`, the prefix of a
HEADERS frame's section with Required Insert Count 0, and FIN inside that
section. The row keeps the section; FIN closes with H3_FRAME_ERROR. -/
theorem section_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1 s2 s3, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧ Rel c s1 (serverOpened c n) ∧
      Http3.handle s1 (.SectionRequired 0#u64 none 0#u64) = ok (.Ok (), s2) ∧ Rel c s2 (sectionBegun c n) ∧
      (sectionBegun c n).streams 0 = some (begunRow 0 0) ∧
      (begunRow 0 0).pending = [.required ⟨0, 0, 0, none⟩] ∧
      Http3.handle s2 (.Finish 0#u64) = ok (.Ok (), s3) ∧ Rel c s3 (sectionTruncated c n) ∧
      (sectionTruncated c n).closed = true ∧ (sectionTruncated c n).lower = [.close .frame] ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0,
          .sectionRequired 0 none 0, .finish 0] (sectionTruncated c n) := by
  obtain ⟨s1, t1, rel1, run1, _⟩ := server_open_run hc n setup attempted accepted remembered server s started
  have qb : Quiet (sectionBegun c n) := quiet_put (quiet_opened c n) 0 _
  obtain ⟨s2, h2, rel2, st2⟩ := section_taken rel1 server 0#u64 (section_begun_eq (c := c) n) (Or.inl qb.closed)
    (quiet_bounded qb _)
  -- FIN inside the section
  have hv : (sectionBegun c n).streams (0#u64).val = some (row (engineBegunRow 0#u64 0#u64)) := by
    rw [engine_begun_row]; simp [sectionBegun, Http3Engine.putStream]
  have ready : Http3Engine.InputReady c (sectionBegun c n) (.finish (0#u64).val) := by
    simp [Http3Engine.InputReady, qb.restart, server]
  have hgo : Http3Engine.VarInt (0#u64).val ∧ Http3Engine.ProviderReceiveDirection c.role (0#u64).val := by
    simp [Http3Engine.VarInt, Http3Engine.ProviderReceiveDirection]
  obtain ⟨p, hp, st3, charge, commit⟩ := finish_truncated_live rel2 qb.closed 0#u64 ready hgo hv rfl
    (by simp [engineBegunRow])
  obtain ⟨s3, h3, rel3⟩ := handle_taken (ev := .Finish 0#u64) (e := .finish (0#u64).val)
    rel2 qb.closed rfl trivial ready hp charge commit
    (quiet_error_bounded (quiet_put qb 0 _) _ rel2.floor)
  obtain ⟨b0, bp, -⟩ := section_begun_facts c n
  obtain ⟨tc, tl, -⟩ := section_truncated_facts c n
  exact ⟨s1, s2, s3, t1, rel1, h2, rel2, b0, bp, h3, rel3, tc, tl,
    run_append run1 (.cons _ _ _ _ _ st2 (.cons _ _ _ _ _ st3 (.nil _)))⟩

/-! ## The rest of the prefix (`sectionPrefix`) -/

/-- Sign 0 and Delta Base 5 after the encoded count 0: Base 5. -/
def basePrefix : fictionet_proto_qpack.qpack.Prefix := ⟨0#u64, false, 5#u64⟩

/-- Sign 1 and Delta Base 0 against Required Insert Count 0: Base -1. -/
def negativePrefix : fictionet_proto_qpack.qpack.Prefix := ⟨0#u64, true, 0#u64⟩

/-- The request row holding the whole prefix of `basePrefix`. -/
def startedRow0 : Http3Engine.Stream :=
  { requestRow with pending := [.started ⟨⟨0, false, 5⟩, 0, 5, 0, none⟩] }

/-- After `basePrefix` on stream `0`. -/
def sectionStarted (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (sectionBegun c n) 0 startedRow0

/-- After `negativePrefix` on stream `0` instead. -/
def prefixFailed (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.connectionError (sectionBegun c n) .decompression

theorem begun_streams (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (sectionBegun c n).streams 0 = some (begunRow 0 0) := by
  simp [sectionBegun, Http3Engine.putStream]

theorem begun_prefix_ready (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (pfx : Qpack.Interface.Prefix)
    (henc : pfx.encodedRequired = 0) : Http3Engine.PrefixReady (sectionBegun c n) 0 none pfx :=
  ⟨begunRow 0 0, ⟨0, 0, 0, none⟩, begun_streams c n, rfl, rfl, rfl, henc.symm, Nat.zero_le _,
    fun _ hk => by simp [begunRow, requestRow] at hk⟩

theorem begun_core_step (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (p : fictionet_proto_qpack.qpack.Prefix)
    (henc : p.insert_count.val = 0) :
    Http3Engine.CoreStep c (sectionBegun c n) (.sectionPrefix 0 none (prefixOf p))
      (Http3Engine.receiveSectionPrefix c (sectionBegun c n) 0 none (prefixOf p)) :=
  .sectionPrefix _ 0 none _ (fun _ h => by cases h) (begun_prefix_ready c n _ henc)

theorem section_started_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.receiveSectionPrefix c (sectionBegun c n) 0 none (prefixOf basePrefix) = sectionStarted c n := by
  have pr := begun_prefix_ready c n (prefixOf basePrefix) (by simp [prefixOf, basePrefix])
  unfold Http3Engine.receiveSectionPrefix
  simp only [begun_streams, begunRow, requestRow]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr pr))]
  simp [Http3Engine.reconstructRequired, Qpack.decodeRequiredInsertCount,
    Http3Engine.prefixBase, Qpack.decodeBase, sectionStarted, startedRow0, prefixOf, basePrefix, requestRow]

theorem prefix_failed_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.receiveSectionPrefix c (sectionBegun c n) 0 none (prefixOf negativePrefix) = prefixFailed c n := by
  have pr := begun_prefix_ready c n (prefixOf negativePrefix) (by simp [prefixOf, negativePrefix])
  unfold Http3Engine.receiveSectionPrefix
  simp only [begun_streams, begunRow, requestRow]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr pr))]
  simp [Http3Engine.reconstructRequired, Qpack.decodeRequiredInsertCount,
    Http3Engine.prefixBase, Qpack.decodeBase, prefixFailed, prefixOf, negativePrefix]

/-- From `sectionBegun`, `handle` takes `SectionPrefix 0 None p` to the
named successor `a1`. -/
theorem prefix_taken {c : Http3Engine.Config} {n : Http3Engine.Negotiated} {s : Engine ROWS LOWER UPPER}
    (rel : Rel c s (sectionBegun c n)) (server : c.role = .server) (p : fictionet_proto_qpack.qpack.Prefix)
    (henc : p.insert_count.val = 0) {a1 : Http3Engine.Connection}
    (e1 : Http3Engine.receiveSectionPrefix c (sectionBegun c n) 0 none (prefixOf p) = a1)
    (live : a1.closed = false ∨ a1.streams = (sectionBegun c n).streams)
    (bounded : Output.Bounded (capacity s.config) a1) :
    ∃ s', Http3.handle s (.SectionPrefix 0#u64 none p) = ok (.Ok (), s') ∧ Rel c s' a1 ∧
      Http3Engine.Step c (sectionBegun c n) (.sectionPrefix 0 none (prefixOf p)) a1 := by
  have qb : Quiet (sectionBegun c n) := quiet_put (quiet_opened c n) 0 _
  have ready : Http3Engine.InputReady c (sectionBegun c n)
      (.sectionPrefix (0#u64).val ((none : Option U64).map (·.val)) (prefixOf p)) := by
    simp [Http3Engine.InputReady, qb.restart, server]
  have st : Http3Engine.Step c (sectionBegun c n) (.sectionPrefix 0 none (prefixOf p)) a1 := by
    rw [← e1]
    exact step_core rel.toCore qb.closed ready (begun_core_step c n p henc) (by rw [e1]; exact live)
  obtain ⟨o, ho, hp, hto⟩ := live_section_prefix rel qb.closed 0#u64 none p ready
  cases o with
  | none => exact absurd ⟨_, st⟩ hp
  | some q =>
    obtain ⟨_, charge, commit⟩ := hto _ rfl
    have e1' : Http3Engine.receiveSectionPrefix c (sectionBegun c n) (0#u64).val
        ((none : Option U64).map (·.val)) (prefixOf p) = a1 := e1
    rw [e1'] at charge commit
    obtain ⟨s', h', rel'⟩ := handle_taken (ev := .SectionPrefix 0#u64 none p)
      (e := .sectionPrefix (0#u64).val ((none : Option U64).map (·.val)) (prefixOf p))
      rel qb.closed rfl trivial ready ho charge commit bounded
    exact ⟨s', h', rel', st⟩

/-! ## The section is too large (`sectionTooLarge`, RFC 9114 sections 4.2.2 and 10.5.1) -/

/-- `startedRow0` in the engine. -/
def engineStartedRow0 : fictionet_engine_http3.Row :=
  { engineRequestRow with pending := .Started ⟨0#u64, false, 5#u64, 0#u64, 0#u64, none⟩ }

theorem engine_started_row : row engineStartedRow0 = startedRow0 := by
  simp [row, kind, startedRow0, requestRow, engineStartedRow0, engineRequestRow, startedSection, pendingOf,
    sendingOf, Http3Engine.prefixBase]
  decide

/-- After the section on stream `0` needs more than the field section limit:
the 431 response, FIN and STOP_SENDING with H3_NO_ERROR, and a Stream
Cancellation owed when the decoder table is in use. -/
def tooLargeSent (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  refusedLarge (sectionStarted c n) 0 engineStartedRow0 (decide (Http3Engine.DecoderRequired c))

theorem too_large_sent_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.receiveSectionTooLarge c (sectionStarted c n) 0 = tooLargeSent c n := by
  have h0 : (sectionStarted c n).streams 0 = some (row engineStartedRow0) := by
    rw [engine_started_row]; simp [sectionStarted, Http3Engine.putStream]
  rw [too_large_eq server h0 rfl rfl rfl rfl]
  simp [tooLargeSent, engineStartedRow0, engineRequestRow]

/-- The 431 response from a quiet state fits a capacity with room for it:
15 in the application budget, two application descriptors, and the floor's
mandatory budget for STOP_SENDING and the owed Stream Cancellation. -/
theorem large_bounded {c : Http3Engine.Config} {a : Http3Engine.Connection} (q : Quiet a) (w : Nat)
    (v : fictionet_engine_http3.Row) (abandon : Bool) {cap : Output.Capacity} (floor : Output.Floor c cap)
    (room : 15 ≤ cap.lower ∧ 2 ≤ cap.lowerItems) : Output.Bounded cap (refusedLarge a w v abandon) := by
  obtain ⟨oA, oM, oI⟩ := largeOut_charges w
  have hl : (refusedLarge a w v abandon).lower = largeOut w := by
    simp [refusedLarge, Http3Engine.emit, largeMid_lower, q.lower]
  have hu : (refusedLarge a w v abandon).upper = [] := by
    simp [refusedLarge, Http3Engine.emit, largeMid_upper, q.upper]
  have hd : Output.deferred (refusedLarge a w v abandon) = if abandon then 1 else 0 := by
    have : Output.deferred a = 0 := by simp [Output.deferred, q.deferred, q.feedback]
    simp only [refusedLarge, deferred_emit, largeMid_deferred, this, Nat.zero_add]
  have ho : (refusedLarge a w v abandon).qpack.outstanding = [] := by
    simp [refusedLarge, Http3Engine.emit, largeMid_outstanding, q.outstanding]
  have fl := floor.1
  unfold Output.startupCharge at fl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, oA]; exact room.1
  · rw [hl, oM, hd]; cases abandon <;> simp <;> omega
  · simp [hu]
  · simp [ho, Http3Engine.outstandingStorage]
  · rw [hl, oI]; exact room.2
  · simp [hu]

/-- From `sectionStarted`, a server takes `SectionTooLarge 0 m` for a size
past its field section limit and at least one line's 32: the row ends both
halves and the 431 response, FIN and STOP_SENDING go out. -/
theorem too_large_taken {c : Http3Engine.Config} {n : Http3Engine.Negotiated} {s : Engine ROWS LOWER UPPER}
    (rel : Rel c s (sectionStarted c n)) (server : c.role = .server) (m : U64) (over : c.fieldMax < m.val)
    (low : 32 ≤ m.val) (room : 15 ≤ s.config.capacity.lower.val ∧ 2 ≤ s.config.capacity.lower_items.val) :
    ∃ s', Http3.handle s (.SectionTooLarge 0#u64 m) = ok (.Ok (), s') ∧ Rel c s' (tooLargeSent c n) ∧
      Http3Engine.Step c (sectionStarted c n) (.sectionTooLarge 0 m.val) (tooLargeSent c n) := by
  have qs : Quiet (sectionStarted c n) := quiet_put (quiet_put (quiet_opened c n) 0 _) 0 _
  have ready : Http3Engine.InputReady c (sectionStarted c n) (.sectionTooLarge (0#u64).val m.val) := by
    simp [Http3Engine.InputReady, qs.restart, server]
  have h0 : (sectionStarted c n).streams 0 = some startedRow0 := by simp [sectionStarted, Http3Engine.putStream]
  have cs : Http3Engine.CoreStep c (sectionStarted c n) (.sectionTooLarge 0 m.val) (tooLargeSent c n) := by
    rw [← too_large_sent_eq n server]
    exact (sectionTooLarge_iff m.hBounds).mpr ⟨rfl, ⟨over, startedRow0, _, h0, rfl, rfl⟩, low⟩
  have st : Http3Engine.Step c (sectionStarted c n) (.sectionTooLarge 0 m.val) (tooLargeSent c n) :=
    step_core rel.toCore qs.closed ready cs (Or.inl (by rw [tooLargeSent, refusedLarge_closed]; exact qs.closed))
  obtain ⟨o, ho, hp, hto⟩ := live_section_too_large rel qs.closed 0#u64 m ready
  cases o with
  | none => exact absurd ⟨_, st⟩ hp
  | some q =>
    obtain ⟨_, charge, commit⟩ := hto _ rfl
    have e1 : Http3Engine.receiveSectionTooLarge c (sectionStarted c n) (0#u64).val = tooLargeSent c n :=
      too_large_sent_eq n server
    rw [e1] at charge commit
    obtain ⟨s', h', rel'⟩ := handle_taken (ev := .SectionTooLarge 0#u64 m) (e := .sectionTooLarge (0#u64).val m.val)
      rel qs.closed rfl trivial ready ho charge commit
      (large_bounded qs _ _ _ rel.floor (by simpa [capacity] using room))
    exact ⟨s', h', rel', st⟩

/-- A server takes the client's request stream `0`, the prefix of a
HEADERS section with Required Insert Count 0, then the rest of the prefix:
sign 0 and Delta Base 5. The row holds the whole prefix, Base 5. A second
prefix for the same section has no step and changes nothing. Sign 1 and
Delta Base 0 instead would put the Base below zero:
QPACK_DECOMPRESSION_FAILED (RFC 9204 section 4.5.1.2). -/
theorem prefix_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1 s2 s3 s4, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧ Rel c s1 (serverOpened c n) ∧
      Http3.handle s1 (.SectionRequired 0#u64 none 0#u64) = ok (.Ok (), s2) ∧ Rel c s2 (sectionBegun c n) ∧
      Http3.handle s2 (.SectionPrefix 0#u64 none basePrefix) = ok (.Ok (), s3) ∧ Rel c s3 (sectionStarted c n) ∧
      s3.config = cfg ∧
      (sectionStarted c n).streams 0 = some startedRow0 ∧
      startedRow0.pending = [.started ⟨⟨0, false, 5⟩, 0, 5, 0, none⟩] ∧
      Http3.handle s3 (.SectionPrefix 0#u64 none basePrefix) = ok (.Err .Pending, s3) ∧
      Http3.handle s2 (.SectionPrefix 0#u64 none negativePrefix) = ok (.Ok (), s4) ∧
      Rel c s4 (prefixFailed c n) ∧ (prefixFailed c n).closed = true ∧
      (prefixFailed c n).lower = [.close .decompression] ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0,
          .sectionRequired 0 none 0, .sectionPrefix 0 none ⟨0, false, 5⟩] (sectionStarted c n) := by
  obtain ⟨s1, t1, rel1, run1, _, cfg1⟩ := server_open_run hc n setup attempted accepted remembered server s
    started
  have qb : Quiet (sectionBegun c n) := quiet_put (quiet_opened c n) 0 _
  obtain ⟨s2, h2, rel2, st2⟩ := section_taken rel1 server 0#u64 (section_begun_eq (c := c) n) (Or.inl qb.closed)
    (quiet_bounded qb _)
  have qs : Quiet (sectionStarted c n) := quiet_put qb 0 _
  obtain ⟨s3, h3, rel3, st3⟩ := prefix_taken rel2 server basePrefix rfl (section_started_eq c n)
    (Or.inl qs.closed) (quiet_bounded qs _)
  obtain ⟨s4, h4, rel4, _⟩ := prefix_taken rel2 server negativePrefix rfl (prefix_failed_eq c n)
    (Or.inr (by simp [prefixFailed, Http3Engine.connectionError, Http3Engine.emit]))
    (quiet_error_bounded qb _ rel2.floor)
  -- a second prefix: the row holds a whole prefix, so no step
  have h0 : (sectionStarted c n).streams 0 = some startedRow0 := by
    simp [sectionStarted, Http3Engine.putStream]
  have nostep : ¬ ∃ a', Http3Engine.Step c (sectionStarted c n)
      (.sectionPrefix (0#u64).val ((none : Option U64).map (·.val)) (prefixOf basePrefix)) a' := by
    refine no_step (fun a' hcs => ?_) (by simp) (by simp)
    cases hcs with
    | sectionPrefix _ _ _ _ rdy =>
      obtain ⟨r, _, hr, _, hpend, _⟩ := rdy
      have h0' : (sectionStarted c n).streams (0#u64).val = some startedRow0 := h0
      rw [h0'] at hr; cases hr
      simp [startedRow0] at hpend
  have refused := refused_no_step rel3 (ev := .SectionPrefix 0#u64 none basePrefix)
    (e := .sectionPrefix (0#u64).val ((none : Option U64).map (·.val)) (prefixOf basePrefix)) rfl nostep
  have hw : Output.world (.sectionPrefix (0#u64).val ((none : Option U64).map (·.val)) (prefixOf basePrefix)) =
    false := rfl
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at refused
  have hf : (prefixFailed c n).closed = true ∧ (prefixFailed c n).lower = [.close .decompression] := by
    simp [prefixFailed, Http3Engine.connectionError, Http3Engine.emit, qb.lower]
  have cfg3 : s3.config = cfg := by
    rw [handle_config rel2 (ev := .SectionPrefix 0#u64 none basePrefix) rfl h3,
      handle_config rel1 (ev := .SectionRequired 0#u64 none 0#u64) rfl h2, cfg1]
  exact ⟨s1, s2, s3, s4, t1, rel1, h2, rel2, h3, rel3, cfg3, h0, rfl, refused, h4, rel4, hf.1, hf.2,
    run_append run1 (.cons _ _ _ _ _ st2 (.cons _ _ _ _ _ st3 (.nil _)))⟩

/-- `prefix_run` goes on from the whole prefix: `SectionTooLarge 0 m`, for a
size past the field section limit and at least one line's 32, is taken (with
room for the 431 response: 15 in the application budget and two
descriptors). The row ends both halves, and the 431 response, FIN and
STOP_SENDING with H3_NO_ERROR go out (RFC 9114 sections 4.2.2 and 10.5.1).
A size at the field section limit, or below 32, has no step and changes
nothing. -/
theorem too_large_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s))
    (m : U64) (over : cfg.field_max.val < m.val) (low : 32 ≤ m.val)
    (room : 15 ≤ cfg.capacity.lower.val ∧ 2 ≤ cfg.capacity.lower_items.val) :
    ∃ s1 s2 s3 s5, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
      Http3.handle s1 (.SectionRequired 0#u64 none 0#u64) = ok (.Ok (), s2) ∧
      Http3.handle s2 (.SectionPrefix 0#u64 none basePrefix) = ok (.Ok (), s3) ∧ Rel c s3 (sectionStarted c n) ∧
      Http3.handle s3 (.SectionTooLarge 0#u64 m) = ok (.Ok (), s5) ∧ Rel c s5 (tooLargeSent c n) ∧
      (tooLargeSent c n).closed = false ∧ (tooLargeSent c n).lower = largeOut 0 ∧
      (∃ r, (tooLargeSent c n).streams 0 = some r ∧ r.receivingOpen = false ∧ r.sendingOpen = false ∧
        r.sending = { phase := .finished, complete := true } ∧ r.pending = []) ∧
      Http3.handle s3 (.SectionTooLarge 0#u64 cfg.field_max) = ok (.Err .Pending, s3) ∧
      Http3.handle s3 (.SectionTooLarge 0#u64 31#u64) = ok (.Err .Pending, s3) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0,
          .sectionRequired 0 none 0, .sectionPrefix 0 none ⟨0, false, 5⟩, .sectionTooLarge 0 m.val]
        (tooLargeSent c n) := by
  obtain ⟨s1, s2, s3, _, t1, _, h2, _, h3, rel3, cfg3, _, _, _, _, _, _, _, run3⟩ :=
    prefix_run hc n setup attempted accepted remembered server s started
  have qs : Quiet (sectionStarted c n) := quiet_put (quiet_put (quiet_opened c n) 0 _) 0 _
  have hfm : c.fieldMax = cfg.field_max.val := hc.fieldMax
  obtain ⟨s5, h5, rel5, st5⟩ := too_large_taken rel3 server m (by omega) low (by rw [cfg3]; exact room)
  have hl5 : (tooLargeSent c n).lower = largeOut 0 ∧ (tooLargeSent c n).closed = false := by
    refine ⟨?_, by rw [tooLargeSent, refusedLarge_closed]; exact qs.closed⟩
    simp [tooLargeSent, refusedLarge, Http3Engine.emit, largeMid_lower, qs.lower]
  have hr5 : ∃ r, (tooLargeSent c n).streams 0 = some r ∧ r.receivingOpen = false ∧ r.sendingOpen = false ∧
      r.sending = { phase := .finished, complete := true } ∧ r.pending = [] := by
    refine ⟨row (largeRow engineStartedRow0 (decide (Http3Engine.DecoderRequired c))), ?_, rfl, rfl, rfl, rfl⟩
    unfold tooLargeSent refusedLarge largeMid oweFeedback
    split <;> simp [Http3Engine.emit, Http3Engine.putStream]
  -- at the limit, or below one line's 32: no step, nothing changes
  have small : ∀ k : U64, (k.val ≤ c.fieldMax ∨ k.val < 32) →
      Http3.handle s3 (.SectionTooLarge 0#u64 k) = ok (.Err .Pending, s3) := by
    intro k hk
    have none_ : ¬ ∃ a', Http3Engine.Step c (sectionStarted c n) (.sectionTooLarge (0#u64).val k.val) a' := by
      refine no_step (fun a' hcs => ?_) (by simp) (by simp)
      obtain ⟨_, ⟨over', _⟩, low'⟩ := (sectionTooLarge_iff k.hBounds).mp hcs
      omega
    have r := refused_no_step rel3 (ev := .SectionTooLarge 0#u64 k) (e := .sectionTooLarge (0#u64).val k.val)
      rfl none_
    have hw : Output.world (.sectionTooLarge (0#u64).val k.val) = false := rfl
    simpa only [hw, Bool.false_eq_true, ↓reduceIte] using r
  exact ⟨s1, s2, s3, s5, t1, h2, h3, rel3, h5, rel5, hl5.2, hl5.1, hr5, small _ (Or.inl (by omega)),
    small 31#u64 (Or.inr (by simp)), run_append run3 (.cons _ _ _ _ _ st5 (.nil _))⟩

/-! ## A blocked section and the blocked-stream limit -/

/-- An example server that advertises a dynamic table of 34 octets (one
entry, RFC 9204 section 3.2.1) and SETTINGS_QPACK_BLOCKED_STREAMS 1
(identifier 0x07, section 5), beside the example's reserved setting and
field section limit. Four settings make the startup charge 12, so the
mandatory capacity is 13 (the floor is one more) and the command queue 29. -/
def blockedServerConfig : Http3Engine.Config :=
  { serverConfig with localSettings := [⟨0x21, 0⟩, ⟨6, 16384⟩, ⟨1, 34⟩, ⟨7, 1⟩] }

def exampleBlockedServerConfig : fictionet_engine_http3.Config :=
  { exampleServerConfig with
    decoder_required := true
    settings_count := 4#u64
    capacity := { exampleServerConfig.capacity with mandatory := 13#u64 }
    table_capacity_bytes := 34#u64
    blocked_streams_max := 1#u64 }

theorem exampleBlockedServerConfig_rel : ConfigRel exampleBlockedServerConfig blockedServerConfig where
  role := rfl
  decoder := by decide
  settings := rfl
  fieldMax := by decide
  maxBidirectional := rfl
  bidirectionalCredit := rfl
  maxUnidirectional := rfl
  unidirectionalCredit := rfl
  pushWait := rfl
  idleTimeout := rfl
  rememberedPushes := rfl
  unknownBytes := rfl
  localStreams := rfl
  idempotent := by
    simp [Http3Engine.Examples.config, blockedServerConfig, serverConfig, exampleBlockedServerConfig,
      exampleServerConfig]
  table := by decide
  blocked := by decide

/-- The blocking server is supported by the 110/29/16 build. -/
theorem example_blocked_server_supported : Supported 110#usize 29#usize 16#usize blockedServerConfig := by
  refine ⟨exampleBlockedServerConfig, exampleBlockedServerConfig_rel,
    ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨?_, ?_, ?_, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩⟩
  · simp [Output.startupCharge, capacity, exampleBlockedServerConfig, exampleServerConfig, blockedServerConfig]
  · simp only [Output.receiveCharge, capacity, exampleBlockedServerConfig, exampleServerConfig]
    decide
  · simp only [Output.receiveItems, capacity, exampleBlockedServerConfig, exampleServerConfig]
    decide

/-- The blocking server's configuration is valid: four well-formed,
distinct settings, one of them reserved (RFC 9114 section 7.2.4.1). -/
theorem blockedServerConfig_valid : Http3Engine.ConfigValid blockedServerConfig := by
  obtain ⟨_, b, c, d, _, f, g, h, i, j, _, _⟩ := Http3Engine.Satisfiable.config_valid
  refine ⟨⟨?_, by decide, ⟨⟨0x21, 0⟩, by simp [blockedServerConfig, serverConfig], rfl⟩⟩, b, c, d,
    fun _ => by simp [blockedServerConfig, serverConfig], f, g, h, i, j, by decide, by decide +kernel⟩
  intro setting member
  have same : setting = ⟨0x21, 0⟩ ∨ setting = ⟨6, 16384⟩ ∨ setting = ⟨1, 34⟩ ∨ setting = ⟨7, 1⟩ := by
    simpa [blockedServerConfig, serverConfig] using member
  rcases same with same | same | same | same <;> subst setting <;> unfold Http3Engine.VarInt <;> decide

/-- The blocking server build supports a valid configuration. -/
theorem rust_blocked_server_supported :
    ∃ config n, Http3Engine.ConfigValid config ∧ Http3Engine.NegotiatedValid config n ∧
      (rustEngine 110#usize 29#usize 16#usize).supports config :=
  ⟨blockedServerConfig, Http3Engine.Examples.negotiated, blockedServerConfig_valid,
    by simp [Http3Engine.NegotiatedValid, blockedServerConfig, serverConfig, Http3Engine.Examples.config,
      Http3Engine.Examples.negotiated, Http3Stream.counterBound],
    example_blocked_server_supported⟩

theorem example_blocked_server_new : ∃ s : Engine 110#usize 29#usize 16#usize,
    Http3.new 110#usize 29#usize 16#usize exampleBlockedServerConfig noSetup = ok (some s) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := 110#usize) (LOWER := 29#usize) (UPPER := 16#usize)
    exampleBlockedServerConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered
  cases o with
  | some s => exact ⟨s, ho⟩
  | none =>
    exfalso
    apply hs
    refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨?_, ?_, ?_, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩⟩
    · simp [ScalarValid, blockedServerConfig, serverConfig, Http3Engine.Examples.config]
    · simp [Output.startupCharge, capacity, exampleBlockedServerConfig, exampleServerConfig, blockedServerConfig]
    · simp only [Output.receiveCharge, capacity, exampleBlockedServerConfig, exampleServerConfig]
      decide
    · simp only [Output.receiveItems, capacity, exampleBlockedServerConfig, exampleServerConfig]
      decide

/-- Section 4.5.1.1 with one table entry: encoded 2 is Required Insert
Count 1. -/
theorem blocked_required : Http3Engine.reconstructRequired
    (Http3Engine.settingsValues blockedServerConfig.localSettings).table 0 2 = some 1 := by decide

/-- After the prefix on stream `0` encoded 2: the row keeps a section that
needs one insert. -/
def blockedBegun (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (serverOpened blockedServerConfig n) 0 (begunRow 2 1)

/-- Then after the client's request stream `4` opened. -/
def secondOpened (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (blockedBegun n) 4 requestRow

/-- Then after the same prefix on stream `4`: a second blocked stream,
past the limit of one. -/
def blockedClosed (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.connectionError (secondOpened n) .decompression

theorem blocked_begun_streams (n : Http3Engine.Negotiated) (id : Nat) :
    (blockedBegun n).streams id =
      if id = 0 then some (begunRow 2 1) else if id = 3 then some controlRow else none := by
  by_cases h0 : id = 0
  · simp [blockedBegun, Http3Engine.putStream, h0]
  · simp [blockedBegun, Http3Engine.putStream, h0, opened_streams]

theorem blocked_begun_inserts (n : Http3Engine.Negotiated) :
    (blockedBegun n).qpack.decoding.insertCount = 0 := by
  simp [blockedBegun, Http3Engine.putStream, opened_inserts]

/-- Stream `0` is the one blocked stream. -/
theorem blocked_begun_blocked (n : Http3Engine.Negotiated) (id : Nat) :
    Http3Engine.Blocked (blockedBegun n) id ↔ id = 0 := by
  constructor
  · rintro ⟨r, hr, hb⟩
    rw [blocked_begun_streams] at hr
    simp only [Http3Engine.DependenciesPresent, Http3Engine.PrefixDependenciesPresent,
      blocked_begun_inserts] at hb
    split_ifs at hr with h0 h3
    · exact h0
    · cases hr
      simp [controlRow] at hb
  · rintro rfl
    refine ⟨begunRow 2 1, by rw [blocked_begun_streams]; simp, Or.inr ?_⟩
    simp [Http3Engine.PrefixDependenciesPresent, blocked_begun_inserts, begunRow]

theorem nodup_zero {ids : List Nat} (hnd : ids.Nodup) (hall : ∀ id ∈ ids, id = 0) : ids.length ≤ 1 := by
  match ids, hnd, hall with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hnd, hall =>
    have hx := hall x (by simp)
    have hy := hall y (by simp)
    subst hx; subst hy
    simp at hnd

theorem blocked_begun_eq (n : Http3Engine.Negotiated) :
    Http3Engine.receiveSectionRequired blockedServerConfig (serverOpened blockedServerConfig n) 0 none 2 =
      blockedBegun n := by
  apply receive_section_opened n 2 1 blocked_required
  rintro ⟨ids, hnd, hlen, hall⟩
  have hb : (Http3Engine.settingsValues blockedServerConfig.localSettings).blocked = 1 := by decide
  rw [hb] at hlen
  have := nodup_zero hnd (fun id hid => (blocked_begun_blocked n id).mp (hall id hid))
  omega

theorem second_opened_eq (n : Http3Engine.Negotiated) :
    Http3Engine.peerOpen blockedServerConfig (blockedBegun n) 4 = secondOpened n := by
  simp [Http3Engine.peerOpen, blockedServerConfig, serverConfig, blockedBegun, serverOpened, begunRow,
    Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, secondOpened, requestRow,
    Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

theorem second_opened_streams (n : Http3Engine.Negotiated) :
    (secondOpened n).streams 4 = some requestRow ∧ (secondOpened n).streams 0 = some (begunRow 2 1) := by
  simp [secondOpened, Http3Engine.putStream, blockedBegun]

/-- Section 2.1.2: streams `0` and `4` both blocked, against a limit of
one. -/
theorem second_closed_eq (n : Http3Engine.Negotiated) :
    Http3Engine.receiveSectionRequired blockedServerConfig (secondOpened n) 4 none 2 = blockedClosed n := by
  have h4 := (second_opened_streams n).1
  have hi : (secondOpened n).qpack.decoding.insertCount = 0 := by
    simp [secondOpened, Http3Engine.putStream, blocked_begun_inserts]
  have hb : (Http3Engine.settingsValues blockedServerConfig.localSettings).blocked = 1 := by decide
  have hex : Http3Engine.BlockedLimitExceeded 1 (Http3Engine.Blocked
      (Http3Engine.putStream (secondOpened n) 4 (begunRow 2 1))) := by
    refine ⟨[0, 4], by simp, by simp, ?_⟩
    have hq : (Http3Engine.putStream (secondOpened n) 4 (begunRow 2 1)).qpack.decoding.insertCount = 0 := by
      simp [Http3Engine.putStream, hi]
    intro id hid
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
    rcases hid with rfl | rfl
    · refine ⟨begunRow 2 1, ?_, Or.inr ?_⟩
      · simp [Http3Engine.putStream, (second_opened_streams n).2]
      · simp only [Http3Engine.PrefixDependenciesPresent, hq]
        simp [begunRow]
    · refine ⟨begunRow 2 1, by simp [Http3Engine.putStream], Or.inr ?_⟩
      simp only [Http3Engine.PrefixDependenciesPresent, hq]
      simp [begunRow]
  simp only [Http3Engine.receiveSectionRequired, h4, opened_request_reads, opened_headers_placed, hi,
    blocked_required, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i hx
    apply absurd _ hx
    rw [hi, hb]; exact hex

/-- The rest of the prefix of the blocked section: Required Insert Count
encoded 2, sign 0, Delta Base 0. -/
def blockedPrefix : fictionet_proto_qpack.qpack.Prefix := ⟨2#u64, false, 0#u64⟩

/-- A server with one table entry and one blocked stream allowed takes a
section that needs an insert it has not had: the row is kept, blocked. The
rest of its prefix has no step while the insert is missing (RFC 9204
section 2.2.1), so the engine refuses it and changes nothing. The same
prefix on a second request stream is a second blocked stream and closes
with QPACK_DECOMPRESSION_FAILED. -/
theorem blocked_run {cfg : fictionet_engine_http3.Config} (hc : ConfigRel cfg blockedServerConfig)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1 s2 s3 s4, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧ Rel blockedServerConfig s1 (serverOpened blockedServerConfig n) ∧
      Http3.handle s1 (.SectionRequired 0#u64 none 2#u64) = ok (.Ok (), s2) ∧
      Rel blockedServerConfig s2 (blockedBegun n) ∧
      (blockedBegun n).streams 0 = some (begunRow 2 1) ∧
      (begunRow 2 1).pending = [.required ⟨2, 1, 0, none⟩] ∧ Http3Engine.Blocked (blockedBegun n) 0 ∧
      Http3.handle s2 (.SectionPrefix 0#u64 none blockedPrefix) = ok (.Err .Pending, s2) ∧
      Http3.handle s2 (.PeerOpen 4#u64) = ok (.Ok (), s3) ∧ Rel blockedServerConfig s3 (secondOpened n) ∧
      Http3.handle s3 (.SectionRequired 4#u64 none 2#u64) = ok (.Ok (), s4) ∧
      Rel blockedServerConfig s4 (blockedClosed n) ∧
      (blockedClosed n).closed = true ∧ (blockedClosed n).lower = [.close .decompression] ∧
      Http3Engine.Run blockedServerConfig (Http3Engine.initial blockedServerConfig n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0,
          .sectionRequired 0 none 2, .peerOpen 4, .sectionRequired 4 none 2] (blockedClosed n) := by
  obtain ⟨s1, t1, rel1, run1, _⟩ := server_open_run hc n setup attempted accepted remembered rfl s started
  have qb : Quiet (blockedBegun n) := quiet_put (quiet_opened _ n) 0 _
  -- stream 0: the section is kept, blocked
  obtain ⟨s2, h2, rel2, st2⟩ := section_taken rel1 rfl 2#u64 (blocked_begun_eq n) (Or.inl qb.closed)
    (quiet_bounded qb _)
  -- the rest of the prefix waits for the insert: no step, nothing changes
  have nostep : ¬ ∃ a', Http3Engine.Step blockedServerConfig (blockedBegun n)
      (.sectionPrefix (0#u64).val ((none : Option U64).map (·.val)) (prefixOf blockedPrefix)) a' := by
    refine no_step (fun a' hcs => ?_) (by simp) (by simp)
    cases hcs with
    | sectionPrefix _ _ _ _ rdy =>
      obtain ⟨r, count, hr, _, hpend, _, _, hreq, _⟩ := rdy
      have h0 : (blockedBegun n).streams (0#u64).val = some (begunRow 2 1) := by
        rw [blocked_begun_streams]; simp
      rw [h0] at hr; cases hr
      simp only [begunRow, List.cons.injEq, and_true] at hpend
      cases hpend
      rw [blocked_begun_inserts] at hreq
      simp at hreq
  have refused2 := refused_no_step rel2 (ev := .SectionPrefix 0#u64 none blockedPrefix)
    (e := .sectionPrefix (0#u64).val ((none : Option U64).map (·.val)) (prefixOf blockedPrefix)) rfl nostep
  have hw2 : Output.world (.sectionPrefix (0#u64).val ((none : Option U64).map (·.val))
      (prefixOf blockedPrefix)) = false := rfl
  simp only [hw2, Bool.false_eq_true, ↓reduceIte] at refused2
  -- stream 4 opens
  have qs : Quiet (secondOpened n) := quiet_put qb 4 requestRow
  have credit : Http3Engine.PeerOpenCredit blockedServerConfig (blockedBegun n) 4 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, blockedBegun,
      serverOpened, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, blockedServerConfig,
      serverConfig]
  have st3 : Http3Engine.Step blockedServerConfig (blockedBegun n) (.peerOpen 4) (secondOpened n) := by
    rw [← second_opened_eq n]
    exact peer_step qb (by rw [second_opened_eq n]; exact qs.closed) (Or.inl rfl)
      (by simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
        Http3Spec.varintMax, Wire.Varint.max, blockedServerConfig, serverConfig])
      (by rw [blocked_begun_streams]; simp) credit
  have un3 : ∀ a', Http3Engine.Step blockedServerConfig (blockedBegun n) (.peerOpen 4) a' → a' = secondOpened n := by
    rw [← second_opened_eq n]; exact peer_unique qb (by rw [second_opened_eq n]; exact qs)
  obtain ⟨s3, h3, rel3⟩ := take rel2 (ev := .PeerOpen 4#u64) rfl st3 un3 (fun _ => quiet_bounded qs _)
  -- stream 4: a second blocked stream
  have ready4 : Http3Engine.InputReady blockedServerConfig (secondOpened n)
      (.sectionRequired (4#u64).val ((none : Option U64).map (·.val)) (2#u64).val) := by
    simp [Http3Engine.InputReady, qs.restart, blockedServerConfig, serverConfig]
  have h4 : (secondOpened n).streams 4 = some requestRow := (second_opened_streams n).1
  have cs4 : Http3Engine.CoreStep blockedServerConfig (secondOpened n) (.sectionRequired 4 none 2)
      (blockedClosed n) := by
    rw [← second_closed_eq n]
    exact .sectionRequired _ 4 none 2 (fun _ h => by cases h)
      ⟨requestRow, h4, by simp [Http3Engine.FramedSource, requestRow]⟩
      (fun r hr => by rw [h4] at hr; cases hr; rfl)
  have st4 : Http3Engine.Step blockedServerConfig (secondOpened n) (.sectionRequired 4 none 2) (blockedClosed n) :=
    step_core rel3.toCore qs.closed ready4 cs4
      (Or.inr (by simp [blockedClosed, Http3Engine.connectionError, Http3Engine.emit]))
  obtain ⟨o, ho, hp, hto⟩ := live_section_required rel3 qs.closed 4#u64 none 2#u64 ready4
  obtain ⟨s4, h4', rel4⟩ : ∃ s4, Http3.handle s3 (.SectionRequired 4#u64 none 2#u64) = ok (.Ok (), s4) ∧
      Rel blockedServerConfig s4 (blockedClosed n) := by
    cases o with
    | none => exact absurd ⟨_, st4⟩ hp
    | some p =>
      obtain ⟨_, charge, commit⟩ := hto _ rfl
      have e4 : Http3Engine.receiveSectionRequired blockedServerConfig (secondOpened n) (4#u64).val
          ((none : Option U64).map (·.val)) (2#u64).val = blockedClosed n := second_closed_eq n
      rw [e4] at charge commit
      exact handle_taken (ev := .SectionRequired 4#u64 none 2#u64)
        (e := .sectionRequired (4#u64).val ((none : Option U64).map (·.val)) (2#u64).val)
        rel3 qs.closed rfl trivial ready4 ho charge commit
        (quiet_error_bounded qs _ rel3.floor)
  have hcl : (blockedClosed n).closed = true ∧ (blockedClosed n).lower = [.close .decompression] := by
    simp [blockedClosed, Http3Engine.connectionError, Http3Engine.emit, qs.lower]
  exact ⟨s1, s2, s3, s4, t1, rel1, h2, rel2, by rw [blocked_begun_streams]; simp, rfl,
    (blocked_begun_blocked n 0).mpr rfl, refused2, h3, rel3, h4', rel4, hcl.1, hcl.2,
    run_append run1 (.cons _ _ _ _ _ st2 (.cons _ _ _ _ _ st3 (.cons _ _ _ _ _ st4 (.nil _))))⟩

/-! ## Concrete engines -/

/-- The section run on the example server. -/
theorem example_section_run : ∃ (s s1 s2 s3 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.SectionRequired 0#u64 none 0#u64) = ok (.Ok (), s2) ∧
    Rel serverConfig s2 (sectionBegun serverConfig Http3Engine.Examples.negotiated) ∧
    Http3.handle s2 (.Finish 0#u64) = ok (.Ok (), s3) ∧
    Rel serverConfig s3 (sectionTruncated serverConfig Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨s1, s2, s3, t, _, h2, rel2, _, _, h3, rel3, _⟩ := section_run exampleServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  exact ⟨s, s1, s2, s3, hs, t, h2, rel2, h3, rel3⟩

/-- The prefix run on the example server. -/
theorem example_prefix_run : ∃ (s s1 s2 s3 s4 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.SectionRequired 0#u64 none 0#u64) = ok (.Ok (), s2) ∧
    Http3.handle s2 (.SectionPrefix 0#u64 none basePrefix) = ok (.Ok (), s3) ∧
    Rel serverConfig s3 (sectionStarted serverConfig Http3Engine.Examples.negotiated) ∧
    Http3.handle s3 (.SectionPrefix 0#u64 none basePrefix) = ok (.Err .Pending, s3) ∧
    Http3.handle s2 (.SectionPrefix 0#u64 none negativePrefix) = ok (.Ok (), s4) ∧
    Rel serverConfig s4 (prefixFailed serverConfig Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨s1, s2, s3, s4, t, _, h2, _, h3, rel3, _, _, _, r3, h4, rel4, _⟩ :=
    prefix_run exampleServerConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  exact ⟨s, s1, s2, s3, s4, hs, t, h2, h3, rel3, r3, h4, rel4⟩

/-- The too-large run on the example server: field section limit 16384, so
16385 is taken and 16384 and 31 are refused. -/
theorem example_too_large_run : ∃ (s s1 s2 s3 s5 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.SectionRequired 0#u64 none 0#u64) = ok (.Ok (), s2) ∧
    Http3.handle s2 (.SectionPrefix 0#u64 none basePrefix) = ok (.Ok (), s3) ∧
    Http3.handle s3 (.SectionTooLarge 0#u64 16385#u64) = ok (.Ok (), s5) ∧
    Rel serverConfig s5 (tooLargeSent serverConfig Http3Engine.Examples.negotiated) ∧
    (tooLargeSent serverConfig Http3Engine.Examples.negotiated).lower = largeOut 0 ∧
    (∃ r, (tooLargeSent serverConfig Http3Engine.Examples.negotiated).streams 0 = some r ∧
      r.receivingOpen = false ∧ r.sendingOpen = false ∧ r.sending = { phase := .finished, complete := true } ∧
      r.pending = []) ∧
    Http3.handle s3 (.SectionTooLarge 0#u64 16384#u64) = ok (.Err .Pending, s3) ∧
    Http3.handle s3 (.SectionTooLarge 0#u64 31#u64) = ok (.Err .Pending, s3) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨s1, s2, s3, s5, t, h2, h3, _, h5, rel5, _, l5, row5, f5, t5, _⟩ :=
    too_large_run exampleServerConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s
      hs 16385#u64 (by decide) (by decide) ⟨by decide, by decide⟩
  exact ⟨s, s1, s2, s3, s5, hs, t, h2, h3, h5, rel5, l5, row5, f5, t5⟩

/-- The blocked run on the example blocking server. -/
theorem example_blocked_run : ∃ (s s1 s2 s3 s4 : Engine 110#usize 29#usize 16#usize),
    Http3.new 110#usize 29#usize 16#usize exampleBlockedServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.SectionRequired 0#u64 none 2#u64) = ok (.Ok (), s2) ∧
    Rel blockedServerConfig s2 (blockedBegun Http3Engine.Examples.negotiated) ∧
    Http3Engine.Blocked (blockedBegun Http3Engine.Examples.negotiated) 0 ∧
    Http3.handle s2 (.SectionPrefix 0#u64 none blockedPrefix) = ok (.Err .Pending, s2) ∧
    Http3.handle s2 (.PeerOpen 4#u64) = ok (.Ok (), s3) ∧
    Http3.handle s3 (.SectionRequired 4#u64 none 2#u64) = ok (.Ok (), s4) ∧
    Rel blockedServerConfig s4 (blockedClosed Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_blocked_server_new
  obtain ⟨s1, s2, s3, s4, t, _, h2, rel2, _, _, bl, refused, h3, _, h4, rel4, _⟩ := blocked_run
    exampleBlockedServerConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered s hs
  exact ⟨s, s1, s2, s3, s4, hs, t, h2, rel2, bl, refused, h3, h4, rel4⟩

#print axioms section_run
#print axioms blocked_run
#print axioms prefix_run
#print axioms too_large_taken
#print axioms example_prefix_run
#print axioms too_large_run
#print axioms example_too_large_run
#print axioms example_section_run
#print axioms example_blocked_run
#print axioms example_blocked_server_supported
#print axioms rust_blocked_server_supported

end Http3EngineRefines
