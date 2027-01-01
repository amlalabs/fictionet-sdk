import DnsEngine.Lemmas.Responder.Lookup.Done
import DnsEngine.Lemmas.Responder.Lookup.Outside
import DnsEngine.Lemmas.Responder.Lookup.Returns.Lookup
import DnsEngine.Lemmas.Responder.Writes.Cause
import DnsEngine.Lemmas.Responder.Writes.Kind
import DnsEngine.Lemmas.Responder.Writes.Replies

/-! # How answering a query ends

For a query, `reply_to` reports a missing name or sends one reply. Which of the two it does, and which reply it sends, does not depend on the
buffer, nor on whether the reply is to be truncated (`reply_ends`). It drops every message that is no query (`not_query_dropped`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderFinish DnsResponderEchoed DnsResponderLookupDone DnsEffect.Responder.Resolve
open DnsResponderFull hiding Ends
open DnsEffect.Responder.Write (REFUSED_val SERVFAIL_val)
open DnsResponderLookup (staged0 failedOf_eq after_lookup storeGood_rowsShort)

set_option autoImplicit false

open DnsEffect.Responder.Store (DataClass)

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {query : Slice U8} {Q : responder.read.Query} {on : responder.Transport} {ask : responder.Ask}

/-- How `call` for `query` on the server `s` ends, whatever the buffer is and whether the reply is to be truncated or not. -/
inductive Ends (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (on : responder.Transport) (query : Slice U8)
    (call : responder.Truncate → Slice U8 → Result (responder.Outcome × responder.Server M Z R B O S X × Slice U8)) : Prop
  | missing {s' unheld} (run : ∀ {truncate out}, call truncate out = ok (.Missing unheld, s', out)) : Ends MI s on query call
  | replies {s1 Q rp qs an ns glue extra} (sends : Sends MI on call s1 Q rp qs an ns glue extra) (cause : Cause MI s on query rp.rcode.val)
      (kind : Kind MI s query rp an ns glue extra) : Ends MI s on query call

theorem Ends.imp {call call' : responder.Truncate → Slice U8 → Result (responder.Outcome × responder.Server M Z R B O S X × Slice U8)}
    (ends : Ends MI s on query call) (step : ∀ {truncate out res}, call truncate out = ok res → call' truncate out = ok res) :
    Ends MI s on query call' :=
  match ends with
  | .missing run => .missing (step run)
  | .replies sends cause kind => .replies ⟨sends.sendable, fun finish => step (sends.run finish)⟩ cause kind

/-- The lookup of a question, and what is sent for it. -/
theorem standard_ends (hlaw : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) {m : Dns.Message} {q : Dns.Question}
    {asked : responder.read.Asked} {t : S} {len : Usize} {st : Slice U8} (taken : QuestionTaken MI config s query m q Q asked t len st)
    (notTransfer : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252)) :
    Ends MI s on query (fun truncate out => responder.resolve.Server.standard MI (staged0 s t) Q
      (echoReply Q.opt.isSome responder.write.NOERROR len asked (anyOf on)) on truncate out ask) := by
  have asks := taken.asks
  have good := taken.good
  obtain ⟨_, seats⟩ := seats_of good
  have valid := taken.name_valid
  have staged := (lookup_start MI good valid taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at Q.opt.isSome asked (anyOf on)).1
  by_cases data : DataClass q.qclass.val
  case neg =>
    refine .replies ⟨taken_sendable (rcode := responder.write.REFUSED) hlaw taken (by rw [REFUSED_val]; decide),
      fun finish => (standard_effect ..).mpr (.refused (taken.class_eq ▸ data) finish)⟩
      (.refused REFUSED_val taken.decode taken.question_eq (.noData data))
      (.asked asks fun _ => ⟨fun blocks => absurd blocks.rclass data, fun _ => REFUSED_val⟩)
  obtain ⟨r, s1, rp1, lookup⟩ := DnsResponderLookupReturns.lookups hlaw config s ask t len st q.qname Q.opt.isSome asked (anyOf on) good valid
    taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at
  have finished (same : r = .Ok .Done) : Finished MI (dataOf MI s).zones m q s1 rp1 := done_of_lookup hlaw taken seats (same ▸ lookup)
  have tooMany (same : r = .Err ()) : TooMany MI s on m q := {
    notTransfer, rclass := data
    stops := fun seats => stops_of_lookup hlaw taken seats (same ▸ lookup)
    each := fun seats one asksAny => stops_for_each hlaw taken seats asksAny one (same ▸ lookup) }
  have kept := wellKept_of good
  have sendable := lookup_sends hlaw content taken notTransfer data lookup
  obtain ⟨_, view, -⟩ := (DnsResponderUndecoded.store_ready MI config _ (sendable.frame.good staged)).stage
  obtain ⟨s0, any, _, keeps, isOne, taken, follow⟩ := taken.last_run hlaw lookup
  have good := taken.good
  cases after_lookup Q on (by simpa only [echoReply, DnsBuild.reply, taken.class_eq] using data) lookup view with
  | failed why sends =>
    suffices tooMany : TooMany MI s on m q from .replies ⟨sendable.failed, fun finish => sends _ finish⟩
      (.failed SERVFAIL_val taken.decode taken.question_eq taken.opcode_zero taken.opt_version_zero (.inr tooMany))
      (.asked asks fun refuses => (tooMany.gives seats kept refuses).elim)
    rcases r with (⟨a, l⟩ | _ | _) | _
    · exact absurd rfl (sendable.notNext a l)
    · -- The stage keeps room for the OPT record.
      obtain ⟨_, isLength, large⟩ := (finished rfl).room
      have := (why _ rfl).2
      rw [isLength _ view] at this
      omega
    · exact (why _ rfl).1.elim
    · exact tooMany rfl
  | missing hands =>
    obtain ⟨_, copied, -⟩ := missing_named MI hlaw config s0 ask _ len _ q.qname _ asked _ s1 rp1 _ _ _ good valid taken.stage_ref
      taken.qname_len taken.stage_len_eq taken.qname_at follow view
    exact .missing (hands _ copied)
  | @built step ends room sends =>
    cases step with
    | Missing => exact ends.elim
    | Next a l => exact absurd rfl (sendable.notNext a l)
    | Done =>
      obtain ⟨_, _, _, _, sendable⟩ := sendable.built rfl fun x isView => by rw [view, ok.injEq] at isView; exact isView ▸ room
      refine .replies ⟨sendable, fun finish => sends _ finish⟩ ?_ (.asked asks ?_)
      swap
      · rintro (transfer | noData | outside)
        · exact absurd transfer notTransfer
        · exact absurd data noData
        have ends := DnsResponderLookup.outside_follow hlaw taken (keeps.frame.data ▸ outside) follow
        rw [show blockedNames MI s0 = blockedNames MI s from congrArg Dns.Run.ServedData.blocked keeps.frame.data] at ends
        exact ⟨fun blocks => (congrArg UScalar.val (ends.1 blocks.below)).trans DnsEffect.Responder.Write.NXDOMAIN_val,
          fun not => (congrArg UScalar.val (ends.2 fun below => not ⟨notTransfer, data, below⟩)).trans REFUSED_val⟩
      by_cases failed : rp1.rcode.val = Dns.Rcode.servFail
      · exact .failed failed taken.decode taken.question_eq taken.opcode_zero taken.opt_version_zero (.inl ((finished rfl).fails failed))
      by_cases refused : rp1.rcode.val = Dns.Rcode.refused
      · exact .refused refused taken.decode taken.question_eq (.outside ((finished rfl).refused refused))
      · exact .other refused failed

theorem not_query_dropped (not : ¬ (12 ≤ (wireOf query.val).length ∧ Dns.octet (wireOf query.val) 2 < 128)) {truncate : responder.Truncate}
    {out : Slice U8} : responder.resolve.Server.reply_to MI s on truncate query out ask = ok (.Dropped, s, out) :=
  (reply_to_effect ..).mpr (.dropped (DnsResponderAnswer.names_octet_two query)
    ((DnsResponderAnswer.shortB_iff (DnsResponderAnswer.names_octet_two query)).mpr not))

/-- Only a query gets a reply. -/
theorem query_of_reply {truncate : responder.Truncate} {out out' : Slice U8} {length : Usize} {s' : responder.Server M Z R B O S X}
    (run : responder.resolve.Server.reply_to MI s on truncate query out ask = ok (.Reply length, s', out')) :
    12 ≤ (wireOf query.val).length ∧ Dns.octet (wireOf query.val) 2 < 128 := by
  by_contra not
  cases DnsEffect.Lib.ok_inj ((not_query_dropped not).symm.trans run)

/-- The calls `answer` and `answer_truncated` end alike. -/
theorem reply_ends (hlaw : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s)
    (short : query.val.length + 65600 ≤ Usize.max) (isQuery : 12 ≤ (wireOf query.val).length ∧ Dns.octet (wireOf query.val) 2 < 128)
    {out : Slice U8} {res} (run : responder.resolve.Server.reply_to MI s on .AsNeeded query out ask = ok res) :
    Ends MI s on query (fun truncate out => responder.resolve.Server.reply_to MI s on truncate query out ask) := by
  have again {truncate out res} := (reply_to_effect MI s on truncate query out ask res).mpr
  obtain ⟨st, back, lawful⟩ := hlaw.stage s.arenas.stage
  -- The reply has neither records nor a question.
  have silent {Q op opt r rcode} (read : responder.read.read query = ok Q) (bad : ∀ {m qn}, ¬ Asks query m qn)
      (opcode : responder.read.Query.opcode Q = ok op)
      (noEcho : echoB Q op = false) (empty : responder.write.Reply.empty opt = ok r) (same : opt = Q.opt_present) :
      Kind MI s query { r with rcode } [] [] [] [] := by
    have fields := (DnsEffect.Responder.Write.empty_effect _ _).mp empty
    exact .form read bad fields.blocked
      ⟨st, none, lawful.as_ref, .not opcode noEcho, by simp [DnsEffect.Responder.Write.headSize, fields.echo, fields.opt, same]⟩
  cases (reply_to_effect MI s on .AsNeeded query out ask res).mp run with
  | dropped octet noQuery => exact ((DnsResponderAnswer.shortB_iff octet).mp noQuery isQuery).elim
  | noQuestion whole one none_ =>
    obtain ⟨_, _, _, _, -, -, -, -, first⟩ := question_asked short whole one
    cases none_.symm.trans first.first_eq
  | unexpanded whole expanded =>
    obtain ⟨_, _, _, _, -, -, -, -, first⟩ := question_asked short whole expanded.one
    obtain rfl := Option.some.inj (expanded.first.symm.trans first.first_eq)
    obtain ⟨_, view, long, few⟩ := (DnsResponderUndecoded.store_ready MI config s good).stage
    obtain ⟨_, _, lawful⟩ := hlaw.stage s.arenas.stage
    obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans lawful.as_ref)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj (expanded.view.symm.trans lawful.as_mut))
    obtain ⟨_, _, expand, -⟩ := DnsResponderLookup.asked_staged first long few short
    simpa using expanded.expand.symm.trans expand
  | unsupported head opcode notQuery unsupported =>
    cases (unsupported_effect MI s _ on .AsNeeded out _).mp unsupported with
    | @mk _ versionOk _ _ version empty =>
      refine .replies ⟨unsupported_sendable hlaw good short head version empty, fun finish =>
        again (.unsupported head opcode notQuery ((unsupported_effect ..).mpr (.mk version empty finish)))⟩ (.of_form ?_)
        (silent head.read (fun asks => notQuery (DnsEffect.Lib.ok_inj (opcode.symm.trans (asks.wellFormed short head.read).opcode))) opcode
          (by simp [echoB, notQuery]) empty rfl)
      unfold unsupportedRcode; split <;> simp [formRcodes]
  | malformed head opcode isQuery notWhole =>
    obtain ⟨_, _, _, _, sends, isRcode, unblocked, -, size⟩ := error_sends (on := on) (rcode := responder.write.FORMERR) hlaw good (query := query)
      (by simp only [Slice.length]; omega) (by rw [DnsEffect.Responder.Write.FORMERR_val]; decide)
    exact (Ends.replies sends (.of_form (by simp [formRcodes, isRcode]))
      (.form head.read (fun asks => by simp [(asks.wellFormed short head.read).whole] at notWhole) unblocked size)).imp fun error =>
        again (.malformed head opcode isQuery notWhole error)
  | count whole notOne empty =>
    obtain ⟨_, _, -, -, reads⟩ := whole_decodes short whole.head whole.whole
    refine .replies ⟨count_sendable hlaw good whole.version empty, fun finish => again (.count whole notOne empty finish)⟩ (.of_form ?_)
      (silent whole.head.read (fun asks => notOne (asks.wellFormed short whole.head.read).one) whole.opcode
        (by simp [echoB, notOne]) empty (opt_kept reads))
    unfold countRcode; split <;> [split; skip] <;> simp [formRcodes]
  | badVersion whole bad expanded =>
    obtain ⟨_, sendable⟩ := question_sendable hlaw good expanded.view expanded.expand (badVers_allowed rfl (version_bad whole.version bad))
    obtain ⟨_, _, decoded, -, reads⟩ := whole_decodes short whole.head whole.whole
    obtain ⟨rfl, -⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj (expanded.view.symm.trans lawful.as_mut))
    exact .replies ⟨sendable, fun finish => again (.badVersion whole bad expanded (by
      rw [DnsResponderAnswer.with_opt_of_version whole.version, echoReply_of_empty expanded.empty]; exact finish))⟩
        (.of_form (by simp [formRcodes, echoReply, DnsBuild.reply]))
        (.form whole.head.read (fun asks => by simp [(asks.wellFormed short whole.head.read).version whole.version] at bad) rfl ⟨_, _, lawful.as_ref,
          .expanded whole.opcode (whole.isQuery ▸ question_echoed short decoded reads expanded.one) expanded.first rfl expanded.expand, by
            simp [← opt_kept reads, DnsEffect.Responder.Write.headSize, echoReply, DnsBuild.reply, Nat.add_assoc]; rfl⟩)
  | transfer whole version expanded transfer =>
    obtain ⟨_, _, taken⟩ := question_taken hlaw good short whole version expanded
    have isTransfer := transfer
    simp only [transferB, Bool.or_eq_true, decide_eq_true_eq] at isTransfer
    have isKind := taken.kind_eq ▸ isTransfer.imp (congrArg UScalar.val) (congrArg UScalar.val)
    obtain ⟨_, sendable⟩ := question_sendable hlaw good expanded.view expanded.expand refused_allowed
    exact .replies ⟨sendable, fun finish => again (.transfer whole version expanded transfer (by
      rw [DnsResponderAnswer.with_opt_of_version whole.version, echoReply_of_empty expanded.empty]; exact finish))⟩
      (.refused REFUSED_val taken.decode taken.question_eq (.transfer isKind))
      (.asked taken.asks fun _ => ⟨fun blocks => absurd isKind blocks.notTransfer, fun _ => REFUSED_val⟩)
  | standard whole version expanded notTransfer =>
    obtain ⟨_, _, taken⟩ := question_taken hlaw good short whole version expanded
    have any := expanded.any
    rw [DnsEffect.Responder.Write.anyAnswer_on_eq, ok.injEq] at any
    subst any
    exact (standard_ends hlaw content taken (not_transfer taken notTransfer)).imp
      fun standard => again (.standard whole version expanded notTransfer (by
        rw [DnsResponderAnswer.with_opt_of_version whole.version, echoReply_noerror_of_empty expanded.empty]; exact standard))

end DnsResponderWrites
