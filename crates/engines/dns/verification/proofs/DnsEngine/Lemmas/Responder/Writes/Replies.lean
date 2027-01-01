import DnsEngine.Lemmas.Responder.Lookup.Done
import DnsEngine.Lemmas.Responder.Writes.Sends
import DnsEngine.Lemmas.Responder.Writes.Taken

/-! # The replies to a query can be sent

`reply_to` and `standard` give `finish` a reply without a question, one that echoes the question, or one that the lookup built. Each is one that
`finish` can send (`Sendable`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderFinish DnsResponderEchoed DnsResponderLookupDone DnsEffect.Responder.Resolve
open DnsEffect.Responder.Store (DataClass)
open DnsEffect.Responder.Write (SERVFAIL_val)
open DnsResponderLookup (staged0 failedOf_eq storeGood_rowsShort)

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {query : Slice U8} {Q Q' : responder.read.Query} {ask : responder.Ask}

/-- A query of another version has an OPT record. -/
theorem version_bad {opt : Option responder.read.Opt} {versionOk : Bool} (version : Version Q opt versionOk) (bad : versionOk = false) :
    Q.opt.isSome = true := by
  cases version with
  | none => cases bad
  | some hasOpt => simp [hasOpt]

theorem badVers_allowed {r : responder.write.Reply} (code : r.rcode = responder.write.BADVERS) (some_ : r.opt = true) : RcodeAllowed r :=
  .inr ⟨by rw [code, DnsEffect.Responder.Write.BADVERS_val]; rfl, some_⟩

theorem refused_allowed {opt : Bool} {len : Usize} {asked : responder.read.Asked} {any : responder.write.AnyAnswer} :
    RcodeAllowed (echoReply opt responder.write.REFUSED len asked any) :=
  .inl (by rw [echoReply, DnsBuild.reply, DnsEffect.Responder.Write.REFUSED_val]; decide)

/-- The reply to an OPCODE that the server has no answer for. -/
theorem unsupported_sendable (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (short : query.val.length + 65600 ≤ Usize.max)
    {flags : U8} (head : ReplyTo.Head query flags Q) {opt : Option responder.read.Opt} {versionOk : Bool} (version : Version Q opt versionOk)
    {r : responder.write.Reply} (empty : responder.write.Reply.empty Q.opt_present = ok r) :
    Sendable MI s Q' { r with rcode := unsupportedRcode Q.whole versionOk } [] [] [] [] [] := by
  refine sendable_silent hlaw good empty ?_
  rw [unsupportedRcode]
  split
  next bad =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at bad
    obtain ⟨_, _, -, -, reads⟩ := whole_decodes short head bad.1
    refine badVers_allowed rfl ?_
    rw [((DnsEffect.Responder.Write.empty_effect _ _).mp empty).opt]
    have some_ := version_bad version bad.2
    cases isOpt : Dns.Message.opt? _ with
    | none => rw [(reads.opt_none isOpt).2] at some_; cases some_
    | some o => exact (reads.opt_some o isOpt).1
  next => exact .inl (by rw [DnsEffect.Responder.Write.NOTIMP_val]; decide)

/-- The reply to a query that has no question, or more than one. -/
theorem count_sendable (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {opt : Option responder.read.Opt} {versionOk : Bool}
    (version : Version Q opt versionOk) {r : responder.write.Reply} (empty : responder.write.Reply.empty Q.opt.isSome = ok r) :
    Sendable MI s Q' { r with rcode := countRcode Q.qdcount versionOk } [] [] [] [] [] := by
  have formErr : responder.write.FORMERR.val ≤ Dns.Rcode.yxDomain := by rw [DnsEffect.Responder.Write.FORMERR_val]; decide
  refine sendable_silent hlaw good empty ?_
  rw [countRcode]
  split
  · split
    · exact .inl formErr
    · refine badVers_allowed rfl ?_
      rw [((DnsEffect.Responder.Write.empty_effect _ _).mp empty).opt]
      exact version_bad version (Bool.not_eq_true _ ▸ ‹_›)
  · exact .inl formErr

theorem not_transfer {m : Dns.Message} {q : Dns.Question} {asked : responder.read.Asked} {t : S} {len : Usize} {st : Slice U8}
    (taken : QuestionTaken MI config s query m q Q asked t len st) (not : transferB asked.kind = false) :
    ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252) := by
  rw [← taken.kind_eq]
  simpa [transferB, UScalar.eq_equiv] using not

/-- Before the lookup the server holds the reply with the question alone. -/
theorem taken_sendable (hlaw : DnsResponderArena.MemoryLawful MI) {m : Dns.Message} {q : Dns.Question} {asked : responder.read.Asked} {t : S}
    {len : Usize} {st : Slice U8} (taken : QuestionTaken MI config s query m q Q asked t len st) {opt : Bool} {rcode : U16}
    {any : responder.write.AnyAnswer} (allowed : rcode.val ≤ Dns.Rcode.yxDomain) :
    Sendable MI (staged0 s t) Q (echoReply opt rcode len asked any) [q] [] [] [] [] :=
  sendable_echoed hlaw (lookup_start MI taken.good taken.name_valid taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at opt asked any).1
    taken.stage_ref taken.name_valid taken.qname_len taken.qname_at taken.kind_eq.symm taken.class_eq.symm (.inl allowed)

/-- What a lookup of the question leaves for `finish`: the reply that it built, which has room for the OPT record, or else the question alone. -/
structure LookupSends (MI : responder.Memory M Z R B O S X) (s s1 : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp1 : responder.write.Reply) (q : Dns.Question) (r : core.result.Result responder.resolve.Step responder.resolve.Full) : Prop where
  frame : DnsResponderBare.Frame MI s s1
  notNext : ∀ a l, r ≠ .Ok (.Next a l)
  failed : Sendable MI s1 Q (failedOf rp1) [q] [] [] [] []
  built : r = .Ok .Done → (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st → rp1.opt = true →
      rp1.staged.val + 7 ≤ st.length) →
    ∃ an ns glue extra, Sendable MI s1 Q rp1 [q] an ns glue extra

theorem lookup_sends (hlaw : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) {m : Dns.Message} {q : Dns.Question}
    {asked : responder.read.Asked} {t : S} {len : Usize} {st : Slice U8} (taken : QuestionTaken MI config s query m q Q asked t len st)
    (notTransfer : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252)) (data : DataClass q.qclass.val) {any : responder.write.AnyAnswer} {r}
    {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (lookup : responder.resolve.Server.lookup MI (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len asked any) ask = ok (r, s1, rp1)) :
    LookupSends MI (staged0 s t) s1 Q rp1 q r := by
  have valid := taken.name_valid
  obtain ⟨s0, any, _, keeps, -, taken, follow⟩ := taken.last_run hlaw lookup
  have good := taken.good
  obtain ⟨-, empty, named⟩ :=
    lookup_start MI good valid taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at Q.opt.isSome asked any
  obtain ⟨_, same, long, -⟩ := (DnsResponderUndecoded.store_ready MI config _ good).stage
  obtain rfl := DnsEffect.Lib.ok_inj (taken.stage_ref.symm.trans same)
  obtain ⟨moved, -, last⟩ :=
    DnsResponderLookup.echoed_moves hlaw (storeGood_rowsShort MI hlaw good) taken.stage_ref (by omega) valid taken.qname_len follow
  obtain ⟨st1, view, -, front⟩ := moved.keeps.stage taken.stage_ref
  refine ⟨keeps.frame.trans moved.keeps.frame, fun a l is => last a l is, ?_, ?_⟩
  · rw [show failedOf rp1 = _ from failedOf_eq moved]
    exact sendable_echoed hlaw (moved.keeps.frame.good good) view valid taken.qname_len (front ▸ taken.qname_at) taken.kind_eq.symm
      taken.class_eq.symm (.inl (by rw [echoReply, DnsBuild.reply, SERVFAIL_val]; decide))
  · rintro rfl room
    obtain ⟨-, -, L, built, all⟩ := DnsResponderLookupBuilt.follow_from_zones MI hlaw good _ ask empty named follow
    obtain ⟨rcode, isContent⟩ := content { taken with not_xfr := notTransfer, class_ok := data, follow_ok := follow, built, all_from := all }
    have after := followed MI hlaw good valid taken.kind_eq taken.class_eq taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at follow
    have is := isContent (Slice.new _)
    rw [← after.config_eq] at is
    exact ⟨_, _, _, _, sendable_of_built hlaw built after.question room after.stage_max after.rows_pos rcode is.referral is.fits is.send is.rules⟩

end DnsResponderWrites
