import DnsEngine.Top.Loaded.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Done
import DnsEngine.Lemmas.Responder.Lookup.Misc.Sections
import DnsEngine.Lemmas.Responder.Lookup.Send

/-! # The server that runs answers what was loaded

`answer` reads the query, looks the name up (`follow_answers`) and writes the reply. The octets that it writes are those of the message that
the statement asks for (`engine_answers`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderFinish DnsResponderLookupDone
open DnsResponderLookup (staged0)
open DnsResponderEchoed (echoReply)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The header that `finish` writes for an authoritative answer without error is the one the statement asks for. -/
theorem header_eq {query : List U8} {written : Dns.Header} (facts : HdrFacts query 0 true written) :
    written = (replyTo { header := Dns.decodeHeader (wireOf query), question := [], answer := [], authority := [], additional := [] } []).header := by
  have flags : written.z = Dns.bits 3 (Dns.Encode.bit (Dns.decodeHeader (wireOf query)).cd) := by
    have small := facts.z_lt
    have ad := facts.ad
    rw [← facts.cd_eq]
    apply Fin.ext
    simp only [Dns.Header.ad, Dns.Header.cd, Dns.bits, Dns.Encode.bit, beq_eq_false_iff_ne, beq_iff_eq] at ad ⊢
    split <;> omega
  show Dns.Header.mk written.id written.qr written.opcode written.aa written.tc written.rd written.ra written.z written.rcode = _
  rw [facts.id_eq, facts.qr, facts.opcode_eq, facts.aa_eq, facts.tc, facts.rd_eq, facts.ra, flags, Fin.ext (b := Dns.bits 4 Dns.Rcode.noError) facts.rcode_val]
  rfl

/-- `standard` writes the reply that the lookup built, if the lookup ends and the query had no OPT record. -/
theorem standard_done {s s' : responder.Server M Z R B O S X} {Q : responder.read.Query} {rp : responder.write.Reply}
    {on : responder.Transport} {out out' : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome}
    (inet : rp.qclass = 1#u16)
    (ends : ∀ {res s1 rp1}, responder.resolve.Server.follow MI s rp ask = ok (res, s1, rp1) → res = .Ok .Done ∧ rp1.opt = false)
    (run : responder.resolve.Server.standard MI s Q rp on out ask = ok (outcome, s', out')) :
    ∃ s1 rp1, responder.resolve.Server.follow MI s rp ask = ok (.Ok .Done, s1, rp1) ∧
      responder.write.Server.finish MI s1 Q rp1 on out = ok (outcome, s', out') := by
  cases (DnsEffect.Responder.Resolve.standard_effect MI s Q rp on out ask _).mp run with
  | refused bad => simp [DnsEffect.Responder.Resolve.badClassB, inet] at bad
  | ended _ follow _ _ _ fin =>
    obtain ⟨⟨⟩, _⟩ := ends follow
    exact ⟨_, _, follow, fin⟩
  | noRoom _ follow _ _ noRoom => simp [DnsEffect.Responder.Resolve.noRoomB, (ends follow).2] at noRoom
  | missing _ follow | full _ follow => cases (ends follow).1

/-- The addresses that were loaded are records of the zones. -/
theorem Holds.from_zones {most : Nat} {zone : responder.store.Zone} {handle : Usize} {loads : List records.Record}
    {s : responder.Server M Z R B O S X} (held : Holds MI most zone handle loads s) (inet : zone.class = 1#u16) (n : Dns.Name) :
    ∀ x ∈ addressesAt n loads, x ∈ (dataOf MI s).held := by
  intro x mem
  rw [← held.addresses inet n] at mem
  obtain ⟨_, here, _, read⟩ := (DnsResponderStore.mem_zoneRRs MI s 0 x).mp (List.mem_filter.mp mem).1
  exact List.mem_filterMap.mpr ⟨_, List.getElem_mem here, read⟩

/-- The question for the addresses of `n`. -/
abbrev addressQuestion (n : Dns.Name) : Dns.Question := { qname := n, qtype := Dns.bits 16 Dns.RRType.a, qclass := Dns.bits 16 Dns.RRClass.inet }

/-- What `finish` writes for a reply without error to a query that has no OPT record is the message the statement asks for. -/
theorem fullOf_eq {query : Slice U8} {q : Dns.Message} {n : Dns.Name} {Q : responder.read.Query} {rp : responder.write.Reply}
    {payload : U16} {answer : List Dns.RR} (decoded : Dns.decodeLenient (wireOf query.val) = .ok q) (asks : AsksAddress q n)
    (isId : Q.id.val = Dns.be16 (wireOf query.val) 0) (isFlags : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (noError : rp.rcode.val = 0) (aa : rp.aa = true) (noOpt : rp.opt = false) :
    fullOf payload Q rp (addressQuestion n) (onlyAnswer answer) = replyTo q answer := by
  obtain ⟨whole, header⟩ := DnsResponderQuery.decoded_header _ _ _ decoded
  have written := header_eq (written := hdrOf Q rp) (hdr_facts query.val (by simpa [wireOf] using whole) _ _ 0 true isId isFlags _
    (by rw [hdrOf, noError, aa]))
  simp only [fullOf, written, optFor, noOpt, DnsResponderTrunc.reply, replyTo, asks.question, header]
  rfl

/-- `finish` writes a complete answer to a query that has no OPT record, if it has 512 octets at most and `out` has room for it. -/
theorem finish_writes {s : responder.Server M Z R B O S X} {Q : responder.read.Query} {rp : responder.write.Reply} {q : Dns.Question}
    {L : Secs} {config : responder.Config} {s0 : responder.Server M Z R B O S X} {out : Slice U8}
    (after : Followed MI config s0 q false s rp) (built : Built MI s rp L) (noOpt : Q.opt = none)
    (fits : Dns.Wire.MessageFits (fullOf config.udp_payload Q rp q L)) (rules : Dns.SenderRules (fullOf config.udp_payload Q rp q L))
    (inUdp : (Dns.Encode.message (fullOf config.udp_payload Q rp q L)).length ≤ 512)
    (inOut : (Dns.Encode.message (fullOf config.udp_payload Q rp q L)).length ≤ out.length) (outMax : out.length + 65600 ≤ Usize.max) :
    ∃ length s' out', responder.write.Server.finish MI s Q rp .Udp out = ok (.Reply length, s', out') ∧
      Wrote length out' (fullOf config.udp_payload Q rp q L) := by
  obtain ⟨room, isLimit, isRoom⟩ := DnsResponderNames.limit_rfc .Udp Q s.config.udp_payload s.config.udp_reply_bytes
  obtain ⟨_, _, rows⟩ := id built
  obtain ⟨length, scratch, out', sized, -, wrote⟩ := sized_whole MI (by simp only [fullOf, hdrOf, optFor, after.opt_eq]; rfl)
    (staged_of_built built after.question after.opt_eq after.stage_max) rows.glue_len rows.extra_len
    fits rules (by rw [isRoom, noOpt]; dsimp only; omega) inOut outMax
  exact ⟨length, _, out', (DnsEffect.Responder.Write.finish_effect MI _ _ _ _ _ _ _ _).mpr
    ⟨_, _, (DnsEffect.Responder.Write.room_effect ..).mpr (.asNeeded after.truncate isLimit), .plain after.opt_eq sized⟩, wrote⟩

/-- The server that runs answers what was loaded. -/
theorem engine_answers (hlaw : DnsResponderArena.MemoryLawful MI) : AnswersWhatWasLoaded (engine MI) := by
  intro most zone handle loads s loaded inet query out ask q n isQuery isOut decoded asks known few undelegated reply inUdp inOut
    outcome s' out' run
  have held := holds_loaded hlaw loaded
  obtain ⟨config, good⟩ := held.good
  -- The query is read, and its name staged.
  obtain ⟨stage, view, long, short⟩ := (DnsResponderUndecoded.store_ready MI config s good).stage
  have noOpt : q.opt? = none := by simp [Dns.Message.opt?, asks.additional]
  have notTransfer : ¬ ((addressQuestion n).qtype.val = 251 ∨ (addressQuestion n).qtype.val = 252) :=
    show ¬ ((Dns.bits 16 Dns.RRType.a).val = 251 ∨ (Dns.bits 16 Dns.RRType.a).val = 252) by decide
  obtain ⟨Q, asked, route⟩ := DnsResponderLookup.lookup_route MI s .Udp query out ask hlaw stage view long short isQuery.short q decoded
    asks.query asks.opcode _ asks.question (by simp [noOpt]) notTransfer
  obtain ⟨back, len, staged, -, viewed, isLength, sameLength, atFront, routed⟩ := route.staged
  have noOptQ : Q.opt = none := (route.opt_none noOpt).2
  have sameStage : ∀ x, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x → staged.length = x.length := by
    intro x isView
    rw [view, ok.injEq] at isView
    exact isView ▸ sameLength
  -- The lookup finds the addresses.
  obtain ⟨-, empty, -⟩ := lookup_start MI good route.name_valid viewed isLength sameStage atFront Q.opt.isSome asked .First
  have isInet : asked.class = 1#u16 := UScalar.eq_of_val_eq route.class_eq
  have asking : Asking MI most zone handle loads n 0#usize (staged0 s (back staged))
      (echoReply Q.opt.isSome responder.write.NOERROR len asked .First) := {
    held := held.frame (DnsResponderLookup.frame_staged MI s stage staged _ view viewed sameLength)
    inet, valid := route.name_valid, known, room := few, undelegated, empty
    named := fun x isView => by
      rw [viewed, ok.injEq] at isView
      exact isView ▸ atFront
    qtype := route.kind_eq
    qclass := isInet
    staged := by
      have short := route.name_valid.2
      rw [← Dns.Wire.length_flat] at short
      exact isLength.trans_le short }
  have lookup {res s1 rp1} (follow : responder.resolve.Server.follow MI _ _ ask = ok (res, s1, rp1)) :=
    And.intro (follow_answers hlaw asking follow)
      (followed MI hlaw good route.name_valid route.kind_eq route.class_eq viewed isLength sameStage atFront follow)
  rw [noOptQ] at lookup
  change responder.resolve.Server.answer MI s .Udp query out ask = _ at run
  rw [routed] at run
  obtain ⟨s1, rp1, follow, fin⟩ := standard_done isInet
    (fun follow => ⟨(lookup (noOptQ ▸ follow)).1.done, (lookup (noOptQ ▸ follow)).2.opt_eq⟩) run
  obtain ⟨answered, after⟩ := lookup (noOptQ ▸ follow)
  -- The reply is written.
  obtain ⟨rcode, aa, -⟩ := answered.head
  have noError : rp1.rcode.val = 0 := (congrArg UScalar.val rcode).trans DnsEffect.Responder.Write.NOERROR_val
  have fromZones : AllFrom (dataOf MI s).held (onlyAnswer (addressesAt n loads)) :=
    ⟨fun x mem => .inl ⟨x, held.from_zones inet n x (by simpa [onlyAnswer, Secs.all, Secs.empty] using mem), rfl⟩, by simp [onlyAnswer, Secs.empty]⟩
  have fits := DnsResponderLookupMisc.done_fits MI hlaw {
    good, decode := decoded, qr_false := asks.query, opcode_zero := asks.opcode, question_eq := asks.question
    opt_version_zero := by simp [noOpt]
    not_xfr := notTransfer
    class_ok := show ¬ ((Dns.bits 16 Dns.RRClass.inet).val = 0 ∨ 254 ≤ (Dns.bits 16 Dns.RRClass.inet).val) by decide
    read_ok := route.read_ok, id_eq := route.id_val, flags_eq := route.flags_val, kind_eq := route.kind_eq, class_eq := route.class_eq
    opt_none := route.opt_none, opt_some := route.opt_some, stage_ref := viewed, qname_len := isLength, stage_len_eq := sameStage
    qname_at := atFront, follow_ok := follow, built := answered.built, all_from := fromZones }
  have whole : 12 ≤ query.val.length := by simpa [wireOf] using (DnsResponderQuery.decoded_header _ _ _ decoded).1
  have rules := DnsResponderLookupSend.senderRules_built MI good query whole Q route.id_val route.flags_val config.udp_payload rp1
    (by omega) (addressQuestion n) _ fromZones
  have isReply : fullOf config.udp_payload Q rp1 (addressQuestion n) (onlyAnswer (addressesAt n loads)) = replyTo q (addressesAt n loads) :=
    fullOf_eq decoded asks route.id_val route.flags_val noError aa after.opt_eq
  obtain ⟨length, _, _, finished, wrote⟩ := finish_writes after answered.built noOptQ fits rules (isReply ▸ inUdp) (isReply ▸ inOut) isOut.short
  rw [finished, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at fin
  obtain ⟨rfl, rfl, rfl⟩ := fin
  exact ⟨length, rfl, (wrote_eq wrote).trans (congrArg Dns.Encode.message isReply)⟩

end DnsLoaded
