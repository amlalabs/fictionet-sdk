import DnsEngine.Top.Loaded.Lookup
import DnsEngine.Top.Loaded.Short
import DnsEngine.Top.Responder.LookupMeets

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

/-- `standard` writes the reply that the lookup built, if the query had no OPT record. -/
theorem standard_done (hlaw : DnsResponderArena.MemoryLawful MI) {s s1 : responder.Server M Z R B O S X} {Q : responder.read.Query}
    {rp rp1 : responder.write.Reply} {on : responder.Transport} {out : Slice U8} {ask : responder.Ask} {res} (inet : rp.qclass = 1#u16)
    (noOpt : rp1.opt = false) (lookup : responder.resolve.Server.lookup MI s rp ask = ok (.Ok .Done, s1, rp1))
    (finish : responder.write.Server.finish MI s1 Q rp1 on .AsNeeded out = ok res) : responder.resolve.Server.standard MI s Q rp on .AsNeeded out ask = ok res := by
  obtain ⟨_, view⟩ := ref_ok hlaw.stage s1.arenas.stage
  exact (DnsEffect.Responder.Resolve.standard_effect ..).mpr (.ended (by rw [inet]; decide) lookup
    trivial view (by rw [DnsEffect.Responder.Resolve.noRoomB, noOpt, Bool.false_and]) finish)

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

/-- The server that runs answers what was loaded. -/
theorem engine_answers (hlaw : DnsResponderArena.MemoryLawful MI) : AnswersWhatWasLoaded (engine MI) := by
  intro most zone handle loads s loaded inet query out ask q n isQuery isOut decoded asks known few undelegated reply inUdp inOut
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
  obtain ⟨-, empty, -⟩ := lookup_start MI good route.name_valid viewed isLength sameStage atFront Q.opt.isSome asked (.One none)
  have isInet : asked.class = 1#u16 := UScalar.eq_of_val_eq route.class_eq
  have asking : Asking MI most zone handle loads n 0#usize (staged0 s (back staged))
      (echoReply Q.opt.isSome responder.write.NOERROR len asked (.One none)) := {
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
  obtain ⟨s1, rp1, follow, answered⟩ := follow_answers hlaw asking ask
  have after := followed MI hlaw good route.name_valid route.kind_eq route.class_eq viewed isLength sameStage atFront follow
  rw [noOptQ] at after
  -- The reply is written.
  obtain ⟨rcode, aa, -⟩ := answered.head
  have noError : rp1.rcode.val = 0 := (congrArg UScalar.val rcode).trans DnsEffect.Responder.Write.NOERROR_val
  have fromZones : AllFrom (dataOf MI s).held (onlyAnswer (addressesAt n loads)) :=
    ⟨fun x mem => .inl ⟨x, held.from_zones inet n x (by simpa [onlyAnswer, Secs.all, Secs.empty] using mem), rfl⟩, by simp [onlyAnswer, Secs.empty]⟩
  obtain ⟨few', isContent⟩ := DnsResponderLookupMeets.doneContent MI hlaw (any := .One none) {
    good, decode := decoded, qr_false := asks.query, opcode_zero := asks.opcode, question_eq := asks.question
    opt_version_zero := by simp [noOpt]
    not_xfr := notTransfer
    class_ok := show DnsEffect.Responder.Store.DataClass (Dns.bits 16 Dns.RRClass.inet).val by decide
    read_ok := route.read_ok, id_eq := route.id_val, flags_eq := route.flags_val, kind_eq := route.kind_eq, class_eq := route.class_eq
    opt_none := route.opt_none, opt_some := route.opt_some, stage_ref := viewed, qname_len := isLength, stage_len_eq := sameStage
    qname_at := atFront, follow_ok := follow, built := answered.built, all_from := fromZones }
  have is := isContent (Slice.new _)
  have isReply : fullOf config.udp_payload Q rp1 (addressQuestion n) (onlyAnswer (addressesAt n loads)) = replyTo q (addressesAt n loads) :=
    fullOf_eq decoded asks route.id_val route.flags_val noError aa after.opt_eq
  rw [← after.config_eq] at is isReply
  obtain ⟨_, _, -, enough, chosen, -, sends⟩ := (sendable_of_built hlaw answered.built after.question (by simp [after.opt_eq]) after.stage_max
    after.rows_pos few' is.referral is.fits is.send is.rules).as_needed hlaw .Udp
  have sameLength := congrArg (fun reply => (Dns.Encode.message reply).length) isReply
  obtain rfl := chosen.eq_whole ((sameLength.trans_le inUdp).trans enough)
  obtain ⟨_, _, _, finish, sent, -⟩ := sends isOut.short
  have finish := routed.trans (standard_done hlaw isInet after.opt_eq ((DnsEffect.Responder.Resolve.lookup_effect ..).mpr (.found follow)) finish)
  cases sent with
  | whole wrote => exact ⟨_, _, _, finish, wrote.octets.trans (congrArg Dns.Encode.message isReply)⟩
  | noRoom isLength over => exact absurd inOut (not_le.mpr (isLength.trans sameLength ▸ over))

end DnsLoaded
