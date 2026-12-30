import DnsEngine.Effect.Names.Copied
import DnsEngine.Effect.Responder.Resolve.Selects
import DnsEngine.Lemmas.Responder.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Built.Follow
import DnsEngine.Lemmas.Responder.Undecoded

/-! # The zone lookup from its start

`lookup_start`: the state and the reply `answer` hands `Server::follow`, with
the question's name at the stage's front. `missing_named`: a name that
`follow` hands back as missing is valid. `any_tries_every_type`: how a lookup for
QTYPE ANY runs out of room. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupDone

variable {M Z R B O S X : Type}

/-- The message `m` that came as `query` is a query with one question `q`, with no OPT record or one of version 0. The server read it as `Q`, whose
question is `asked`, and put its name as `len1` octets at the front of the stage `s1`. -/
structure QuestionTaken (MI : responder.Memory M Z R B O S X) (config : responder.Config) (s : responder.Server M Z R B O S X) (query : Slice U8)
    (m : Dns.Message) (q : Dns.Question) (Q : responder.read.Query) (asked : responder.read.Asked) (t : S) (len1 : Usize) (s1 : Slice U8) :
    Prop where
  good : DnsResponderStore.StoreGood MI config s
  decode : Dns.decodeLenient (wireOf query.val) = .ok m
  qr_false : m.header.qr = false
  opcode_zero : m.header.opcode.val = 0
  question_eq : m.question = [q]
  opt_version_zero : ∀ o, m.opt? = some o → o.version.val = 0
  read_ok : responder.read.read query = ok Q
  id_eq : Q.id.val = Dns.be16 (wireOf query.val) 0
  flags_eq : Q.flags.val = Dns.be16 (wireOf query.val) 2
  kind_eq : asked.kind.val = q.qtype.val
  class_eq : asked.class.val = q.qclass.val
  opt_none : m.opt? = none → Q.opt_present = false ∧ Q.opt = none
  opt_some : ∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
    op.payload.val = o.udpPayloadSize.val ∧
    op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1
  qname_len : len1.val = q.qname.flat.length
  stage_len_eq : ∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 → s1.length = st0.length
  qname_at : Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat

theorem QuestionTaken.name_valid {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
    {query : Slice U8} {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S} {len1 : Usize}
    {s1 : Slice U8} (taken : QuestionTaken MI config s query m q Q asked t len1 s1) : q.qname.Valid :=
  Dns.Wire.decode_question_names taken.decode q (by rw [taken.question_eq]; exact List.mem_singleton_self q)

/-- Where the lookup starts: the store invariant, no record yet, and the
question's name staged at the front. -/
theorem lookup_start (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {t : S}
    {s1 : Slice U8} {len1 : Usize} {n : Dns.Name} (hv : n.Valid)
    (ht : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1) (hlen : len1.val = n.flat.length)
    (hl : ∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 →
      s1.length = st0.length)
    (hat : Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 n.flat) (opt : Bool)
    (asked : responder.read.Asked) (any : responder.write.AnyAnswer) :
    DnsResponderStore.StoreGood MI config (staged0 s t) ∧
      Built MI (staged0 s t) (echoReply opt responder.write.NOERROR len1 asked any) Secs.empty ∧
      NameIn MI (staged0 s t) (echoReply opt responder.write.NOERROR len1 asked any) 0#usize
        (echoReply opt responder.write.NOERROR len1 asked any).qname_len := by
  have hrd := DnsResponderUndecoded.store_ready MI config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  obtain ⟨rows, hrows⟩ := hrd.sections
  have hl1 := hl st0 hst0
  have hfl : n.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  exact ⟨DnsResponderStore.StoreGood.frame MI hg t s.arenas.sections s.scratch
      (fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨s1, ht, hl1⟩) (fun rs h => ⟨rs, h, rfl⟩),
    built_empty MI _ _ s1 ht rows hrows (by simp only [echoReply, DnsBuild.reply]; omega)
      (hrd.rows_pos rows hrows) rfl rfl rfl rfl,
    ⟨n, hv, hlen, fun st h => by rw [ht, ok.injEq] at h; subst h; exact hat⟩⟩

/-- The result of `lookup` is that of one run of `follow` for the same question. -/
theorem QuestionTaken.last_run {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {query : Slice U8} {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query}
    {asked : responder.read.Asked} {t : S} {len1 : Usize} {s1 : Slice U8} {opt : Bool} {any : responder.write.AnyAnswer} {ask : responder.Ask}
    {res} {rp' : responder.write.Reply} (taken : QuestionTaken MI config s query m q Q asked t len1 s1)
    (run : responder.resolve.Server.lookup MI (staged0 s t) (echoReply opt responder.write.NOERROR len1 asked any) ask = ok (res, s', rp')) :
    ∃ s0 any0 st0, DnsResponderBare.Frame MI (staged0 s t) s0 ∧ DnsEffect.Responder.Resolve.isOne any0 = DnsEffect.Responder.Resolve.isOne any ∧
      QuestionTaken MI config s0 query m q Q asked s0.arenas.stage len1 st0 ∧
      responder.resolve.Server.follow MI s0 (echoReply opt responder.write.NOERROR len1 asked any0) ask = ok (res, s', rp') := by
  have staged := (lookup_start MI taken.good taken.name_valid taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at opt asked any).1
  obtain ⟨_, same, long, -⟩ := (DnsResponderUndecoded.store_ready MI config _ staged).stage
  obtain rfl := DnsEffect.Lib.ok_inj (taken.stage_ref.symm.trans same)
  obtain ⟨s0, any0, st0, frame, isOne, view, -, atFront, follow⟩ := DnsResponderLookup.last_run hlaw
    (DnsResponderLookup.storeGood_rowsShort MI hlaw staged) taken.stage_ref (by omega) taken.name_valid taken.qname_len taken.qname_at run
  exact ⟨s0, any0, st0, frame, isOne, { taken with
    good := frame.good staged, stage_ref := view, qname_at := atFront
    stage_len_eq := fun _ same => by rw [view, ok.injEq] at same; rw [same] }, follow⟩

/-- When `lookup` has no room for the answer to QTYPE ANY by one RRset, it has tried each TYPE that a record of the server has: `follow` ran for that
TYPE and the same question, and had no room. -/
theorem QuestionTaken.any_tries_every_type {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} {query : Slice U8} {m : Dns.Message} {q : Dns.Question}
    {Q : responder.read.Query} {asked : responder.read.Asked} {t : S} {len1 : Usize} {s1 : Slice U8} {opt : Bool} {any : responder.write.AnyAnswer}
    {ask : responder.Ask} {rp' : responder.write.Reply} (taken : QuestionTaken MI config s query m q Q asked t len1 s1)
    (isAny : q.qtype.val = Dns.RRType.any) (one : DnsEffect.Responder.Resolve.isOne any = true)
    (run : responder.resolve.Server.lookup MI (staged0 s t) (echoReply opt responder.write.NOERROR len1 asked any) ask = ok (.Err (), s', rp')) :
    ∀ row ∈ recordRows MI s, ∃ s0 s2 rp2, Keeps MI len1.val (staged0 s t) s0 ∧
      responder.resolve.Server.follow MI s0 (echoReply opt responder.write.NOERROR len1 asked (.One (some row.kind))) ask =
        ok (.Err (), s2, rp2) := by
  intro row held
  have staged := (lookup_start MI taken.good taken.name_valid taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at opt asked any).1
  obtain ⟨_, same, long, -⟩ := (DnsResponderUndecoded.store_ready MI config _ staged).stage
  obtain rfl := DnsEffect.Lib.ok_inj (taken.stage_ref.symm.trans same)
  have few := taken.name_valid.2
  rw [← Dns.Wire.length_flat, ← taken.qname_len] at few
  obtain ⟨j, inUse, rfl⟩ := List.getElem_of_mem held
  have lt : j < s.records_len.val := DnsResponderStore.recordRows_length MI (taken.good.toW MI none) ▸ inUse
  obtain ⟨i, rfl⟩ := DnsEffect.Lib.usize_of_le lt.le
  obtain ⟨_, _, read, isRow⟩ := DnsResponderStore.row_view MI hlaw (staged.toW MI none) i lt
  exact lookup_tries (L := s1.length) hlaw le_rfl (fun _ same => by rw [taken.stage_ref, ok.injEq] at same; rw [same])
    (DnsResponderLookup.storeGood_rowsShort MI hlaw staged) ⟨few.trans (by omega), few.trans (by decide)⟩
    (UScalar.eq_of_val_eq (taken.kind_eq.trans (isAny.trans DnsEffect.Responder.Resolve.ANY_val.symm))) one run lt read
    (Nat.pos_of_ne_zero isRow.kind.ne_zero)

/-- What `Name::copied` takes out of the stage is the name that lies there. -/
theorem copied_isName {st : Slice U8} {a l : Usize} {k : Nat} {n : Dns.Name} (valid : n.Valid) (length : l.val = n.flat.length)
    (staged : Dns.Wire.At (wireOf (st.val.take k)) a.val n.flat) : ∃ nm, names.Name.copied st a l = ok nm ∧ IsName nm n := by
  obtain ⟨post, hpost⟩ := at_prefix (List.take_prefix _ _) staged
  have hlen255 : n.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact valid.2
  have hin : a.val + l.val ≤ st.length := by
    have := congrArg List.length hpost
    simp only [wireOf, List.length_drop, List.length_map, List.length_append] at *
    have : 1 ≤ n.flat.length := by simp [Dns.Name.flat]
    simp only [Slice.length]; omega
  obtain ⟨nm', hrun, hbytes⟩ := DnsEffect.Names.copied_eq st a l hin (by omega)
  exact ⟨nm', hrun, valid, by rw [hbytes, DnsResponderLift.wireOf_take, DnsResponderLift.wireOf_drop, hpost, length, List.take_left]⟩

theorem missing_named (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    DnsResponderLookup.MissingNamed MI (DnsResponderStore.StoreGood MI) := by
  intro config s ask t len1 s1 n opt asked any self1 rp1 a l st hg hv ht hlen hl hat hfol hst
  obtain ⟨hg0, hb0, hn0⟩ := lookup_start MI hg hv ht hlen hl hat opt asked any
  obtain ⟨m, hmv, hml, hmat⟩ := (follow_inv MI hlaw hg0 _ ask hb0 hn0 hfol).missing a l rfl
  exact (copied_isName hmv hml (hmat st hst)).imp fun _ ⟨copied, isName⟩ => ⟨copied, m, isName⟩

end DnsResponderLookupDone
