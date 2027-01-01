import DnsEngine.Lemmas.Responder.AnswerAll
import DnsEngine.Lemmas.Responder.Lookup.Frame.Lookup
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Effect.Responder.Resolve.Standard
import DnsEngine.Effect.Responder.Resolve.OptRoom
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Names.Limit

/-! # The zone lookup's replies, against `AnswerServes`

A standard query that decodes with one question, EDNS VERSION 0 or no OPT,
a QTYPE other than AXFR and IXFR and a QCLASS of data reaches
`Server::standard`, which runs the zone lookup `Server::lookup` and then:
SERVFAIL when the lookup ran out of room (RFC 1035 4.1.1), the name handed
back as `Missing` when the caller asked first, or `finish` on the reply the
lookup built.

* `lookup_route`: `answer` reaches `standard` with the reply echoing the
  question, its name staged at the stage's front.
* `after_lookup`: what `standard` does after `lookup`.
* `last_run`: the run of `follow` that ends the lookup.
* `LookupReturns`, `DoneServes`, `MissingNamed`: the lookup returns, and the
  cases of a finished reply and of a name handed back as missing.
* `lookupServes_of_done`: the lookup serves the query, given those three. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError DnsResponderFinish DnsResponderEchoed
open DnsResponderLookupFrame
open DnsEffect.Responder.Store (DataClass)

namespace DnsResponderLookup


variable {M Z R B O S X : Type}

/-- The name of the first question is expanded to the front of the stage. -/
theorem asked_staged {query st0 : Slice U8} {Q : responder.read.Query} {q : Dns.Question} {asked : responder.read.Asked}
    (first : DnsResponderEcho.FirstAskedAt query Q q asked) (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max) :
    ∃ len1 s1, responder.read.expand query asked.name.start st0 0#usize = ok (some len1, s1) ∧ len1.val = q.qname.flat.length ∧
      s1.length = st0.length ∧ Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat := by
  have hstart := first.start_12; have hat := first.name_at; have hle := first.name_fits; have hv := first.name_valid
  have hfl' : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hnl : q.qname.length < q.qname.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    clear hat hle hfl' hv
    induction q.qname <;> simp_all; omega
  obtain ⟨r, cur', hwalk, _hr10⟩ := DnsResponderEcho.expand_flat query 0#usize (by omega) q.qname hv.1
    asked.name.start 0#usize 0#usize st0 (by rw [hstart]; exact hat) (by rw [hstart]; exact hle)
    (by simp; omega) (by simp only [Slice.length] at hstl ⊢; simp; omega) (by omega)
    (by simp; simp [Slice.length] at hle; omega)
  obtain ⟨hrr, hcur⟩ := _hr10
  have hexp : responder.read.expand query asked.name.start st0 0#usize = ok (some r, cur') :=
    (DnsEffect.Responder.Read.expand_effect query asked.name.start st0 0#usize (some r, cur')).mpr
      ⟨by simp only [Slice.length] at *; omega, hwalk⟩
  have hrv : r.val = q.qname.flat.length := by rw [hrr]; simp
  have hcl : cur'.length = st0.length := by
    have := DnsEffect.Responder.Names.copied_length query.val st0.val asked.name.start.val
      ((0#usize : Std.Usize).val + (0#usize : Std.Usize).val) q.qname.flat.length
      (by rw [hstart]; simpa [Slice.length] using hle) (by simp [Slice.length] at hstl ⊢; omega)
    simp only [Slice.length]; rw [hcur, this]
  have htk : cur'.val.take r.val = (query.val.drop 12).take q.qname.flat.length := by
    rw [hcur, hrv, hstart]
    simp only [DnsEffect.Responder.Names.copied, show (0#usize : Std.Usize).val = 0 from rfl, Nat.add_zero,
      List.take_zero, List.nil_append]
    apply List.take_left'
    simp [Slice.length] at hle ⊢; omega
  have hatq : Dns.Wire.At (wireOf (cur'.val.take r.val)) 0 q.qname.flat := by
    rw [htk]
    refine ⟨[], ?_⟩
    have := Dns.Wire.at_slice hat
    simp only [Dns.slice] at this
    simp only [wireOf, List.map_take, List.map_drop, List.drop_zero, List.append_nil] at this ⊢
    exact this
  exact ⟨r, cur', hexp, hrv, hcl, hatq⟩

/-- To a standard query of one question with EDNS VERSION 0 or no OPT and a
QTYPE other than AXFR and IXFR, `answer` stages the question's name at the
stage's front and goes on to `standard` with the reply echoing it. -/
structure LookupRouteAt (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) (st0 : Slice U8)
    (m : Dns.Message) (q : Dns.Question) (Q : responder.read.Query) (asked : responder.read.Asked) : Prop where
  read_ok : responder.read.read query = ok Q
  id_val : Q.id.val = Dns.be16 (wireOf query.val) 0
  flags_val : Q.flags.val = Dns.be16 (wireOf query.val) 2
  kind_eq : asked.kind.val = q.qtype.val
  class_eq : asked.class.val = q.qclass.val
  name_valid : q.qname.Valid
  opt_none : m.opt? = none → Q.opt_present = false ∧ Q.opt = none
  opt_some : ∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
    op.payload.val = o.udpPayloadSize.val ∧
    op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  staged : ∃ back len1 s1, MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s0.arenas.stage = ok (st0, back) ∧
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref (back s1) = ok s1 ∧
    len1.val = q.qname.flat.length ∧ s1.length = st0.length ∧
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat ∧
    responder.resolve.Server.answer MI s0 on query out ask =
      responder.resolve.Server.standard MI { s0 with arenas := { s0.arenas with stage := back s1 } } Q
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (anyOf on)) on .AsNeeded out ask

theorem lookup_route (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val = 0) (q : Dns.Question) (hq : m.question = [q])
    (hver0 : ∀ o, m.opt? = some o → o.version.val = 0)
    (hxfr : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252)) :
    ∃ Q asked, LookupRouteAt MI self on query out ask st0 m q Q asked := by
  obtain ⟨Q, evs, _hdr⟩ := DnsResponderBare.decoded_reads query hmax m hd hqr
  have h12 := _hdr.len12; have hqr8 := _hdr.qr_octet; have hread := _hdr.ok_eq; have hid := _hdr.id_val
  have hfl := _hdr.flags_val; have hqdQ := _hdr.qdcount_val; have hW := _hdr.whole_true; have hopQ := _hdr.opcode_val
  have hk := _hdr.kept; have hn := _hdr.opt_none; have hs := _hdr.opt_some; have hev := _hdr.events
  obtain ⟨asked, _hfa⟩ := DnsResponderEcho.first_asked query m hd Q evs hk hev q [] hq
  have hfirst := _hfa.first_eq; have hstart := _hfa.start_12; have hkind := _hfa.kind_eq; have hclass := _hfa.class_eq
  have hat := _hfa.name_at; have hle := _hfa.name_fits; have hv := _hfa.name_valid
  obtain ⟨s, back, hLw5⟩ := hlaw.stage self.arenas.stage; have hm := hLw5.as_mut; have hr := hLw5.as_ref; have hb := hLw5.write_back
  rw [hst0, ok.injEq] at hr
  subst hr
  obtain ⟨r, cur', hexp, hrv, hcl, hatq⟩ := asked_staged _hfa hstl hmax0 hmax
  have hroute := echo_route MI self on query out ask Q asked h12 hqr8 hread (by rw [hopQ, hop]) hW
    (by rw [hqdQ, hq]; rfl) hfirst st0 back hm r cur' hexp
  have hvok : versionOk Q = true := by
    cases hQo : Q.opt with
    | none => simp [versionOk, hQo]
    | some op =>
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨_, op', hQo', _hr9⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr9
        rw [hQo] at hQo'; cases hQo'
        have h0 := hver0 o ho
        simp only [versionOk, hQo, beq_iff_eq]
        rw [hver, h0]
  have hk' : ¬ (asked.kind.val = 251 ∨ asked.kind.val = 252) := by rw [hkind]; exact hxfr
  rw [hvok] at hroute
  simp only [↓reduceIte, hk'] at hroute
  exact ⟨Q, asked, {
    read_ok := hread, id_val := hid, flags_val := hfl, kind_eq := hkind, class_eq := hclass,
    name_valid := hv, opt_none := hn, opt_some := hs,
    staged := ⟨back, r, cur', ⟨hm, hb cur' hcl, hrv, ⟨hcl, hatq, hroute⟩⟩⟩ }⟩

/-- The reply `standard` sends when the lookup runs out of room: SERVFAIL,
AA clear, the question and nothing else (RFC 1035 4.1.1). -/
def failedOf (rp : responder.write.Reply) : responder.write.Reply :=
  { rp with
    rcode := responder.write.SERVFAIL
    aa := false
    answers := 0#usize
    authorities := 0#usize
    glue := 0#usize
    extra := 0#usize
    blocked := false
    staged := rp.qname_len }

/-- It is the reply that echoes the question, which the lookup keeps. -/
theorem failedOf_eq {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {opt : Bool} {rcode : U16} {len : Usize} {asked : responder.read.Asked} {any : responder.write.AnyAnswer}
    (moved : Moves MI k s (echoReply opt rcode len asked any) s' rp1) :
    failedOf rp1 = echoReply opt responder.write.SERVFAIL len asked any := by
  obtain ⟨-, -, len_, echo_, type_, class_, opt_, any_, -⟩ := moved
  cases rp1
  simp_all [failedOf, echoReply, DnsBuild.reply]

/-- What `standard` does with a QCLASS of data after `lookup`: it hands the name back when it is missing, sends SERVFAIL when the
lookup ran out of room (in the sections, or in the stage for the OPT record), and otherwise finishes the reply built, which leaves the OPT
record its 7 octets. -/
inductive AfterLookup (MI : responder.Memory M Z R B O S X) (s s1 : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp rp1 : responder.write.Reply) (on : responder.Transport) (st : Slice U8) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full → Prop
  | missing {a l : Usize} (hands : ∀ {truncate out} nm, names.Name.copied st a l = ok nm →
      responder.resolve.Server.standard MI s Q rp on truncate out ask = ok (.Missing nm, s1, out)) :
      AfterLookup MI s s1 Q rp rp1 on st ask (.Ok (.Missing a l))
  | failed {r} (why : ∀ step, r = .Ok step → DnsEffect.Responder.Resolve.Ends step ∧ st.length < rp1.staged.val + 7)
      (sends : ∀ {truncate out} res, responder.write.Server.finish MI s1 Q (failedOf rp1) on truncate out = ok res →
      responder.resolve.Server.standard MI s Q rp on truncate out ask = ok res) : AfterLookup MI s s1 Q rp rp1 on st ask r
  | built {step : responder.resolve.Step} (ends : DnsEffect.Responder.Resolve.Ends step)
      (room : rp1.opt = true → rp1.staged.val + 7 ≤ st.length)
      (sends : ∀ {truncate out} res, responder.write.Server.finish MI s1 Q rp1 on truncate out = ok res →
        responder.resolve.Server.standard MI s Q rp on truncate out ask = ok res) : AfterLookup MI s s1 Q rp rp1 on st ask (.Ok step)

/-- The stage has no room for the OPT record when fewer than 7 octets are left. -/
theorem no_room_iff (rp : responder.write.Reply) (st : Slice U8) :
    DnsEffect.Responder.Resolve.noRoomB rp st = true ↔ rp.opt = true ∧ st.length < rp.staged.val + 7 := by
  rw [DnsEffect.Responder.Resolve.noRoomB, Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, DnsEncWalk.usize_sat_val,
    DnsEffect.Responder.Resolve.OPT_ROOM_val, Slice.len_val]
  exact and_congr_right fun _ => by omega

theorem after_lookup {MI : responder.Memory M Z R B O S X} {s s1 : responder.Server M Z R B O S X} (Q : responder.read.Query)
    {rp rp1 : responder.write.Reply} (on : responder.Transport) {st : Slice U8} {ask : responder.Ask} {r}
    (good : DataClass rp.qclass.val) (run : responder.resolve.Server.lookup MI s rp ask = ok (r, s1, rp1))
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st) :
    AfterLookup MI s s1 Q rp rp1 on st ask r := by
  have standard {truncate out res} := (DnsEffect.Responder.Resolve.standard_effect MI s Q rp on truncate out ask res).mpr
  have ended {step : responder.resolve.Step} (ends : DnsEffect.Responder.Resolve.Ends step)
      (run : responder.resolve.Server.lookup MI s rp ask = ok (.Ok step, s1, rp1)) : AfterLookup MI s s1 Q rp rp1 on st ask (.Ok step) := by
    cases room : DnsEffect.Responder.Resolve.noRoomB rp1 st with
    | true =>
      refine .failed (fun _ same => ?_) fun _ finish => standard (.noRoom good run ends view room finish)
      cases same
      exact ⟨ends, ((no_room_iff rp1 st).mp room).2⟩
    | false =>
      exact .built ends (fun opt => by grind [no_room_iff rp1 st]) fun _ finish => standard (.ended good run ends view room finish)
  match r, run with
  | .Err (), run => exact .failed nofun fun _ finish => standard (.full good run finish)
  | .Ok (.Missing a l), run => exact .missing fun _ copied => standard (.missing good run view copied)
  | .Ok .Done, run => exact ended trivial run
  | .Ok (.Next a l), run => exact ended trivial run

/-- The state `answer` hands the lookup: the stage holding the question. -/
abbrev staged0 (self : responder.Server M Z R B O S X) (t : S) : responder.Server M Z R B O S X :=
  { self with arenas := { self.arenas with stage := t } }

theorem frame_staged (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (st0 s1 : Slice U8) (t : S)
    (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (ht : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1) (hl : s1.length = st0.length) :
    DnsResponderBare.Frame MI self (staged0 self t) :=
  ⟨t, self.arenas.sections, self.scratch, { eq := rfl, stage := fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨s1, ht, hl⟩, sections := fun x hx => ⟨x, hx, rfl⟩ }⟩

theorem rowsShort_staged (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X) (t : S)
    (h : RowsShort MI self) : RowsShort MI (staged0 self t) := fun i row hr => h i row hr

/-- Under the store invariant every zone row's RDATA is at most 65,535
octets. -/
theorem storeGood_rowsShort (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) :
    RowsShort MI s := by
  intro i row hi hrow
  obtain ⟨hil, y, hrec, hok⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
  rw [hrec, ok.injEq] at hrow; subst hrow
  have := hok.rdlen; omega

/-- What `follow` keeps, from the reply that echoes the question whose name is at the front of the stage. -/
theorem echoed_moves {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X}
    {st : Slice U8} {n : Dns.Name} {opt : Bool} {rcode : U16} {len : Usize} {asked : responder.read.Asked} {any : responder.write.AnyAnswer}
    {ask : responder.Ask} {res} {rp' : responder.write.Reply} (short : RowsShort MI s)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (long : 255 ≤ st.length) (valid : n.Valid)
    (isLength : len.val = n.flat.length)
    (follow : responder.resolve.Server.follow MI s (echoReply opt rcode len asked any) ask = ok (res, s', rp')) :
    Moves MI len.val s (echoReply opt rcode len asked any) s' rp' ∧ StepIn st.length res ∧ ∀ a l, res ≠ .Ok (.Next a l) := by
  have few := valid.2
  rw [← Dns.Wire.length_flat, ← isLength] at few
  exact follow_moves MI hlaw _ _ _ _ ask le_rfl (fun _ same => by rw [view, ok.injEq] at same; rw [same]) short
    ⟨few.trans long, few.trans (by decide)⟩ follow

/-- The result of `lookup` is that of one run of `follow`, which starts with the same name at the front of the stage. -/
theorem last_run {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X}
    {st : Slice U8} {n : Dns.Name} {opt : Bool} {rcode : U16} {len : Usize} {asked : responder.read.Asked} {any : responder.write.AnyAnswer}
    {ask : responder.Ask} {res} {rp' : responder.write.Reply} (short : RowsShort MI s)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (long : 255 ≤ st.length) (valid : n.Valid)
    (isLength : len.val = n.flat.length) (atFront : Dns.Wire.At (wireOf (st.val.take len.val)) 0 n.flat)
    (run : responder.resolve.Server.lookup MI s (echoReply opt rcode len asked any) ask = ok (res, s', rp')) :
    ∃ s0 any0 st0, Keeps MI len.val s s0 ∧ DnsEffect.Responder.Resolve.isOne any0 = DnsEffect.Responder.Resolve.isOne any ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s0.arenas.stage = ok st0 ∧ st0.length = st.length ∧
      Dns.Wire.At (wireOf (st0.val.take len.val)) 0 n.flat ∧
      responder.resolve.Server.follow MI s0 (echoReply opt rcode len asked any0) ask = ok (res, s', rp') := by
  have few := valid.2
  rw [← Dns.Wire.length_flat, ← isLength] at few
  obtain ⟨s0, any0, kept, same, follow⟩ := lookup_follow (k := len.val) hlaw le_rfl
    (fun _ same => by rw [view, ok.injEq] at same; rw [same]) short ⟨few.trans long, few.trans (by decide)⟩ run
  obtain ⟨st0, view0, sameLength, front⟩ := kept.stage view
  exact ⟨s0, any0, st0, kept, same, view0, sameLength, front ▸ atFront, follow⟩

/-- The last case of the lookup: what `finish` sends after `follow` built a
reply. -/
def DoneServes (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s on query out ask (m : Dns.Message) (q : Dns.Question) (Q : responder.read.Query)
    (asked : responder.read.Asked) (any : responder.write.AnyAnswer) (t : S) (len1 : Usize) (s1 : Slice U8)
    (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply),
    Good config s → 65535 ≤ out.length → out.length + 65600 ≤ Usize.max →
    query.length + 65600 ≤ Usize.max →
    Dns.decodeLenient (wireOf query.val) = .ok m → m.header.qr = false → m.header.opcode.val = 0 →
    m.question = [q] → (∀ o, m.opt? = some o → o.version.val = 0) →
    ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252) → DataClass q.qclass.val →
    responder.read.read query = ok Q →
    Q.id.val = Dns.be16 (wireOf query.val) 0 → Q.flags.val = Dns.be16 (wireOf query.val) 2 →
    asked.kind.val = q.qtype.val → asked.class.val = q.qclass.val →
    (m.opt? = none → Q.opt_present = false ∧ Q.opt = none) →
    (∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
      op.payload.val = o.udpPayloadSize.val ∧
      op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk) →
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1 →
    len1.val = q.qname.flat.length →
    (∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 → s1.length = st0.length) →
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat → DnsEffect.Responder.Resolve.isOne any = isUdp on →
    responder.resolve.Server.follow MI (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked any) ask =
      ok (.Ok .Done, self1, rp1) →
    (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self1.arenas.stage = ok st →
      rp1.opt = true → rp1.staged.val + 7 ≤ st.length) →
    ∃ o s' out', responder.write.Server.finish MI self1 Q rp1 on .AsNeeded out = ok (o, s', out') ∧
      DnsResponderBare.Frame MI s s' ∧ out'.length = out.length ∧
      ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
        (tOf on conn) (wireOf query.val) o out'

/-- `lookup` returns, from a stage with a valid question's name at its front. -/
def LookupReturns (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s ask (t : S) (len1 : Usize) (s1 : Slice U8) (n : Dns.Name) (opt : Bool)
    (asked : responder.read.Asked) (any : responder.write.AnyAnswer),
    Good config s → n.Valid → MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1 →
    len1.val = n.flat.length →
    (∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 →
      s1.length = st0.length) →
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 n.flat →
    ∃ r self1 rp1, responder.resolve.Server.lookup MI (staged0 s t)
      (echoReply opt responder.write.NOERROR len1 asked any) ask = ok (r, self1, rp1)

/-- A name that `follow` hands back as missing, from a stage with a valid
question's name at its front, can be copied out of the stage and is a valid
name. -/
def MissingNamed (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s ask (t : S) (len1 : Usize) (s1 : Slice U8) (n : Dns.Name) (opt : Bool)
    (asked : responder.read.Asked) (any : responder.write.AnyAnswer)
    (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (a l : Usize) (st : Slice U8),
    Good config s → n.Valid → MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1 →
    len1.val = n.flat.length →
    (∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 →
      s1.length = st0.length) →
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 n.flat →
    responder.resolve.Server.follow MI (staged0 s t)
      (echoReply opt responder.write.NOERROR len1 asked any) ask = ok (.Ok (.Missing a l), self1, rp1) →
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self1.arenas.stage = ok st →
    ∃ nm, names.Name.copied st a l = ok nm ∧ NameOk nm

/-- A server failure with the question of a standard query is a reply to it that the RFCs allow (RFC 1035 4.1.1). -/
theorem failure_serves {config : responder.Config} {addresses : Slice fictionet_core.addresses.Address} {data : Dns.Run.ServedData} {on : Dns.Transport}
    {query out : Slice U8} {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {len : Usize} {payload : U16}
    (read : Dns.decodeLenient (wireOf query.val) = .ok m) (qr : m.header.qr = false) (standard : m.header.opcode.val = 0) (one : m.question = [q])
    (version : ∀ o, m.opt? = some o → o.version.val = 0) (id : Q.id.val = Dns.be16 (wireOf query.val) 0)
    (flags : Q.flags.val = Dns.be16 (wireOf query.val) 2) (none_ : m.opt? = none → Q.opt_present = false ∧ Q.opt = none)
    (some_ : ∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧ op.payload.val = o.udpPayloadSize.val ∧
      op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk)
    (wrote : Wrote len out (echoMsg payload Q responder.write.SERVFAIL q))
    (fits : Dns.Wire.MessageFits (echoMsg payload Q responder.write.SERVFAIL q))
    (rules : Dns.SenderRules (echoMsg payload Q responder.write.SERVFAIL q))
    (rcode : (echoMsg payload Q responder.write.SERVFAIL q).rcode = responder.write.SERVFAIL.val)
    (few : (Dns.Encode.message (echoMsg payload Q responder.write.SERVFAIL q)).length ≤ 282) :
    AnswerServes ((respOf config addresses).withData data) on (wireOf query.val) (.Reply len) out := by
  replace rcode : _ = Dns.Rcode.servFail := rcode.trans DnsEffect.Responder.Write.SERVFAIL_val
  have aa : (echoMsg payload Q responder.write.SERVFAIL q).header.aa = false :=
    (header_of Q.id.val (flagsAT Q.flags.val responder.write.SERVFAIL.val false false) (by scalar_tac) (flagsAT_lt _ _ _ _)).aa.trans
      (by rw [fa_aa]; rfl)
  obtain ⟨opq, ra, supported⟩ := DnsResponderAnswerAll.resp_facts config addresses data
  refine echo_served _ opq ra _ query m read qr Q id flags q one _ _ fits rules len out wrote (by omega) (by rw [rcode]; decide) ?_ ?_ ?_ ?_
  · intro no; rw [(none_ no).2]; rfl
  · intro o isOpt
    obtain ⟨-, op, kept, -, -, dnssec⟩ := some_ o isOpt
    exact ⟨by simp [kept], by rw [doOf_eq Q op kept]; exact dnssec,
      ⟨fun bad => absurd (version o isOpt) bad, fun bad => by rw [rcode] at bad; cases bad⟩⟩
  · intro no; rw [supported _ standard] at no; cases no
  · intro _ _ _ _ notFailure
    exact absurd ⟨rcode, aa, by simp [echoMsg, DnsResponderTrunc.reply], by simp [echoMsg, DnsResponderTrunc.reply]⟩ notFailure

/-- `LookupServes` from the case where `follow` built a reply (`DoneServes`)
and the one where a name is missing (`MissingNamed`). When the lookup ran out
of room, SERVFAIL serves the query (RFC 1035 4.1.1, `ServerFailure`). -/
theorem lookupServes_of_done (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hready : ∀ config s, Good config s → DnsResponderAnswerAll.Ready MI s)
    (hframe : ∀ config s s1, Good config s → DnsResponderBare.Frame MI s s1 → Good config s1)
    (hshort : ∀ config s, Good config s → RowsShort MI s)
    (hF : LookupReturns MI Good) (hN : MissingNamed MI Good) (hD : DoneServes MI Good) : DnsResponderAnswerAll.LookupServes MI Good := by
  intro config s on query out ask m q hg hout hout' hq hd hqr hop hq1 hver0 hxfr hcls
  have hrd := hready config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  obtain ⟨rows, hrows⟩ := hrd.sections
  have hrows1 := hrd.rows_pos
  have hzones := hrd.zones
  have hmax : query.val.length + 65600 ≤ Usize.max := by simpa [Slice.length] using hq
  obtain ⟨Q, asked, _hlr⟩ :=
    lookup_route MI s on query out ask hlaw st0 hst0 hstl hmax0 hmax m hd hqr hop q hq1 hver0 hxfr
  have hread := _hlr.read_ok; have hid := _hlr.id_val; have hfl := _hlr.flags_val
  have hkind := _hlr.kind_eq; have hclass := _hlr.class_eq; have hv := _hlr.name_valid
  have hn := _hlr.opt_none; have hs := _hlr.opt_some
  obtain ⟨back, len1, s1, _hst⟩ := _hlr.staged
  obtain ⟨hm, hb, hlen1, _hst2⟩ := _hst
  obtain ⟨hl1, hat1, hroute⟩ := _hst2
  unfold Serves
  rw [hroute]
  have hcls' : DataClass (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (anyOf on)).qclass.val := by
    simp only [echoReply, DnsBuild.reply]; rw [hclass]; exact hcls
  have hl1' : ∀ x, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x → s1.length = x.length :=
    fun x hx => by rw [hst0, ok.injEq] at hx; exact hx ▸ hl1
  obtain ⟨r, self1, rp1, hrun⟩ := hF config s ask (back s1) len1 s1 q.qname Q.opt.isSome asked (anyOf on) hg hv hb hlen1 hl1' hat1
  have hfr0 := frame_staged MI s st0 s1 (back s1) hst0 hb hl1
  have hfl1 : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  obtain ⟨s2, any, st2, hfr2, hany, hst2, hl2, hat2, hfol⟩ :=
    last_run hlaw (rowsShort_staged MI s _ (hshort config s hg)) hb (by omega) hv hlen1 hat1 hrun
  have hfr2 := hfr0.trans hfr2.frame
  have hg2 := hframe config s s2 hg hfr2
  obtain ⟨hmv, -, hnext⟩ := echoed_moves hlaw (hshort config s2 hg2) hst2 (by omega) hv hlen1 hfol
  obtain ⟨cur, hcur, hcl, hctk⟩ := hmv.keeps.stage hst2
  have hfr1 := hfr2.trans hmv.keeps.frame
  have hl2' : ∀ x, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok x → st2.length = x.length :=
    fun x hx => by rw [hst2, ok.injEq] at hx; rw [hx]
  have hgood : ∀ s2, DnsResponderBare.Frame MI s s2 → Good config s2 := fun s2 h => hframe config s s2 hg h
  cases after_lookup Q on hcls' hrun hcur with
  | failed _ sends =>
    -- SERVFAIL
    have hrp := failedOf_eq hmv
    have ⟨_, _, _, kept⟩ := hfr1
    obtain ⟨rows1, hrows1', hrl⟩ := kept.sections rows hrows
    replace hrows1' := (congrArg (fun s => MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections) kept.eq).trans hrows1'
    have hcfg : self1.config = s.config := congrArg (·.config) kept.eq
    obtain ⟨len, self', out1, _hef⟩ := question_sent (Q := Q) (on := on) hlaw (echo_staged (opt := Q.opt.isSome) (any := any)
      (rcode := responder.write.SERVFAIL) hcur (by omega) (by omega) hrows1' (by rw [hrl]; exact hrows1 rows hrows) (by rw [hctk]; exact hat2)
      hlen1 hv hkind.symm hclass.symm) (.inl (by rw [echoReply, DnsBuild.reply, DnsEffect.Responder.Write.SERVFAIL_val]; decide))
      rfl (full := echoMsg self1.config.udp_payload Q responder.write.SERVFAIL q) rfl hout hout'
    have hfin' := _hef.run; have hfr2 := _hef.frame; have hol := _hef.out_len; have hw := _hef.wrote
    have hfits := _hef.fits; have hsend := _hef.rules; have hrcv : _ = responder.write.SERVFAIL.val := _hef.rcode; have hlenE := _hef.few
    have hfr3 := DnsResponderBare.Frame.trans hfr1 hfr2
    refine ⟨_, _, _, sends _ (hrp ▸ hfin'), hgood _ hfr3, hfr3.data, hol, fun addresses conn => ?_⟩
    rw [hcfg] at hw hfits hsend hrcv hlenE
    exact failure_serves hd hqr hop hq1 hver0 hid hfl hn hs hw hfits hsend hrcv hlenE
  | missing hands =>
    obtain ⟨nm, hcp, hnm⟩ := hN config s2 ask s2.arenas.stage len1 st2 q.qname _ asked _ self1 rp1 _ _ cur hg2 hv hst2 hlen1 hl2' hat2 hfol hcur
    exact ⟨_, _, _, hands nm hcp, hgood _ hfr1, hfr1.data, rfl, fun _ _ => hnm⟩
  | @built step ends hroom sends =>
    cases step with
    | Missing => exact ends.elim
    | Next a l => exact absurd rfl (hnext a l)
    | Done =>
      have hany' : DnsEffect.Responder.Resolve.isOne any = isUdp on := hany.trans (by cases on <;> rfl)
      obtain ⟨o, s', out', hfin, hfr', hol, hserve⟩ := hD config s2 on query out ask m q Q asked any s2.arenas.stage len1 st2
        self1 rp1 hg2 hout hout' hq hd hqr hop hq1 hver0 hxfr hcls hread hid hfl hkind hclass hn hs hst2 hlen1 hl2' hat2 hany' hfol
        (fun x hx => by rw [hcur, ok.injEq] at hx; exact hx ▸ hroom)
      have hfr' := hfr2.trans hfr'
      rw [hfr2.data] at hserve
      exact ⟨_, _, _, sends _ hfin, hgood _ hfr', hfr'.data, hol, hserve⟩

end DnsResponderLookup
