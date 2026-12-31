import DnsEngine.Lemmas.Resolver.QueryWire
import DnsEngine.Lemmas.Responder.Lookup.Exact.SameData
import DnsEngine.Effect.Responder.Resolve.BesideAnswers
import DnsEngine.Effect.Responder.Resolve.AnsweredType
import DnsEngine.Effect.Responder.Resolve.Followed

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNegative (AInv negative_ainv additional_ainv)

namespace DnsResponderLookupExact
variable {M Z R B O S X : Type}
variable (MI : responder.Memory M Z R B O S X)

/-- `beside_answers`: whether the staged name `m` owns a row of zone `z` of
TYPE `qtype`, a TYPE that may be beside a CNAME (`BesideAt`). -/
theorem beside_answers_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hg : StoreGood MI config s)
    (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (hm : StagedName MI s rp at_ m) :
    ∃ b, responder.resolve.Server.beside_answers MI s z at_ qtype = ok b ∧
      (b = true ↔ BesideAt (recordRows MI s) (octetsOf MI s) z qtype m) := by
  by_cases hb : Beside qtype.val
  · have hbc : responder.store.beside_cname qtype = ok true := by
      rw [beside_cname_eq]; simp [hb]
    obtain ⟨st, _, hview⟩ := hlaw.stage s.arenas.stage
    have hst := hview.as_ref
    obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
    obtain ⟨o, ho, hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z st at_ (some qtype) m rest hmv hrest
    refine ⟨_, (DnsEffect.Responder.Resolve.beside_answers_effect MI s z at_ qtype _).mpr
      (.beside hbc hst ho), ?_⟩
    constructor
    · intro hs
      cases o with
      | none => simp at hs
      | some c =>
        obtain ⟨hil, y, hfas⟩ := first_at_some MI hlaw hg z st at_ _ m rest hmv hrest c ho
        exact ⟨hb, _, List.getElem_mem hil, y, hfas.rr_eq, hfas.zone_eq, hfas.kind_eq _ rfl, hfas.name_equiv⟩
    · rintro ⟨-, r, hr, y, hy, hrz, hrk, he⟩
      cases o with
      | none =>
        exfalso
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        exact (hiff.mp rfl) j hj y hy hrz (fun kk hkk => by cases hkk; exact hrk) he
      | some c => rfl
  · have hbc : responder.store.beside_cname qtype = ok false := by
      rw [beside_cname_eq]; simp only [hb, decide_false]
    exact ⟨false, (DnsEffect.Responder.Resolve.beside_answers_effect MI s z at_ qtype _).mpr (.notBeside hbc),
      by simp only [Bool.false_eq_true, false_iff]; exact fun h => hb h.1⟩

/-- The CNAME row `c` of zone `z` at `m` that `node` took: its RR `y` went to
the answer section, and the lookup goes on to `y`'s target `t`, staged at `a`
with length `l`. -/
structure NodeCname (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (m : Dns.Name) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) (a l : Usize) (c : responder.RecordRow) (y : Dns.RR) (t : Dns.Name) :
    Prop where
  mem : c ∈ recordRows MI s
  rr : rrOf (octetsOf MI s) c = some y
  zone : c.zone = z
  kind : c.kind = responder.store.CNAME
  owner : Dns.Name.Equiv y.name m
  inv : AInv MI config held .Answer (A ++ [y]) s' rp'
  target : y.rdata = .cname t
  valid : t.Valid
  len : l.val = t.flat.length
  staged : StagedName MI s' rp' a t

/-- `node` going on to a CNAME's target: QTYPE neither CNAME nor `*`, no row
beside a CNAME the QTYPE selects, the head kept, and the CNAME row taken. -/
structure NodeNext (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize) (m : Dns.Name)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) (a l : Usize) : Prop where
  not_cname : rp.qtype ≠ responder.store.CNAME
  not_any : rp.qtype ≠ responder.resolve.ANY
  not_beside : ¬ BesideAt (recordRows MI s) (octetsOf MI s) z rp.qtype m
  head : SameHead rp rp'
  cname : ∃ c y t, NodeCname MI config held A s z m s' rp' a l c y t

/-- What `answered_type` chooses at the name `m` of a zone with the RRs `data`: the QTYPE, or the TYPE of an RR of the name when one RRset answers
ANY. -/
inductive AnsweredSpec (data : List Dns.RR) (qtype : U16) (any : responder.write.AnyAnswer) (m : Dns.Name) : U16 → Prop
  | keep (keep : qtype ≠ responder.resolve.ANY ∨ any = .All) : AnsweredSpec data qtype any m qtype
  /-- The name has no RR. -/
  | empty (one : any = .One none) (none_ : ∀ y ∈ data, ¬ Dns.Name.Equiv y.name m) : AnsweredSpec data qtype any m qtype
  | held {kind : Option U16} {y : Dns.RR} {w : U16} (isAny : qtype = responder.resolve.ANY) (one : any = .One kind)
      (mem : y ∈ data) (owner : Dns.Name.Equiv y.name m) (type : y.type.val = w.val) (kindIs : ∀ k, kind = some k → w = k) :
      AnsweredSpec data qtype any m w

/-- A name has no RR that `first_at` did not find. -/
theorem first_at_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hg : StoreGood MI config s) {z at_ : Usize} {m : Dns.Name} (hmv : m.Valid) (hm : StagedName MI s rp at_ m)
    {st : Slice U8} {kind : Option U16} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (scan : responder.store.Server.first_at MI s z st at_ kind = ok none) {y : Dns.RR} (mem : y ∈ zoneRRs MI s z.val)
    (type : ∀ k, kind = some k → y.type.val = k.val) : ¬ Dns.Name.Equiv y.name m := by
  obtain ⟨rest, hrest⟩ := drop_of_at (hm _ view)
  obtain ⟨_, scan', none_⟩ := first_at_spec MI hlaw (hg.toW MI none) z _ at_ kind m rest hmv hrest
  obtain rfl := DnsEffect.Lib.ok_inj (scan.symm.trans scan')
  obtain ⟨j, inUse, zone, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ y).mp mem
  exact none_.mp rfl j inUse y rr (UScalar.eq_of_val_eq zone) fun k is => UScalar.eq_of_val_eq (by rw [← type k is, (rrOf_fields rr).1, fin16_val])

theorem answered_type_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hg : StoreGood MI config s)
    (z at_ : Usize) (m : Dns.Name) (hmv : m.Valid) (hm : StagedName MI s rp at_ m)
    {w : U16} (h : responder.resolve.Server.answered_type MI s rp z at_ = ok (.Ok w)) :
    AnsweredSpec (zoneRRs MI s z.val) rp.qtype rp.any m w := by
  cases (DnsEffect.Responder.Resolve.answered_type_effect MI s rp z at_ _).mp h with
  | keep keep => exact .keep keep
  | empty _ one view scan => exact .empty one fun y mem => first_at_none MI hlaw hg hmv hm view scan mem nofun
  | held isAny one view scan read =>
    obtain ⟨rest, hrest⟩ := drop_of_at (hm _ view)
    obtain ⟨hil, y, hfas⟩ := first_at_some MI hlaw hg z _ at_ _ m rest hmv hrest _ scan
    obtain ⟨_, -, hrec, -⟩ := row_view MI hlaw (hg.toW MI none) _ hfas.in_records
    rw [hrec, ok.injEq] at read; subst read
    exact .held isAny one ((DnsResponderStore.mem_zoneRRs MI s _ y).mpr ⟨_, hil, congrArg UScalar.val hfas.zone_eq, hfas.rr_eq⟩) hfas.name_equiv
      (by rw [(rrOf_fields hfas.rr_eq).1, fin16_val]) hfas.kind_eq

/-- A name has no RR of the TYPE that is tried when `answered_type` finds none to choose. -/
theorem answered_type_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hg : StoreGood MI config s)
    (z at_ : Usize) (m : Dns.Name) (hmv : m.Valid) (hm : StagedName MI s rp at_ m)
    (h : responder.resolve.Server.answered_type MI s rp z at_ = ok (.Err ())) :
    rp.qtype = responder.resolve.ANY ∧ ∃ kind, rp.any = .One (some kind) ∧
      ∀ y ∈ zoneRRs MI s z.val, Dns.Name.Equiv y.name m → y.type.val ≠ kind.val := by
  cases (DnsEffect.Responder.Resolve.answered_type_effect MI s rp z at_ _).mp h with
  | unheld isAny one view scan =>
    refine ⟨isAny, _, one, fun y mem owner same => first_at_none MI hlaw hg hmv hm view scan mem (fun k is => ?_) owner⟩
    cases is
    exact same

/-- A TYPE other than the QTYPE is that of a row of the name, when one RRset answers ANY. -/
theorem AnsweredSpec.row {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {qtype : U16}
    {any : responder.write.AnyAnswer} {z : Usize} {m : Dns.Name} {w : U16} (answered : AnsweredSpec (zoneRRs MI s z.val) qtype any m w) :
    w = qtype ∨ DnsEffect.Responder.Resolve.isOne any = true ∧ qtype = responder.resolve.ANY ∧
      ∃ r ∈ recordRows MI s, ∃ y, rrOf (octetsOf MI s) r = some y ∧ r.zone = z ∧ Dns.Name.Equiv y.name m ∧ r.kind = w := by
  cases answered with
  | keep | empty => exact .inl rfl
  | held isAny one mem owner type =>
    obtain ⟨j, inUse, zone, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ _).mp mem
    exact .inr ⟨by rw [one]; rfl, isAny, _, List.getElem_mem inUse, _, rr, UScalar.eq_of_val_eq zone, owner,
      UScalar.eq_of_val_eq (by rw [← type, (rrOf_fields rr).1, fin16_val])⟩

theorem AnsweredSpec.qtype_of_not_any {data : List Dns.RR} {qtype : U16} {any : responder.write.AnyAnswer} {m : Dns.Name} {w : U16}
    (ha : AnsweredSpec data qtype any m w)
    (notAny : qtype ≠ responder.resolve.ANY) : w = qtype := by
  cases ha with
  | keep | empty => rfl
  | held isAny => exact absurd isAny notAny

theorem AnsweredSpec.sel_imp {data : List Dns.RR} {qtype : U16} {any : responder.write.AnyAnswer} {m : Dns.Name} {w : U16}
    (ha : AnsweredSpec data qtype any m w) {t : Nat} (ht : Dns.QuestionSelectsType w.val t) :
    Dns.QuestionSelectsType qtype.val t := by
  cases ha with
  | keep | empty => exact ht
  | held isAny =>
    rw [isAny, DnsResponderLookupNegative.ANY_val]
    exact Or.inr (Or.inl rfl)

/-- `node` completing the answer: why no CNAME was followed, the TYPE
`answered_type` picked, and the rows it selects added (`NodeSel`). -/
structure NodeDone (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize) (m : Dns.Name)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop where
  why : rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY ∨
    ¬ CnameAt (recordRows MI s) (octetsOf MI s) z m ∨
    BesideAt (recordRows MI s) (octetsOf MI s) z rp.qtype m
  sel : ∃ wanted Bs ph, AnsweredSpec (zoneRRs MI s z.val) rp.qtype rp.any m wanted ∧
    NodeSel MI config held A Bs ph (recordRows MI s) (octetsOf MI s) z wanted m rp s' rp'

/-- `node` at the name `m` of zone `z` (RFC 1034 4.3.2 step 3a). With QTYPE
neither CNAME nor `*` and a CNAME row of the zone at `m`: that row's RR goes to
the answer section and the lookup goes on to its target. Otherwise, on a reply
with no answer yet: every row of the zone owned by `m` that the QTYPE selects
goes to the answer, and nothing else; with none, NODATA (RCODE NOERROR). -/
theorem node_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (z at_ len : Usize) (hz : z.val < s.zones_len.val)
    (m : Dns.Name) (hmv : m.Valid) (hm : StagedName MI s rp at_ m) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (∀ a l, r = .Ok (.Next a l) → NodeNext MI config held A s rp z m s' rp' a l) ∧
    (r = .Ok .Done → NodeDone MI config held A s rp z m s' rp') := by
  have hg := hI.good
  obtain ⟨b', hb', hbiff⟩ := beside_answers_spec MI hlaw hg z at_ rp.qtype m hmv hm
  -- the walk over the zone rows: the rows `w` selects at `m`, then Done
  have hwalk : ∀ {w : U16} {fresh : Bool} {res : core.result.Result responder.resolve.Step responder.resolve.Full} {s' rp'},
      DnsEffect.Responder.Resolve.Node.Walk MI z at_ w fresh s rp 0#i32 0#usize res s' rp' →
      res = .Ok .Done →
      ∃ Bs ph, NodeSel MI config held A Bs ph (recordRows MI s) (octetsOf MI s) z w m rp s' rp' := by
    intro w fresh res s' rp' walk hdone
    have hI' : AInv MI config held .Answer (A ++ []) s rp := by simpa using hI
    obtain ⟨-, Bs, ph, E⟩ := node_walk_ainv MI hlaw hmv A (recordRows MI s) (octetsOf MI s) rp walk [] hI' hz hm
      rfl rfl (SameHead.refl rp) (fun x hx => by simp at hx) (fun r0 hr0 => by simp at hr0) _ hdone
    exact ⟨Bs, ph, E⟩
  match (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h with
  | .cname (b := b) (st := st) (c := c) (d := d) (row := row) (beside := beside) (wanted := wanted)
      (view := view) (first := first) (add := add) (read := read) =>
    rw [hb', ok.injEq] at beside; subst beside
    simp only [DnsEffect.Responder.Resolve.cnameWanted, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, Bool.not_eq_true] at wanted
    obtain ⟨⟨hq1, hq2⟩, hqb⟩ := wanted
    have hnb : ¬ BesideAt (recordRows MI s) (octetsOf MI s) z rp.qtype m := fun hB => by
      have := hbiff.mpr hB; rw [hqb] at this; cases this
    obtain ⟨rest, hrest⟩ := drop_of_at (hm st view)
    obtain ⟨hil, y, hfas⟩ := first_at_some MI hlaw hg z st at_ _ m rest hmv hrest c first
    obtain ⟨hm1, hsh, hadd⟩ := add_answer_ainv MI hlaw hI c hfas.in_records add
    obtain ⟨hil', y', hy', hin⟩ := hadd d rfl
    rw [hfas.rr_eq, Option.some.injEq] at hy'; subst hy'
    rw [hm1.keeps.record] at read
    obtain ⟨hil2, y2, hrec, hrowok⟩ := row_view MI hlaw (hg.toW MI none) c hfas.in_records
    rw [hrec, ok.injEq] at read; subst read
    have hyy : y2 = y := by have hy := hfas.rr_eq; rw [hrowok.rr, Option.some.injEq] at hy; exact hy
    subst hyy
    refine ⟨fun a l hal => ?_, fun hst' => by cases hst'⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    obtain ⟨t, ht, htv, -⟩ := DnsResponderLookupBuilt.cname_target hrowok hg.sizes.octets (hfas.kind_eq _ rfl)
    have hdlen : (Dns.flatRData y2.rdata).length = ((recordRows MI s)[c.val]'hil).data_len.val := (DnsResponderStore.rowOk_dataLength hrowok hg.sizes.octets).symm
    exact { not_cname := hq1, not_any := hq2, not_beside := hnb, head := hsh,
            cname := ⟨_, y2, t,
              { mem := List.getElem_mem hil, rr := hrowok.rr, zone := hfas.zone_eq, kind := hfas.kind_eq _ rfl,
                owner := hfas.name_equiv, inv := hin.1, target := ht, valid := htv,
                len := (by rw [← hdlen, ht]; rfl),
                staged := fun st h => by have hat := hin.2.2 st h; rw [ht] at hat; exact hat }⟩ }
  | .cnameFull .. | .unheld .. =>
    exact ⟨fun a l hal => (by cases hal), fun hst' => (by cases hst')⟩
  | .noCname (b := b) (st := st) (w := w) (beside := beside) (view := view) (first := first)
      (answered := answered) (walk := walk) .. =>
    rw [hb', ok.injEq] at beside; subst beside
    obtain ⟨rest, hrest⟩ := drop_of_at (hm st view)
    obtain ⟨o', ho', hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z _ at_ (some responder.store.CNAME) m rest
      hmv hrest
    rw [first, ok.injEq] at ho'; subst ho'
    have hnoc : ¬ CnameAt (recordRows MI s) (octetsOf MI s) z m := by
      rintro ⟨c, hc, y, hy, hcz, hck, he⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact (hiff.mp rfl) j hj y hy hcz (fun kk hkk => by cases hkk; exact hck) he
    exact ⟨fun a l hal => absurd hal (walk.not_next a l),
      fun hst' =>
        let ⟨Bs, ph, hsel⟩ := hwalk walk hst'
        { why := Or.inr (Or.inr (Or.inl hnoc)),
          sel := ⟨w, Bs, ph, answered_type_spec MI hlaw hg z at_ m hmv hm answered, hsel⟩ }⟩
  | .data (w := w) (beside := beside) (notWanted := notWanted) (answered := answered) (walk := walk) .. =>
    rw [hb', ok.injEq] at beside; subst beside
    refine ⟨fun a l hal => absurd hal (walk.not_next a l), fun hst' => ?_⟩
    obtain ⟨Bs, ph, hsel⟩ := hwalk walk hst'
    refine {
      why := ?_,
      sel := ⟨w, Bs, ph, answered_type_spec MI hlaw hg z at_ m hmv hm answered, hsel⟩ }
    by_cases h1 : rp.qtype = responder.store.CNAME
    · exact Or.inl h1
    · by_cases h2 : rp.qtype = responder.resolve.ANY
      · exact Or.inr (Or.inl h2)
      · right; right; right
        apply hbiff.mp
        revert notWanted
        cases b' <;> simp [DnsEffect.Responder.Resolve.cnameWanted, h1, h2]

/-! ## `dname`: a name below a DNAME -/

/-- `inv_restage` with the answer section's RRs. -/
theorem ainv_restage (_hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (t : S) (i : Usize) (hm : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t } }
      { rp with staged := i })
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → i.val ≤ st.length) :
    AInv MI config held ph A { s with arenas := { s.arenas with stage := t } } { rp with staged := i } := by
  obtain ⟨L, hR⟩ := hI.rows
  have hb := hR.built
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hI.good
  obtain ⟨st, rows, hba⟩ := hb
  obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hba.stage_ref
  have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by
    rw [← htk]
    have : st'.val.take rp.staged.val = (st'.val.take i.val).take rp.staged.val := by
      rw [List.take_take, Nat.min_eq_left (by simpa using hm.staged)]
    rw [this]; exact List.take_prefix _ _
  have hbuilt : Built MI { s with arenas := { s.arenas with stage := t } } { rp with staged := i } L :=
    ⟨st', rows, {
      stage_ref := hst',
      sections_ref := hba.sections_ref,
      staged_le := (by rw [hl]; exact hle st hba.stage_ref),
      answers_len := hba.answers_len,
      authorities_len := hba.authorities_len,
      glue_len := hba.glue_len,
      extra_len := hba.extra_len,
      sections_fit := hba.sections_fit,
      answers_flat := forall₂_prefix hp hba.answers_flat,
      authorities_flat := forall₂_prefix hp hba.authorities_flat,
      glue_flat := forall₂_prefix hp hba.glue_flat,
      extra_flat := forall₂_prefix hp hba.extra_flat }⟩
  exact { good := hg', data := (by rw [hd', hI.data]), rows := ⟨L, { hR with built := hbuilt }⟩ }

/-- The CNAME `dname` makes for the name `m` below the DNAME `y` with target
`t`: owned by `m`, the DNAME's CLASS and TTL, pointing at `m` with the
DNAME's owner replaced by `t` (RFC 6672 3.1). -/
def synthCname (m : Dns.Name) (y : Dns.RR) (t : Dns.Name) : Dns.RR :=
  {
    «name» := m,
    type := fin16 responder.store.CNAME,
    rclass := y.rclass,
    ttlRaw := y.ttlRaw,
    rdata := .cname (m.take (m.length - y.name.length) ++ t) }

/-- The answer section `A1` after `add_once` of the DNAME RR `y`: `A`, which
has a copy of it, or `A` with `y` added. -/
abbrev DnameAdded (A A1 : List Dns.RR) (y : Dns.RR) : Prop :=
  (A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]

/-- `dname` completing the answer with YXDOMAIN: the name the DNAME RR `y`
would make is longer than 255 octets (RFC 6672 2.2). -/
structure DnameLong (config : responder.Config) (held A : List Dns.RR)
    (rp : responder.write.Reply) (m : Dns.Name) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) (y : Dns.RR) (t : Dns.Name) (A1 : List Dns.RR) : Prop where
  inv : AInv MI config held .Answer A1 s' rp'
  rcode : rp'.rcode = responder.write.YXDOMAIN
  aa : rp'.aa = rp.aa
  blocked : rp'.blocked = rp.blocked
  name_le : y.name.length ≤ m.length
  too_long : 255 < (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length

/-- `dname` completing the answer with the synthesized CNAME, for QTYPE
CNAME or `*`. -/
structure DnameSynth (config : responder.Config) (held A : List Dns.RR)
    (rp : responder.write.Reply) (m : Dns.Name) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) (y : Dns.RR) (t : Dns.Name) (A1 : List Dns.RR) : Prop where
  kind : rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY
  head : SameHead rp rp'
  name_le : y.name.length ≤ m.length
  valid : Dns.Name.Valid (m.take (m.length - y.name.length) ++ t)
  inv : AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp'

/-- `dname` completing the answer, from the answer section `A1`. -/
structure DnameDone (config : responder.Config) (held A : List Dns.RR)
    (rp : responder.write.Reply) (m : Dns.Name) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) (y : Dns.RR) (t : Dns.Name) (A1 : List Dns.RR) : Prop where
  answer : DnameAdded A A1 y
  out : DnameLong MI config held A rp m s' rp' y t A1 ∨ DnameSynth MI config held A rp m s' rp' y t A1

/-- `dname` going on to the synthesized name, staged at `a` with length `l`. -/
structure DnameNext (config : responder.Config) (held A : List Dns.RR)
    (rp : responder.write.Reply) (m : Dns.Name) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) (y : Dns.RR) (t : Dns.Name) (a l : Usize) (A1 : List Dns.RR) : Prop where
  answer : DnameAdded A A1 y
  head : SameHead rp rp'
  name_le : y.name.length ≤ m.length
  valid : Dns.Name.Valid (m.take (m.length - y.name.length) ++ t)
  len : l.val = (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length
  staged : StagedName MI s' rp' a (m.take (m.length - y.name.length) ++ t)
  inv : AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp'
  not_cname : rp.qtype ≠ responder.store.CNAME
  not_any : rp.qtype ≠ responder.resolve.ANY

/-- `dname` at the name `m` below the DNAME row `d` of target `t` (RFC 6672
3.2 step 3c): the DNAME's RR goes to the answer section unless a SameRR copy
is there; then YXDOMAIN when the name with the DNAME's owner replaced by `t`
is longer than 255 octets (RFC 6672 2.2), otherwise the synthesized CNAME
(`synthCname`) goes at the end and the lookup goes on to that name. -/
structure DnameAInvAt (config : responder.Config) (held A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d : Usize) (m : Dns.Name)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply)
    (hil : d.val < (recordRows MI s).length) (y : Dns.RR) (t : Dns.Name) : Prop where
  rr_eq : rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y
  rdata_eq : y.rdata = .fields [] [t] []
  target_valid : t.Valid
  type_dname : y.type.val = 39
  on_done : r = .Ok .Done → ∃ A1, DnameDone MI config held A rp m s' rp' y t A1
  on_next : ∀ a l, r = .Ok (.Next a l) → ∃ A1, DnameNext MI config held A rp m s' rp' y t a l A1

/-- What the prefix of `dname` past `add_once` reads (`Dname.Shape`), as the
names it stands for: the name `m` at `at_`, below the DNAME's owner, and the
DNAME's target `t`. -/
structure DnamePrefix (s s1 : responder.Server M Z R B O S X) (d at_ pre : Usize) (m : Dns.Name)
    (hil : d.val < (recordRows MI s).length) (y : Dns.RR) (t : Dns.Name) (st1 o : Slice U8) : Prop where
  view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st1
  octets : responder.store.Server.octets MI s1 = ok o
  octets_eq : octetsOf MI s = wireOf o.val
  name_le : y.name.length ≤ m.length
  prefix_wire : wireOf ((st1.val.drop at_.val).take pre.val) = encs (m.take (m.length - y.name.length))
  prefix_len : pre.val = (encs (m.take (m.length - y.name.length))).length
  target_wire : wireOf ((o.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
    ((recordRows MI s)[d.val]'hil).data_len.val) = t.flat
  target_len : t.flat.length = ((recordRows MI s)[d.val]'hil).data_len.val

/-- The prefix of `dname` past `add_once`, on a server `s1` that keeps the
rows of `s`: row `d` as `s` holds it, and the name at `at_` as `DnamePrefix`
says. -/
theorem dname_prefix (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} (hg : StoreGood MI config s)
    {k : Nat} (hkeeps : Keeps MI k s s1) {d at_ : Usize} (hil : d.val < (recordRows MI s).length)
    {y : Dns.RR} (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) ((recordRows MI s)[d.val]'hil) y)
    {t : Dns.Name} (hyt : y.rdata = .fields [] [t] []) {m : Dns.Name} (hmv : m.Valid)
    (hn1 : StagedName MI s1 rp1 at_ m) {row : responder.RecordRow} {pre : Usize}
    (shape : DnsEffect.Responder.Resolve.Dname.Shape MI s1 d at_ row pre) :
    row = (recordRows MI s)[d.val]'hil ∧ ∃ st1 o, DnamePrefix MI s s1 d at_ pre m hil y t st1 o := by
  match shape with
  | .mk (st := st1) (o := o) (above := above) (labels := labels) (up := up) (skipped := skipped)
      (read := read) (view := view) (octets := octets) (ownerLabels := ownerLabels)
      (nameLabels := nameLabels) (up_ := up_) (skip := skip) (prefix_ := prefix_) =>
  have hd : d.val < s.records_len.val := by rw [← recordRows_length MI (hg.toW MI none)]; exact hil
  obtain ⟨hil2, -, hrec, -⟩ := row_view MI hlaw (hg.toW MI none) d hd
  rw [hkeeps.record, hrec, ok.injEq] at read
  subst read
  have hov : octetsOf MI s = wireOf o.val := by
    obtain ⟨oc', hoc', hov⟩ := octets_ok MI hlaw s
    have hoc1 : responder.store.Server.octets MI s1 = responder.store.Server.octets MI s := by
      obtain ⟨t1, t2, he, -⟩ := hkeeps; rw [he]; rfl
    rw [hoc1, hoc', ok.injEq] at octets; rw [hov, octets]
  -- the DNAME's owner, its labels
  obtain ⟨av, hav, havv⟩ := DnsEngineNames.zones_labels_rfc o _ y.name _ hrow.owner.1
    (drop_of_nameAt o hov hrow.owner)
  rw [hav, ok.injEq] at ownerLabels
  subst ownerLabels
  -- the name at `at_`, its labels and the octets of its first `up` labels
  obtain ⟨rest, hrest⟩ := drop_of_at (hn1 st1 view)
  obtain ⟨iv, hiv, hivv⟩ := DnsEngineNames.zones_labels_rfc st1 at_ m rest hmv hrest
  rw [nameLabels, ok.injEq] at hiv
  subst hiv
  have hle : y.name.length ≤ m.length := by omega
  have hup : up.val = m.length - y.name.length := by omega
  obtain ⟨pos, hpos, hposd⟩ := skip_spec st1 at_ up m rest (by omega) hmv.1 hrest
  rw [skip, ok.injEq] at hpos
  subst hpos
  have hflat := flat_split m up.val
  have hpre_len : pre.val = (encs (m.take up.val)).length := by
    have e1 := congrArg List.length hrest
    have e2 := congrArg List.length hposd
    rw [hflat] at e1
    simp only [List.length_map, List.length_drop, List.length_append] at e1 e2
    have := DnsQueryWire.flat_ne_nil (m.drop up.val)
    omega
  have hA : wireOf ((st1.val.drop at_.val).take pre.val) = encs (m.take up.val) := by
    have : wireOf ((st1.val.drop at_.val).take pre.val) =
        ((st1.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv)).take pre.val := by
      simp [wireOf, List.map_take]
    rw [this, hrest, hflat, List.append_assoc, hpre_len, List.take_left]
  have hB : wireOf ((o.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
      ((recordRows MI s)[d.val]'hil).data_len.val) = t.flat := by
    rw [wireOf_seg, ← hov, hrow.flat, hyt]
    simp [Dns.flatRData]
  have htl : t.flat.length = ((recordRows MI s)[d.val]'hil).data_len.val := by
    rw [← hB, wireOf_length, List.length_take, List.length_drop]
    have := hrow.data; have := hg.sizes.octets
    have : (octetsOf MI s).length = o.val.length := by rw [hov, wireOf_length]
    omega
  rw [hup] at hA hpre_len
  exact ⟨rfl, st1, o, {
    view := view
    octets := octets
    octets_eq := hov
    name_le := hle
    prefix_wire := hA
    prefix_len := hpre_len
    target_wire := hB
    target_len := htl }⟩

/-- `dnameStep` that stops (`Done`): a QTYPE of CNAME or `*`. -/
theorem dnameStep_done {r : core.result.Result Unit responder.resolve.Full} {qtype : U16} {nm t : Usize}
    (h : DnsEffect.Responder.Resolve.dnameStep r qtype nm t = .Ok .Done) :
    qtype = responder.store.CNAME ∨ qtype = responder.resolve.ANY := by
  unfold DnsEffect.Responder.Resolve.dnameStep at h
  split at h
  · cases h
  · split at h
    · rename_i stop; simpa only [Bool.or_eq_true, decide_eq_true_eq] using stop
    · cases h

/-- `dnameStep` that goes on (`Next`): a QTYPE neither CNAME nor `*`. -/
theorem dnameStep_next_type {r : core.result.Result Unit responder.resolve.Full} {qtype : U16}
    {nm t a l : Usize} (h : DnsEffect.Responder.Resolve.dnameStep r qtype nm t = .Ok (.Next a l)) :
    qtype ≠ responder.store.CNAME ∧ qtype ≠ responder.resolve.ANY := by
  unfold DnsEffect.Responder.Resolve.dnameStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i go
      constructor <;> intro same <;> apply go <;> simp [same]

/-- `dname` past `add_once`, with the CNAME that it makes at the end of the answer section `A1`. It stops there for a QTYPE of CNAME or `*`, and
goes on to the new name otherwise. -/
structure DnameMade (config : responder.Config) (held : List Dns.RR) (rp : responder.write.Reply) (m : Dns.Name)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) (y : Dns.RR) (t : Dns.Name) (A1 : List Dns.RR)
    (step : responder.resolve.Step) : Prop where
  head : SameHead rp rp'
  name_le : y.name.length ≤ m.length
  valid : Dns.Name.Valid (m.take (m.length - y.name.length) ++ t)
  inv : AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp'
  done : step = .Done → rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY
  next : ∀ a l, step = .Next a l → l.val = (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length ∧
    StagedName MI s' rp' a (m.take (m.length - y.name.length) ++ t) ∧ rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY

/-- The CNAME that `dname` makes, on the server that `add_once` left. -/
theorem dname_tail (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {held : List Dns.RR} {A1 : List Dns.RR}
    {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} (I1 : AInv MI config held .Answer A1 s1 rp1) {d at_ len : Usize}
    (hil : d.val < (recordRows MI s1).length) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s1) s1.octets_len.val (zoneRows MI s1) ((recordRows MI s1)[d.val]'hil) y) {t : Dns.Name}
    (hyt : y.rdata = .fields [] [t] []) (htv : t.Valid) (hy39 : y.type.val = 39) {m : Dns.Name} (hmv : m.Valid)
    (hml : len.val = m.flat.length) (hn1 : StagedName MI s1 rp1 at_ m) {row : responder.RecordRow} {pre tt : Usize}
    (shape : DnsEffect.Responder.Resolve.Dname.Shape MI s1 d at_ row pre) (newLen : tt.val = pre.val + row.data_len.val)
    (fits : tt.val ≤ responder.names.NAME_MAX.val) {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (tail : DnsEffect.Responder.Resolve.Dname.Tail MI s1 rp1 at_ len row pre tt r s' rp') :
    ∀ step, r = .Ok step → DnameMade MI config held rp1 m s' rp' y t A1 step := by
  obtain ⟨hyty, hycl, hytt⟩ := rrOf_fields hrow.rr
  obtain ⟨hrowe, st1, o, P⟩ := dname_prefix MI hlaw I1.good (Keeps.refl MI 0 s1) hil hrow hyt hmv hn1 shape
  subst hrowe
  have hi3le : tt.val ≤ 255 := by rw [DnsEffect.Responder.Names.NAME_MAX_val] at fits; exact fits
  have hle := P.name_le
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  match tail with
  | .againFull .. => exact fun _ h => (by cases h)
  | .dataFull .. => exact fun _ h => (by cases h)
  | .pushed (nm := nm) (a3 := a3) (e := e) (de := de) (s2 := s2) (s3 := s3) (reply2 := rp2) (reply3 := rp3)
      (rec := rec) (r := r0) (again := again) (stage := stage) (nameEnd := nameEnd) (dataEnd := dataEnd)
      (built := built) (push := push) =>
  obtain ⟨t2, st2, i', hsap⟩ := stage_again_prefix MI hlaw s1 rp1 at_ pre st1 P.view again
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre rp1.staged.val le_rfl Ls1 hLs1 again
  have hst2 := hsap.stage_ref; have hl2 := hsap.len_eq; have hi'le := hsap.dst_le
  have hP2 := hsap.prefix_eq; have hi'v := hsap.staged_val
  have hs2 := hsap.server_eq; have hrp2 := hsap.reply_eq; have hnm := hsap.at_eq
  subst hs2 hrp2 hnm
  have I2 := ainv_restage MI hlaw I1 t2 i' hm2
    (fun st h' => by rw [P.view, ok.injEq] at h'; subst h'; exact hi'le)
  have hoc2 : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref
      ({ s1 with arenas := { s1.arenas with stage := t2 } } : responder.Server M Z R B O S X).arenas.octets =
      ok o := P.octets
  obtain ⟨t3, st3, hs3, hstage3⟩ := stage_octets_prefix MI hlaw _ _ _ _ st2 hst2
    (by rw [hl2]; exact hi'le) o hoc2 stage
  obtain ⟨hst3, hl3, hc3⟩ := hstage3
  have hm3 := (stage_octets_moves MI hlaw _ { rp1 with staged := i' } _ _ i'.val le_rfl _
    (hm2.keeps.stageLen hLs1 hlaw) stage).1
  rcases hc3 with ⟨ho3, -, -⟩ | ⟨ho3, hfit3, hroom3, hstaged3⟩
  · cases ho3
  obtain ⟨i'', hi''v, hrp3, hP3⟩ := hstaged3
  have I3 := ainv_restage MI hlaw I2 t3 i'' (by rw [← hrp3]; exact hs3 ▸ hm3) (fun st h' => by
    rw [hst2, ok.injEq] at h'; subst h'; rw [hi''v]; exact hroom3)
  subst hs3 hrp3
  -- the staged octets
  obtain ⟨L1, hR105⟩ := I1.rows; have hb1 := hR105.built
  obtain ⟨st1', rows1, hba⟩ := hb1
  have hst1' := hba.stage_ref; have hstg1 := hba.staged_le
  rw [P.view, ok.injEq] at hst1'; subst hst1'
  have hP1l : (st1.val.take rp1.staged.val).length = rp1.staged.val := by
    simp only [List.length_take, Slice.length] at hstg1 ⊢; omega
  set SA := (st1.val.drop at_.val).take pre.val with hAdef
  set SB := (o.val.drop ((recordRows MI s1)[d.val]'hil).data.val).take
    ((recordRows MI s1)[d.val]'hil).data_len.val with hBdef
  have hP : st3.val.take i''.val = st1.val.take rp1.staged.val ++ (SA ++ SB) := by
    rw [hP3, hP2, List.append_assoc]
  set m' : Dns.Name := m.take (m.length - y.name.length) ++ t with hm'
  have hm'flat : m'.flat = wireOf (SA ++ SB) := by
    rw [hm', flat_append, wireOf_append, P.prefix_wire, P.target_wire]
  have hm'len : m'.flat.length = tt.val := by
    have := P.prefix_len; have := P.target_len
    rw [hm', flat_append, List.length_append]; omega
  have hm'v : m'.Valid := by
    refine valid_append (fun l hl => hmv.1 l (List.mem_of_mem_take hl)) htv.1 (by rw [← hm', hm'len]; exact hi3le)
  have hatm : Dns.Wire.At (wireOf (st3.val.take i''.val)) rp1.staged.val m'.flat := by
    rw [hP, hm'flat]
    have := at_mid (st1.val.take rp1.staged.val) (SA ++ SB) []
    rwa [List.append_nil, hP1l] at this
  have hp13 : st1.val.take rp1.staged.val <+: st3.val.take i''.val := by rw [hP]; exact List.prefix_append _ _
  let x : Dns.RR := {
    «name» := m,
    type := fin16 responder.store.CNAME,
    rclass := fin16 ((recordRows MI s1)[d.val]'hil).«class»,
    ttlRaw := fin32 ((recordRows MI s1)[d.val]'hil).ttl,
    rdata := .cname m' }
  have hx : ∀ st : Slice U8, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t3 = ok st →
      RowFlat (st.val.take i''.val) rec x := by
    intro st h'
    rw [hst3, ok.injEq] at h'; subst h'
    exact {
      not_opt := by rw [built.kind, DnsResponderStore.CNAME_val]; decide
      type_eq := by rw [built.kind]; rfl
      class_eq := by rw [built.class_]; rfl
      ttl_eq := by rw [built.ttl]; rfl
      name_end := by
        show rec.name.wire.end.val = rec.name.wire.start.val + m.flat.length
        rw [built.name_end, built.name_start, nameEnd, hml]
      name_at := by
        show Dns.Wire.At _ rec.name.wire.start.val m.flat
        rw [built.name_start]; exact at_prefix hp13 (hn1 st1 P.view)
      data_end := by
        show rec.data.end.val = rec.data.start.val + m'.flat.length
        rw [built.data_end, built.data_start, dataEnd, hm'len, newLen]; omega
      data_at := by
        show Dns.Wire.At _ rec.data.start.val (Dns.flatRData (.cname m'))
        rw [built.data_start]; exact hatm
      data_le := by
        show rec.data.end.val ≤ (st3.val.take i''.val).length
        rw [built.data_end, hP, List.length_append, hP1l, ← wireOf_length (SA ++ SB), ← hm'flat, hm'len,
          dataEnd, newLen]
        omega
      name_valid := hmv
      rdata_fits := by
        show Dns.Wire.RData.Fits (Dns.rdataFormat (fin16 responder.store.CNAME).val _) (.cname m')
        rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val, rdataFormat_cname]; exact hm'v
    }
  obtain ⟨L3, hR3⟩ := I3.rows
  have hb3 := hR3.built; have hf3 := hR3.allFrom
  have hpb := push_built MI hlaw _ _ L3 .Answer _ x hb3 hR3.isOpen hx push
  have hm4 := push_moves MI hlaw _ _ .Answer _ 0 (Nat.zero_le _) push
  obtain ⟨g4, d4⟩ := keeps_good MI hm4.keeps I3.good
  have hyh := held_of_row MI s1 _ hil hrow.rr
  have hfx : FromZones held x := by
    rw [I1.data] at hyh
    refine Or.inr (Or.inr ⟨y, hyh, hy39, ?_, ?_, ?_, m', t, rfl, hm'v, hyt, _, List.map_append.symm⟩)
    · show (fin16 responder.store.CNAME).val = 5
      rw [fin16_val, CNAME_val]
    · show fin16 _ = y.rclass; rw [hycl]
    · show fin32 _ = y.ttlRaw; rw [hytt]
  have hs4 : s'.arenas.stage = t3 := by
    obtain ⟨_, rows3, hba3⟩ := hb3
    cases push_spec MI hlaw _ _ .Answer _ rows3 hba3.sections_ref push <;> rfl
  have hxe : x = synthCname m y t := by
    unfold synthCname; rw [hycl, hytt]
  have headSame : SameHead rp1 rp' := ⟨hpb.rcode, hpb.aa, hpb.blocked⟩
  have queryType : rp'.qtype = rp1.qtype := hm4.qtype.trans (hm3.qtype.trans hm2.qtype)
  cases r0 with
  | Err u => exact fun _ h => (by cases h)
  | Ok u =>
  cases u
  have answerInv : AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp' := by
    rw [← hxe]
    have han : (L3.add .Answer x).an = A1 ++ [x] := by
      rw [show (L3.add .Answer x).an = L3.an ++ [x] from rfl, hR3.an]
    exact AInv.ofRows g4 (by rw [d4, I3.data])
      { built := hpb.built_ok rfl, allFrom := allFrom_add hf3 hfx (by simp [rank]),
        isOpen := open_add _ hR3.isOpen, an := han }
  intro step made
  refine { head := headSame, name_le := hle, valid := hm'v, inv := answerInv, done := fun is => ?_, next := fun a l is => ?_ }
  · subst is
    exact queryType ▸ dnameStep_done made
  · subst is
    have htype := dnameStep_next_type made
    rw [queryType] at htype
    obtain ⟨rfl, rfl⟩ := dnameStep_next made
    refine ⟨hm'len.symm, fun st h' => ?_, htype⟩
    rw [hs4, hst3, ok.injEq] at h'; subst h'
    rw [hpb.staged]; exact hatm

theorem dname_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (m : Dns.Name) (hmv : m.Valid) (hml : len.val = m.flat.length) (hm : StagedName MI s rp at_ m) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR) (t : Dns.Name),
      DnameAInvAt MI config held A s rp d m r s' rp' hil y t := by
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) d hd
  obtain ⟨t, hyt, htv, hy39⟩ := dname_target hrow hI.good.sizes.octets (hdk hil)
  suffices hbody :
      (r = .Ok .Done → ∃ A1, DnameDone MI config held A rp m s' rp' y t A1) ∧
      (∀ a l, r = .Ok (.Next a l) → ∃ A1, DnameNext MI config held A rp m s' rp' y t a l A1) by
    exact ⟨hil, y, t, {
      rr_eq := hrow.rr, rdata_eq := hyt, target_valid := htv, type_dname := hy39,
      on_done := hbody.1, on_next := hbody.2 }⟩
  match (DnsEffect.Responder.Resolve.dname_effect MI s rp d at_ len r s' rp').mp h with
  | .onceFull .. => exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  | .long (reply1 := rp1) (row := row) (pre := pre) (t := tt) (once := once) (shape := shape)
      (newLen := newLen) (tooLong := tooLong) .. =>
    obtain ⟨hsh1, hm1, hadd1⟩ := add_once_ainv MI hlaw hI d hd once
    obtain ⟨hil', y', hy', hcase⟩ := hadd1 rfl
    rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
    obtain ⟨A1, hA1, I1⟩ : ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
        AInv MI config held .Answer A1 s' rp1 := by
      rcases hcase with ⟨I1, hc⟩ | I1
      · exact ⟨A, Or.inl ⟨rfl, hc⟩, I1⟩
      · exact ⟨A ++ [y], Or.inr rfl, I1⟩
    obtain ⟨hrowe, st1, o, P⟩ := dname_prefix MI hlaw hI.good hm1.keeps hil hrow hyt hmv
      (StagedName.moves MI hlaw hm hm1) shape
    subst hrowe
    have hlen : (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length = tt.val := by
      have := P.prefix_len; have := P.target_len
      rw [flat_append, List.length_append]; omega
    refine ⟨fun _ => ⟨A1,
      { answer := hA1,
        out := Or.inl
          { inv := I1.head _ _ _, rcode := rfl, aa := hsh1.2.1, blocked := hsh1.2.2, name_le := P.name_le,
            too_long := ?_ } }⟩,
      fun a l h => (by cases h)⟩
    rw [hlen]; rw [DnsEffect.Responder.Names.NAME_MAX_val] at tooLong; exact tooLong
  | .short (s1 := s1) (reply1 := rp1) (row := row) (pre := pre) (t := tt) (once := once) (shape := shape)
      (newLen := newLen) (fits := fits) (tail := tail) .. =>
  obtain ⟨hsh1, hm1, hadd1⟩ := add_once_ainv MI hlaw hI d hd once
  obtain ⟨hil', y', hy', hcase⟩ := hadd1 rfl
  rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
  obtain ⟨A1, hA1, I1⟩ : ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
      AInv MI config held .Answer A1 s1 rp1 := by
    rcases hcase with ⟨I1, hc⟩ | I1
    · exact ⟨A, Or.inl ⟨rfl, hc⟩, I1⟩
    · exact ⟨A ++ [y], Or.inr rfl, I1⟩
  have hn1 := StagedName.moves MI hlaw hm hm1
  obtain ⟨_, _, rfl, -⟩ := hm1.keeps
  have made := dname_tail MI hlaw I1 hil hrow hyt htv hy39 hmv hml hn1 shape newLen fits tail
  refine ⟨fun is => ⟨A1, hA1, .inr ?_⟩, fun a l is => ⟨A1, ?_⟩⟩
  · have made := made _ is
    exact { made with kind := hm1.qtype ▸ made.done rfl, head := hsh1.trans made.head }
  · have made := made _ is
    obtain ⟨len, staged, not_cname, not_any⟩ := made.next a l rfl
    exact { made with answer := hA1, head := hsh1.trans made.head, len, staged, not_cname := hm1.qtype ▸ not_cname, not_any := hm1.qtype ▸ not_any }

/-! ## `followed`: a CNAME loop -/

/-- `followed` at the name `m`: true exactly when a CNAME in the answer
section is owned by `m` (RFC 1034 3.6.2: the name was followed before). -/
theorem followed_spec (_hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (at_ : Usize) (m : Dns.Name) (hmv : m.Valid)
    (hm : StagedName MI s rp at_ m) {b : Bool}
    (h : responder.resolve.Server.followed MI s rp at_ = ok b) :
    b = true ↔ ∃ x ∈ A, x.type.val = Dns.RRType.cname ∧ Dns.Name.Equiv x.name m := by
  obtain ⟨L, hR⟩ := hI.rows; have hb := hR.built
  obtain ⟨st, rows, hba⟩ := hb
  have hst := hba.stage_ref
  have hA := hba.answers_len
  cases (DnsEffect.Responder.Resolve.followed_effect MI s rp at_ b).mp h with
  | @mk st' b view walk =>
  rw [hst, ok.injEq] at view; subst view
  obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
  have hal : ∀ n, n < rp.answers.val → n < L.an.length := by intro n hn; rw [hA]; exact hn
  have hrow : ∀ n (hn : n < rp.answers.val), ∃ hr : n < rows.val.length,
      RowFlat (st.val.take rp.staged.val) (rows.val[n]'hr) (L.an[n]'(hal n hn)) := by
    intro n hn
    have hr : n < rows.val.length := by
      have := hba.sections_fit; have := optN_le rp; simp [Slice.length] at *; omega
    have hsl : n < (rows.val.slice 0 rp.answers.val).length := by
      rw [List.slice_length]; simp [] at hr ⊢; omega
    refine ⟨hr, ?_⟩
    have := forall₂_getElem hba.answers_flat n hsl (hal n hn)
    have e : (rows.val.slice 0 rp.answers.val)[n]'hsl = rows.val[n]'hr := by simp [List.slice]
    rwa [e] at this
  -- the walk from row `n`: true exactly at a CNAME owned by `m` from `n` on
  have key : ∀ {n : Usize} {v : Bool}, DnsEffect.Responder.Resolve.Followed.Walk MI s rp at_ st n v →
      (v = true ↔ ∃ j, n.val ≤ j ∧ ∃ hj : j < rp.answers.val, (L.an[j]'(hal j hj)).type.val = Dns.RRType.cname ∧
        Dns.Name.Equiv (L.an[j]'(hal j hj)).name m) := by
    intro n v w
    induction w with
    | done past =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj1 hj2; omega
    | @other n n1 r v lt read notCname step rest ih =>
      obtain ⟨hr, hrf⟩ := hrow n.val lt
      rw [row_spec MI s rows hba.sections_ref n hr, ok.injEq] at read; subst read
      rw [ih]
      constructor
      · rintro ⟨j, hj1, hj, hjc⟩; exact ⟨j, by omega, hj, hjc⟩
      · rintro ⟨j, hj1, hj, ht, he⟩
        by_cases hje : j = n.val
        · subst hje
          apply absurd ht
          rw [hrf.type_eq]
          intro h5; apply notCname
          have : (rows.val[n.val]'hr).kind.val = responder.store.CNAME.val := by
            rw [DnsEffect.Responder.Store.CNAME_val]; exact h5
          scalar_tac
        · exact ⟨j, by omega, hj, ht, he⟩
    | @elsewhere n n1 r v lt read isCname owner step rest ih =>
      obtain ⟨hr, hrf⟩ := hrow n.val lt
      rw [row_spec MI s rows hba.sections_ref n hr, ok.injEq] at read; subst read
      obtain ⟨rest1, hrest1⟩ := drop_of_at hrf.name_at
      obtain ⟨c', hc', hcv⟩ := DnsEngineNames.zones_same_name_rfc st st _ at_ _ m _ _ hrf.name_valid hmv hrest1 hrest
      rw [hc', ok.injEq] at owner; subst owner
      rw [ih]
      constructor
      · rintro ⟨j, hj1, hj, hjc⟩; exact ⟨j, by omega, hj, hjc⟩
      · rintro ⟨j, hj1, hj, ht, he⟩
        by_cases hje : j = n.val
        · subst hje; exact absurd (hcv.mpr he) Bool.false_ne_true
        · exact ⟨j, by omega, hj, ht, he⟩
    | @found n r lt read isCname owner =>
      obtain ⟨hr, hrf⟩ := hrow n.val lt
      rw [row_spec MI s rows hba.sections_ref n hr, ok.injEq] at read; subst read
      obtain ⟨rest1, hrest1⟩ := drop_of_at hrf.name_at
      obtain ⟨c', hc', hcv⟩ := DnsEngineNames.zones_same_name_rfc st st _ at_ _ m _ _ hrf.name_valid hmv hrest1 hrest
      rw [hc', ok.injEq] at owner; subst owner
      refine ⟨fun _ => ⟨n.val, le_rfl, lt, ?_, hcv.mp rfl⟩, fun _ => rfl⟩
      rw [hrf.type_eq, isCname, DnsEffect.Responder.Store.CNAME_val]; rfl
  rw [key walk, ← hR.an]
  constructor
  · rintro ⟨j, -, hj, ht, he⟩; exact ⟨_, List.getElem_mem _, ht, he⟩
  · rintro ⟨x, hx, ht, he⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, by simp, by rw [← hA]; exact hj, ht, he⟩

end DnsResponderLookupExact

