import DnsEngine.Lemmas.Responder.Lookup.Referral.Outside
import DnsEngine.Lemmas.Responder.Lookup.Exact.SameData
import DnsEngine.Effect.Responder.Resolve.Target

/-! # The rows of a referral

RFC 1034 4.3.2 step 3b: "Copy the NS RRs for the subzone into the authority
section of the reply. Put whatever addresses are available into the
additional section, using glue RRs if the addresses are not available from
authoritative data or the cache". `referral_ref` states what
`Server::referral` leaves, read through the effect lemmas of `referral`,
`addresses` and `addresses_of` (their walks over the zone rows and over the
authority rows). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderLookupReferral
variable {M Z R B O S X : Type}

section Rows

open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

/-- What the referral's passes keep: the store invariant, the RRs held, the
record rows `rows` and octets `o` as they were, and the reply's rows standing
for `L`, all from the RRs held. -/
structure RState (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (rows : List responder.RecordRow) (o : Dns.Bytes) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (L : Secs) : Prop where
  good : StoreGood MI config s
  data : (dataOf MI s).held = held
  rows : recordRows MI s = rows
  oct : octetsOf MI s = o
  built : Built MI s rp L
  allFrom : AllFrom held L

theorem RState.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {rows : List responder.RecordRow} {o : Dns.Bytes} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (h : RState MI config held rows o s rp L) (c : U16) (a b : Bool) :
    RState MI config held rows o s { rp with rcode := c, aa := a, blocked := b } L :=
  {
    good := h.good,
    data := h.data,
    rows := h.rows,
    oct := h.oct,
    built := h.built.withHead rfl rfl rfl rfl rfl rfl,
    allFrom := h.allFrom }

/-- `add` of zone row `i` with its own owner: the row's RR at the end of
`part`. -/
theorem add_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs}
    (hS : RState MI config held rows o s rp L) (part : responder.resolve.Part) (hopen : L.Open part)
    (i : Usize) (hi : i.val < s.records_len.val) (addr : AddrRow MI s part i)
    {r : core.result.Result Usize responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp part i .Own = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧ SameHead rp rp' ∧ ∀ d, r = .Ok d →
      ∃ (hil : i.val < rows.length) (y : Dns.RR), rrOf o (rows[i.val]'hil) = some y ∧
        RState MI config held rows o s' rp' (L.add part y) := by
  have hg := hS.good; have hd := hS.data; have hr := hS.rows
  have ho := hS.oct; have hb := hS.built; have hf := hS.allFrom
  subst hr ho
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp part i .Own rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  obtain ⟨erows, eoct, -, -⟩ := DnsResponderLookupExact.keeps_rows MI hmv.keeps
  have hAB23 := add_built MI hlaw hg rp L part i .Own [] hi hb hopen (fun a l h => by cases h) h
  have e1 := hAB23.rcode; have e2 := hAB23.aa; have e3 := hAB23.blocked; have hadd := hAB23.on_ok
  refine ⟨hmv, ⟨e1, e2, e3⟩, fun d hdd => ?_⟩
  obtain ⟨hil, y, hAA24⟩ := hadd d hdd; have hy := hAA24.rr
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  exact ⟨hil, y, hy, {
      good := hg',
      data := (by rw [hd', hd]),
      rows := erows,
      oct := eoct,
      built := hAA24.built,
      allFrom := allFrom_add hf (Or.inl ⟨y, hyh, rfl⟩) (addrRow_type addr hil hy y.name) }⟩

/-- `L'` is `L` with RRs meeting `P` added to the glue (`part` Glue) or to
the other addresses (`part` Extra), nothing else changed. -/
structure Grows (part : responder.resolve.Part) (P : Dns.RR → Prop) (L L' : Secs) : Prop where
  an : L'.an = L.an
  ns : L'.ns = L.ns
  gl : ∀ y ∈ L'.gl, y ∈ L.gl ∨ (part = .Glue ∧ P y)
  ex : ∀ y ∈ L'.ex, y ∈ L.ex ∨ (part = .Extra ∧ P y)

theorem Grows.refl (part : responder.resolve.Part) (P : Dns.RR → Prop) (L : Secs) : Grows part P L L :=
  { an := rfl, ns := rfl, gl := fun _ h => Or.inl h, ex := fun _ h => Or.inl h }

theorem Grows.trans {part : responder.resolve.Part} {P : Dns.RR → Prop} {L L1 L2 : Secs}
    (h1 : Grows part P L L1) (h2 : Grows part P L1 L2) : Grows part P L L2 := by
  refine { an := h2.an.trans h1.an, ns := h2.ns.trans h1.ns, gl := fun y hy => ?_, ex := fun y hy => ?_ }
  · rcases h2.gl y hy with h | h
    · exact h1.gl y h
    · exact Or.inr h
  · rcases h2.ex y hy with h | h
    · exact h1.ex y h
    · exact Or.inr h

theorem Grows.mono {part : responder.resolve.Part} {P Q : Dns.RR → Prop} {L L' : Secs}
    (h : Grows part P L L') (hPQ : ∀ y, P y → Q y) : Grows part Q L L' := by
  refine { an := h.an, ns := h.ns, gl := fun y hy => ?_, ex := fun y hy => ?_ }
  · rcases h.gl y hy with h | ⟨hp, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp, hPQ y h⟩
  · rcases h.ex y hy with h | ⟨hp, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp, hPQ y h⟩

theorem grows_add {part : responder.resolve.Part} (hpart : part = .Glue ∨ part = .Extra) {P : Dns.RR → Prop}
    (L : Secs) {y : Dns.RR} (hy : P y) : Grows part P L (L.add part y) := by
  rcases hpart with rfl | rfl
  · refine { an := rfl, ns := rfl, gl := fun x hx => ?_, ex := fun x hx => Or.inl hx }
    simp only [Secs.add, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, hy⟩
  · refine { an := rfl, ns := rfl, gl := fun x hx => Or.inl hx, ex := fun x hx => ?_ }
    simp only [Secs.add, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, hy⟩

/-- An address RR for the name `tn`: A, or AAAA when `six`, of class `cls`,
owned by `tn`. -/
def AddrOf (six : Bool) (cls : U16) (tn : Dns.Name) (y : Dns.RR) : Prop :=
  (y.type.val = Dns.RRType.a ∨ (six = true ∧ y.type.val = Dns.RRType.aaaa)) ∧ y.rclass.val = cls.val ∧
    Dns.Name.Equiv y.name tn

/-- RFC 1034 4.3.2 step 3b, RFC 3596 3: a zone row the walk of
`addresses_of` takes for the name `tn` staged at `t` is an A (or, with
`six`, AAAA) RR of class `cls` owned by `tn`. -/
theorem addrOf_of_at (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {t : Usize} {tn : Dns.Name} (htv : tn.Valid)
    (hm : DnsResponderLookupExact.StagedName MI s rp t tn) {six : Bool} {cls : U16} {i : Usize}
    {row : responder.RecordRow} (at_ : DnsEffect.Responder.Resolve.AddressesOf.At MI s t six cls i row true)
    (hil : i.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y) : AddrOf six cls tn y := by
  obtain ⟨hil0, y0, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i at_.lt
  have e : row = (recordRows MI s)[i.val]'hil0 := DnsEffect.Lib.ok_inj (at_.read.symm.trans hrec)
  subst e
  have hyy : y = y0 := Option.some.inj (hy.symm.trans hrow.rr)
  subst hyy
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨st, hst⟩ := at_.view
  obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
  obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ t y.name tn _ _ hrow.owner.1 htv
    (drop_of_nameAt oc hov hrow.owner) hrest
  have hct : c = true := DnsEffect.Lib.ok_inj (hcb.symm.trans (at_.owner hoc hst))
  have hc := at_.isWanted
  simp only [DnsEffect.Responder.Resolve.wantedB, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hty, hcl, -⟩ := rrOf_fields hrow.rr
  refine ⟨?_, ?_, hcv.mp hct⟩
  · rw [hty, fin16_val]
    rcases hc.1 with hk | ⟨h6, hk⟩
    · left; rw [hk, DnsEffect.Responder.Store.A_val]; rfl
    · right; exact ⟨h6, by rw [hk, DnsEffect.Responder.Store.AAAA_val]; rfl⟩
  · rw [hcl, fin16_val, hc.2]

/-- The walk of `addresses_of` for the name `tn` staged at `t` (RFC 1034
4.3.2 step 3b, RFC 3596 3): every RR it adds, to `part`, is an A (or, with
`six`, AAAA) RR held for `tn` in class `cls`; nothing else changes. -/
theorem addresses_of_walk_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    {t first stop : Usize} {tn : Dns.Name} (htv : tn.Valid) {six : Bool} {cls : U16} {part : responder.resolve.Part}
    (hpart : part = .Glue ∨ part = .Extra) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {i : Usize} {r : core.result.Result Unit responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part first stop s rp i r s' rp') :
    ∀ L, RState MI config held rows o s rp L → L.Open part →
      DnsResponderLookupExact.StagedName MI s rp t tn →
      SameHead rp rp' ∧ (r = .Ok () → ∃ L', RState MI config held rows o s' rp' L' ∧ L'.Open part ∧
        Grows part (AddrOf six cls tn) L L') := by
  induction w with
  | done past => intro L hS ho hm; exact ⟨SameHead.refl _, fun _ => ⟨L, hS, ho, Grows.refl _ _ _⟩⟩
  | pass at_ step rest ih => exact ih
  | present at_ answered there inReply step rest ih => exact ih
  | added at_ answered there add step rest ih =>
    intro L hS ho hm
    have addr := addrRow_of_test MI hlaw hS.good part _ at_.lt at_.read at_.isWanted
    obtain ⟨hm1, e1, hadd⟩ := add_ref MI hlaw hS part ho _ at_.lt addr add
    obtain ⟨hil, y, hy, S1⟩ := hadd _ rfl
    have hr := hS.rows; have hoc := hS.oct
    subst hr hoc
    have hP := addrOf_of_at MI hlaw hS.good htv hm at_ hil hy
    obtain ⟨hs, hr⟩ := ih (L.add part y) S1 (open_add _ ho)
      (DnsResponderLookupExact.StagedName.moves MI hlaw hm hm1)
    refine ⟨e1.trans hs, fun hok => ?_⟩
    obtain ⟨L', S', ho', hg'⟩ := hr hok
    exact ⟨L', S', ho', (grows_add hpart L hP).trans hg'⟩
  | full at_ answered there add =>
    intro L hS ho hm
    have addr := addrRow_of_test MI hlaw hS.good part _ at_.lt at_.read at_.isWanted
    obtain ⟨-, e1, -⟩ := add_ref MI hlaw hS part ho _ at_.lt addr add
    exact ⟨e1, fun h => by cases h⟩

theorem getElem_idx {α : Type} (l : List α) {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

theorem slice_getElem {α : Type} (l : List α) (a b j : Nat) (hj : j < (l.slice a b).length) :
    ∃ h : a + j < l.length, (l.slice a b)[j]'hj = l[a + j]'h := by
  have hj' := hj
  simp only [List.slice, List.length_take, List.length_drop] at hj'
  refine ⟨by omega, ?_⟩
  simp [List.slice]

/-- An NS RR's RDATA is a valid name (RFC 1035 3.3.11). -/
theorem ns_rdata {x : Dns.RR} (h2 : x.type.val = Dns.RRType.ns)
    (hf : Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata) :
    ∃ t : Dns.Name, x.rdata = .ns t ∧ t.Valid := by
  have hfmt : Dns.rdataFormat x.type.val x.rclass.val = .ns := by
    rw [h2]; unfold Dns.rdataFormat; simp [Dns.RRType.a, Dns.RRType.ns]
  rw [hfmt] at hf
  cases hr : x.rdata
  case ns t => rw [hr] at hf; exact ⟨t, rfl, hf⟩
  case fields f ns tl =>
    rw [hr] at hf
    obtain ⟨-, hl, -⟩ := hf
    simp [Dns.Wire.ExtLayout] at hl
  all_goals (rw [hr] at hf; simp only [Dns.Wire.RData.Fits] at hf)

/-- Row `n` of the authority section of a reply whose rows stand for answer
RRs `A` and authority RRs `N`: the RR `x` of `N` it stands for. -/
theorem auth_row {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} {st : Slice U8} {rws : Slice fictionet_proto_dns.dns_message.Record}
    (hb : BuiltAt MI s rp L st rws) {A N : List Dns.RR} (hLA : L.an = A) (hLN : L.ns = N) {n : Usize}
    (hA : A.length ≤ n.val) (hn : n.val < A.length + N.length) :
    ∃ (hnl : n.val < rws.val.length) (x : Dns.RR), x ∈ N ∧
      RowFlat (st.val.take rp.staged.val) (rws.val[n.val]'hnl) x := by
  have hA' := hb.answers_len; have hN' := hb.authorities_len; have hcnt := hb.sections_fit
  have fN := hb.authorities_flat
  rw [hLA] at hA'; rw [hLN] at hN' fN
  have hnl : n.val < rws.val.length := by have := optN_le rp; simp only [Slice.length] at hcnt; omega
  have hjN : n.val - A.length < N.length := by omega
  have hjS : n.val - A.length < (rws.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)).length := by
    rw [fN.length_eq]; exact hjN
  have hfx := DnsResponderLookupExact.forall₂_getElem fN (n.val - A.length) hjS hjN
  obtain ⟨hidx, hsl⟩ := slice_getElem rws.val _ _ _ hjS
  have hix : rp.answers.val + (n.val - A.length) = n.val := by omega
  rw [hsl, getElem_idx _ _ hnl hix] at hfx
  exact ⟨hnl, _, List.getElem_mem hjN, hfx⟩

/-- A row standing for an NS RR is of kind NS. -/
theorem kind_of_flat {b : List Std.U8} {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR}
    (h : RowFlat b r x) (hx : x.type.val = Dns.RRType.ns) : r.kind = responder.store.NS :=
  UScalar.eq_of_val_eq (by rw [← h.type_eq, hx, DnsEffect.Responder.Store.NS_val]; rfl)

/-- A name in the staged octets the stage holds is a `StagedName`. -/
theorem stagedName_of (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {a : Usize} {m : Dns.Name}
    (h : Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat) :
    DnsResponderLookupExact.StagedName MI s rp a m := by
  intro st2 hst2; rw [hst, ok.injEq] at hst2; subst hst2; exact h

/-- The NS RR `ns` of `N`, in `y`'s class, whose target `t` owns `y`; for the
glue pass `t` is at or below `ns`'s owner, for the other pass it is not. -/
structure RefNs (pick : responder.resolve.Pick) (N : List Dns.RR) (y ns : Dns.RR) (t : Dns.Name) : Prop where
  mem : ns ∈ N
  nsType : ns.type.val = Dns.RRType.ns
  sameClass : ns.rclass = y.rclass
  target : ns.rdata = .ns t
  owned : Dns.Name.Equiv y.name t
  glue : pick = .Glue → Dns.Name.AtOrBelow t ns.name
  notGlue : pick = .NotGlue → ¬ Dns.Name.AtOrBelow t ns.name

/-- An address RR a referral's pass `pick` takes for the authority RRs `N`
(RFC 1034 4.3.2 step 3b, RFC 9471 3.1): A or AAAA, owned by the target of an
NS RR of `N` in its class; for the glue pass that target is at or below the
NS RR's owner, for the other pass it is not (`RefNs`). -/
structure RefAddr (pick : responder.resolve.Pick) (N : List Dns.RR) (y : Dns.RR) : Prop where
  addr : y.type.val = Dns.RRType.a ∨ y.type.val = Dns.RRType.aaaa
  ns : ∃ ns t, RefNs pick N y ns t

/-- `RefAddr` from its parts, each named. -/
theorem refAddr_of {pick : responder.resolve.Pick} {N : List Dns.RR} {y ns : Dns.RR} {t : Dns.Name}
    (addr : y.type.val = Dns.RRType.a ∨ y.type.val = Dns.RRType.aaaa) (mem : ns ∈ N)
    (nsType : ns.type.val = Dns.RRType.ns) (sameClass : ns.rclass = y.rclass) (target : ns.rdata = .ns t)
    (owned : Dns.Name.Equiv y.name t) (glue : pick = .Glue → Dns.Name.AtOrBelow t ns.name)
    (notGlue : pick = .NotGlue → ¬ Dns.Name.AtOrBelow t ns.name) : RefAddr pick N y :=
  { addr := addr,
    ns := ⟨ns, t,
      { mem := mem, nsType := nsType, sameClass := sameClass, target := target, owned := owned,
        glue := glue, notGlue := notGlue }⟩ }

/-- The walk of `addresses` over the authority RRs `N` of a referral, for
the glue pass or the other one: every RR it adds is one `RefAddr`
describes. -/
theorem addresses_walk_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    (A N : List Dns.RR) (hNS : ∀ x ∈ N, x.type.val = Dns.RRType.ns) {start upto : Usize}
    (hup : upto.val = A.length + N.length) {pick : responder.resolve.Pick}
    (hpick : pick = .Glue ∨ pick = .NotGlue) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {n : Usize} {r : core.result.Result Unit responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Addresses.Walk MI start upto pick s rp n r s' rp') :
    ∀ L, A.length ≤ n.val → RState MI config held rows o s rp L → L.Open (pickPart pick) → L.an = A →
      L.ns = N →
      SameHead rp rp' ∧ (r = .Ok () → ∃ L', RState MI config held rows o s' rp' L' ∧
        L'.Open (pickPart pick) ∧ Grows (pickPart pick) (RefAddr pick N) L L') := by
  have hgp : DnsEffect.Responder.Resolve.partOf (DnsEffect.Responder.Resolve.glueOf pick) = pickPart pick := by
    rcases hpick with rfl | rfl <;> rfl
  have hpart : pickPart pick = .Glue ∨ pickPart pick = .Extra := by
    rcases hpick with rfl | rfl <;> simp [pickPart]
  induction w with
  | done past => intro L hA0 hS ho hLA hLN; exact ⟨SameHead.refl _, fun _ => ⟨L, hS, ho, Grows.refl _ _ _⟩⟩
  | noTarget at_ step rest ih =>
    intro L hA0 hS ho hLA hLN
    obtain ⟨st, rws, hb⟩ := hS.built
    obtain ⟨hnl, x, hxN, hfx⟩ := auth_row hb hLA hLN hA0 (by have := at_.lt; omega)
    have e := DnsEffect.Lib.ok_inj (at_.read.symm.trans (DnsResponderFinish.row_spec MI _ rws hb.sections_ref _
      (by simpa [Slice.length] using hnl)))
    subst e
    have hkind := kind_of_flat hfx (hNS x hxN)
    have htg := at_.target hb.stage_ref
    rw [(DnsEffect.Responder.Resolve.target_effect _ _ _ _ _).mpr (.ns hkind)] at htg
    simp at htg
  | notTaken at_ notTaken step rest ih =>
    intro L hA0 hS ho hLA hLN
    exact ih L (by omega) hS ho hLA hLN
  | taken at_ taken fresh addrs step rest ih =>
    intro L hA0 hS ho hLA hLN
    obtain ⟨st, rws, hb⟩ := hS.built
    obtain ⟨hnl, x, hxN, hfx⟩ := auth_row hb hLA hLN hA0 (by have := at_.lt; omega)
    have e := DnsEffect.Lib.ok_inj (at_.read.symm.trans (DnsResponderFinish.row_spec MI _ rws hb.sections_ref _
      (by simpa [Slice.length] using hnl)))
    subst e
    have hx2 := hNS x hxN
    have hkind := kind_of_flat hfx hx2
    have htg := at_.target hb.stage_ref
    rw [(DnsEffect.Responder.Resolve.target_effect _ _ _ _ _).mpr (.ns hkind)] at htg
    simp only [Option.map, ok.injEq, Option.some.injEq, Prod.mk.injEq] at htg
    obtain ⟨rfl, rfl⟩ := htg
    obtain ⟨tn, hxr, htv⟩ := ns_rdata hx2 hfx.rdata_fits
    have hatd := hfx.data_at
    rw [hxr, show Dns.flatRData (.ns tn) = tn.flat from rfl] at hatd
    obtain ⟨rest1, hrest1⟩ := drop_of_at hatd
    obtain ⟨rest2, hrest2⟩ := drop_of_at hfx.name_at
    obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_below_rfc st st _ _ tn x.name rest1 rest2 htv
      hfx.name_valid hrest1 hrest2
    have hc := DnsEffect.Lib.ok_inj (hcb.symm.trans (at_.below hb.stage_ref hkind))
    subst hc
    have hT : (pick = .Glue → c = true) ∧ (pick = .NotGlue → c = false) := by
      rcases hpick with rfl | rfl <;>
        simp [DnsEffect.Responder.Resolve.takenB, hkind] at taken <;> simp [taken]
    have hm := stagedName_of MI hb.stage_ref hatd
    obtain ⟨hs1, hI1⟩ := addresses_of_walk_ref MI hlaw htv (by rw [hgp]; exact hpart)
      (DnsEffect.Responder.Resolve.addresses_of_walk MI _ _ _ _ _ _ _ _ _ addrs).choose_spec.choose_spec.choose_spec L hS
      (by rw [hgp]; exact ho) hm
    obtain ⟨L1, S1, ho1, hg1⟩ := hI1 rfl
    rw [hgp] at ho1 hg1
    have hg1' : Grows (pickPart pick) (RefAddr pick N) L L1 := by
      refine hg1.mono fun y hy => ?_
      have hyt := hy.1; have hyc := hy.2.1; have hye := hy.2.2
      refine refAddr_of ?_ hxN hx2 (Fin.ext (by rw [hfx.class_eq, hyc])) hxr hye
        (fun hp => hcv.mp (hT.1 hp)) (fun hp hbl => ?_)
      · rcases hyt with hyt | ⟨-, hyt⟩
        · exact Or.inl hyt
        · exact Or.inr hyt
      · have := hT.2 hp; rw [hcv.mpr hbl] at this; cases this
    obtain ⟨hs, hr⟩ := ih L1 (by omega) S1 ho1 (hg1'.an.trans hLA) (hg1'.ns.trans hLN)
    refine ⟨hs1.trans hs, fun hok => ?_⟩
    obtain ⟨L', S', ho', hg'⟩ := hr hok
    exact ⟨L', S', ho', hg1'.trans hg'⟩
  | full at_ taken fresh addrs =>
    intro L hA0 hS ho hLA hLN
    obtain ⟨st, rws, hb⟩ := hS.built
    obtain ⟨hnl, x, hxN, hfx⟩ := auth_row hb hLA hLN hA0 (by have := at_.lt; omega)
    have e := DnsEffect.Lib.ok_inj (at_.read.symm.trans (DnsResponderFinish.row_spec MI _ rws hb.sections_ref _
      (by simpa [Slice.length] using hnl)))
    subst e
    have hx2 := hNS x hxN
    have hkind := kind_of_flat hfx hx2
    have htg := at_.target hb.stage_ref
    rw [(DnsEffect.Responder.Resolve.target_effect _ _ _ _ _).mpr (.ns hkind)] at htg
    simp only [Option.map, ok.injEq, Option.some.injEq, Prod.mk.injEq] at htg
    obtain ⟨rfl, rfl⟩ := htg
    obtain ⟨tn, hxr, htv⟩ := ns_rdata hx2 hfx.rdata_fits
    have hatd := hfx.data_at
    rw [hxr, show Dns.flatRData (.ns tn) = tn.flat from rfl] at hatd
    have hm := stagedName_of MI hb.stage_ref hatd
    obtain ⟨hs1, -⟩ := addresses_of_walk_ref MI hlaw htv (by rw [hgp]; exact hpart)
      (DnsEffect.Responder.Resolve.addresses_of_walk MI _ _ _ _ _ _ _ _ _ addrs).choose_spec.choose_spec.choose_spec L hS
      (by rw [hgp]; exact ho) hm
    exact ⟨hs1, fun h => by cases h⟩

/-- An NS RR of a record row of zone `z` owned by the name `on`. -/
def NsRow (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (on : Dns.Name) (x : Dns.RR) : Prop :=
  ∃ (j : Nat) (hj : j < rows.length), (rows[j]'hj).zone = z ∧ (rows[j]'hj).kind = responder.store.NS ∧
    rrOf o (rows[j]'hj) = some x ∧ Dns.Name.Equiv x.name on

/-- `NsRow` from its parts, each named. -/
theorem nsRow_of {rows : List responder.RecordRow} {o : Dns.Bytes} {z : Usize} {on : Dns.Name} {x : Dns.RR}
    {j : Nat} (hj : j < rows.length) (zone : (rows[j]'hj).zone = z)
    (kind : (rows[j]'hj).kind = responder.store.NS) (rr : rrOf o (rows[j]'hj) = some x)
    (owned : Dns.Name.Equiv x.name on) : NsRow rows o z on x :=
  ⟨j, hj, zone, kind, rr, owned⟩

theorem nsRow_type {rows : List responder.RecordRow} {o : Dns.Bytes} {z : Usize} {on : Dns.Name} {x : Dns.RR}
    (h : NsRow rows o z on x) : x.type.val = Dns.RRType.ns := by
  obtain ⟨j, hj, hrow⟩ := h
  obtain ⟨hty, -, -⟩ := rrOf_fields hrow.2.2.1
  rw [hty, fin16_val, hrow.2.1, DnsEffect.Responder.Store.NS_val]; rfl

/-- RFC 1034 4.3.2 step 3b: the walk of `referral` puts in the authority
section the zone rows that are NS RRs of zone `z` owned by the cut's owner `on`. -/
theorem cut_iff (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {z owner : Usize} {on : Dns.Name} {lim l : Nat} (hon : NameAt (octetsOf MI s) lim owner.val l on)
    {i : Usize} {row : responder.RecordRow} {b : Bool}
    (cut : DnsEffect.Responder.Resolve.Referral.Cut MI s z owner i row b)
    (hil : i.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y) :
    b = true ↔ ((recordRows MI s)[i.val]'hil).zone = z ∧
      ((recordRows MI s)[i.val]'hil).kind = responder.store.NS ∧ Dns.Name.Equiv y.name on := by
  obtain ⟨_, y0, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i cut.lt
  obtain rfl := DnsEffect.Lib.ok_inj (cut.read.symm.trans hrec)
  obtain rfl : y = y0 := Option.some.inj (hy.symm.trans hrow.rr)
  have isNs : DnsEffect.Responder.Resolve.nsOfZone ((recordRows MI s)[i.val]'hil) z = true ↔
      ((recordRows MI s)[i.val]'hil).zone = z ∧ ((recordRows MI s)[i.val]'hil).kind = responder.store.NS := by
    simp only [DnsEffect.Responder.Resolve.nsOfZone, Bool.and_eq_true, decide_eq_true_eq]
  rw [← and_assoc, ← isNs]
  cases cut with
  | other _ _ notNs => simp only [notNs, Bool.false_eq_true, false_and]
  | ns _ _ ns octets owned =>
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    obtain rfl := DnsEffect.Lib.ok_inj (octets.symm.trans hoc)
    obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc _ _ _ owner y.name on _ _ hrow.owner.1
      hon.1 (drop_of_nameAt _ hov hrow.owner) (drop_of_nameAt _ hov hon)
    obtain rfl := DnsEffect.Lib.ok_inj (owned.symm.trans hcb)
    simp only [ns, true_and, hcv]

/-- What the walk of `referral` leaves: authority RRs `N`, which are the NS rows of
zone `z` owned by `on`, glue `G` and other addresses `E` of their targets,
after the answer RRs `A`. -/
structure RefRows (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (rows : List responder.RecordRow) (o : Dns.Bytes) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (A : List Dns.RR) (z : Usize) (on : Dns.Name) (N G E : List Dns.RR) :
    Prop where
  state : RState MI config held rows o s rp ⟨A, N, G, E⟩
  ns : ∀ x, x ∈ N ↔ NsRow rows o z on x
  glue : ∀ y ∈ G, RefAddr .Glue N y
  extra : ∀ y ∈ E, RefAddr .NotGlue N y

/-- The two address passes at the end of `referral`, over the authority RRs
`N`: the glue pass, then the other addresses. -/
theorem referral_tail_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {A N : List Dns.RR}
    (hS : RState MI config held rows o s rp ⟨A, N, [], []⟩) (hNS : ∀ x ∈ N, x.type.val = Dns.RRType.ns)
    {stop : Usize} (hstop : stop.val = rp.answers.val + rp.authorities.val)
    {r1 : core.result.Result Unit responder.resolve.Full} {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.addresses MI s rp rp.answers stop .Glue = ok (r1, s1, rp1)) :
    SameHead rp rp1 ∧ (r1 = .Ok () → ∃ G, RState MI config held rows o s1 rp1 ⟨A, N, G, []⟩ ∧
      ∀ y ∈ G, RefAddr .Glue N y) := by
  obtain ⟨_, _, hb⟩ := hS.built
  have hA := hb.answers_len; have hN := hb.authorities_len
  simp only at hA hN
  have hupv : stop.val = A.length + N.length := by omega
  obtain ⟨hs1, hI1⟩ := addresses_walk_ref MI hlaw A N hNS hupv (Or.inl rfl)
    ((DnsEffect.Responder.Resolve.addresses_effect MI _ _ _ _ _ _ _ _).mp h1) ⟨A, N, [], []⟩ (by omega) hS
    (by simp [pickPart, Secs.Open]) rfl rfl
  refine ⟨hs1, fun hok => ?_⟩
  obtain ⟨L1, S1, -, g1⟩ := hI1 hok
  have hL1 : L1 = ⟨A, N, L1.gl, []⟩ := by
    have ha := g1.an; have hn := g1.ns
    rcases L1 with ⟨an, ns, gl, ex⟩
    simp only at ha hn ⊢
    have hex : ex = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy => by
      rcases g1.ex y hy with hy | ⟨hp, -⟩
      · cases hy
      · cases hp
    rw [ha, hn, hex]
  rw [hL1] at S1
  refine ⟨L1.gl, S1, fun y hy => ?_⟩
  rcases g1.gl y hy with hy | ⟨-, hy⟩
  · cases hy
  · exact hy

/-- The walk of `referral` (RFC 1034 4.3.2 step 3b, "Copy the NS RRs for
the subzone into the authority section of the reply"): it puts NS RRs of
zone `z` owned by the cut's owner `on` into the authority section, all of
them, then runs the two address passes. -/
theorem referral_walk_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    (A : List Dns.RR) {z owner : Usize} {on : Dns.Name} {lim l : Nat} (hon : NameAt o lim owner.val l on)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Referral.Walk MI z owner s rp i r s' rp') :
    ∀ N, RState MI config held rows o s rp ⟨A, N, [], []⟩ → (∀ x ∈ N, NsRow rows o z on x) →
      (∀ j (hj : j < rows.length), j < i.val → (rows[j]'hj).zone = z → (rows[j]'hj).kind = responder.store.NS →
        ∀ x, rrOf o (rows[j]'hj) = some x → Dns.Name.Equiv x.name on → x ∈ N) →
      SameHead rp rp' ∧ (r = .Ok () → ∃ N' G E, RefRows MI config held rows o s' rp' A z on N' G E) := by
  induction w with
  | pass cut step rest ih =>
    intro N hS hN hAll
    refine ih N hS hN fun j hj lt zone kind x hx owned => ?_
    have hr := hS.rows; have ho := hS.oct
    subst hr ho
    rcases Nat.lt_succ_iff_lt_or_eq.mp (step ▸ lt) with lt | rfl
    · exact hAll j hj lt zone kind x hx owned
    · cases (cut_iff MI hlaw hS.good hon cut hj hx).mpr ⟨zone, kind, owned⟩
  | added cut add step rest ih =>
    intro N hS hN hAll
    obtain ⟨hm1, e1, hadd⟩ := add_ref MI hlaw hS .Authority (by simp [Secs.Open]) _ cut.lt
      (addrRow_low _ (by simp [rank])) add
    obtain ⟨hil, y, hy, S1⟩ := hadd _ rfl
    have hr := hS.rows; have ho := hS.oct
    subst hr ho
    obtain ⟨zone, kind, owned⟩ := (cut_iff MI hlaw hS.good hon cut hil hy).mp rfl
    obtain ⟨hs, hres⟩ := ih (N ++ [y]) S1 (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hN x hx
      · rw [List.mem_singleton] at hx; subst hx; exact nsRow_of hil zone kind hy owned)
      fun j hj lt zone kind x hx owned => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (step ▸ lt) with lt | rfl
        · exact List.mem_append_left _ (hAll j hj lt zone kind x hx owned)
        · obtain rfl := Option.some.inj (hy.symm.trans hx)
          exact List.mem_append_right _ (List.mem_singleton_self _)
    exact ⟨e1.trans hs, hres⟩
  | full cut add =>
    intro N hS hN _
    obtain ⟨-, e1, -⟩ := add_ref MI hlaw hS .Authority (by simp [Secs.Open]) _ cut.lt
      (addrRow_low _ (by simp [rank])) add
    exact ⟨e1, fun h => by cases h⟩
  | glueFull past stop_ glue =>
    intro N hS hN _
    obtain ⟨hs1, -⟩ := referral_tail_ref MI hlaw hS (fun x hx => nsRow_type (hN x hx)) stop_ glue
    exact ⟨hs1, fun h => by cases h⟩
  | tail past stop_ glue others =>
    intro N hS hN hAll
    have hNS := fun x hx => nsRow_type (hN x hx)
    obtain ⟨hs1, hI1⟩ := referral_tail_ref MI hlaw hS hNS stop_ glue
    obtain ⟨G, S1, hG⟩ := hI1 rfl
    obtain ⟨_, _, hb⟩ := hS.built
    have hA := hb.answers_len; have hN' := hb.authorities_len
    simp only at hA hN'
    obtain ⟨hs2, hI2⟩ := addresses_walk_ref MI hlaw A N hNS (by omega) (Or.inr rfl)
      ((DnsEffect.Responder.Resolve.addresses_effect MI _ _ _ _ _ _ _ _).mp others) _ (by omega) S1
      (by simp [pickPart, Secs.Open]) rfl rfl
    refine ⟨hs1.trans hs2, fun hok => ?_⟩
    obtain ⟨L2, S2, -, g2⟩ := hI2 hok
    have hL2 : L2 = ⟨A, N, L2.gl, L2.ex⟩ := by
      have ha := g2.an; have hn := g2.ns
      rcases L2 with ⟨an, ns, gl, ex⟩
      simp only at ha hn ⊢
      rw [ha, hn]
    rw [hL2] at S2
    have all : ∀ x, NsRow rows o z on x → x ∈ N := by
      rintro x ⟨j, hj, zone, kind, hx, owned⟩
      refine hAll j hj (Nat.lt_of_lt_of_le ?_ past) zone kind x hx owned
      have hr := hS.rows
      subst hr
      rwa [recordRows_length MI (hS.good.toW MI none)] at hj
    refine ⟨N, L2.gl, L2.ex, { state := S2, ns := fun x => ⟨hN x, all x⟩, glue := fun y hy => ?_, extra := fun y hy => ?_ }⟩
    · rcases g2.gl y hy with hy | ⟨hp, -⟩
      · exact hG y hy
      · cases hp
    · rcases g2.ex y hy with hy | ⟨-, hy⟩
      · cases hy
      · exact hy

/-- RFC 1034 4.3.2 step 3b: `referral` for the cut owned by NS record `cut`
of zone `z`, on a reply with answer RRs `A` and nothing after them, sets
NOERROR and, unless it runs out of room, leaves RRs `⟨A, N, G, E⟩`: `N` the NS
RRs of zone `z` owned by the cut record's owner, `G` in-domain glue for them
(RFC 9471 3.1), `E` other addresses of their targets. -/
theorem referral_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {A : List Dns.RR}
    (hS : RState MI config held rows o s rp ⟨A, [], [], []⟩) (z cut : Usize) (hcut : cut.val < s.records_len.val)
    {r s' rp'} (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (r = .Ok () → ∃ (hc : cut.val < rows.length) (yc : Dns.RR), rrOf o (rows[cut.val]'hc) = some yc ∧
        ∃ N G E, RState MI config held rows o s' rp' ⟨A, N, G, E⟩ ∧ (∀ x, x ∈ N ↔ NsRow rows o z yc.name x) ∧
          (∀ y ∈ G, RefAddr .Glue N y) ∧ (∀ y ∈ E, RefAddr .NotGlue N y)) := by
  cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
  | mk read walk =>
    have hr := hS.rows; have ho := hS.oct
    subst hr ho
    obtain ⟨hil, yc, hrec, hrow⟩ := row_view MI hlaw (hS.good.toW MI none) cut hcut
    have e := DnsEffect.Lib.ok_inj (read.symm.trans hrec)
    subst e
    obtain ⟨hsh, hres⟩ := referral_walk_ref MI hlaw A hrow.owner walk []
      (hS.head responder.write.NOERROR rp.aa rp.blocked) (fun x hx => by cases hx) (fun _ _ lt => absurd lt (by simp))
    refine ⟨hsh.1, hsh.2.1, hsh.2.2, fun hok => ?_⟩
    obtain ⟨N, G, E, hR⟩ := hres hok
    exact ⟨hil, yc, hrow.rr, N, G, E, hR.state, hR.ns, hR.glue, hR.extra⟩

end Rows

end DnsResponderLookupReferral

