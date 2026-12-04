import DnsEngine.Lemmas.Responder.Lookup.Referral.Outside
import DnsEngine.Lemmas.Responder.Lookup.Exact.SameData

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderLookupReferral
variable {M Z R B O S X : Type}

/-! ## The rows of a referral -/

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
  have _hs13 := hS; have hg := _hs13.good; have hd := _hs13.data; have hr := _hs13.rows
  have ho := _hs13.oct; have hb := _hs13.built; have hf := _hs13.allFrom
  subst hr ho
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp part i .Own rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  obtain ⟨erows, eoct, -, -⟩ := DnsResponderLookupExact.keeps_rows MI hmv.keeps
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg rp L part i .Own [] hi hb hopen (fun a l h => by cases h) h
  refine ⟨hmv, ⟨e1, e2, e3⟩, fun d hdd => ?_⟩
  obtain ⟨hil, y, hy, _hr12⟩ := hadd d hdd; obtain ⟨hb', -, -⟩ := _hr12
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  exact ⟨hil, y, hy, {
      good := hg',
      data := (by rw [hd', hd]),
      rows := erows,
      oct := eoct,
      built := hb',
      allFrom := allFrom_add hf (Or.inl ⟨y, hyh, rfl⟩) (addrRow_type addr hil hy y.name) }⟩

/-- `L'` is `L` with RRs meeting `P` added to the glue (`part` Glue) or to
the other addresses (`part` Extra), nothing else changed. -/
def Grows (part : responder.resolve.Part) (P : Dns.RR → Prop) (L L' : Secs) : Prop :=
  L'.an = L.an ∧ L'.ns = L.ns ∧ (∀ y ∈ L'.gl, y ∈ L.gl ∨ (part = .Glue ∧ P y)) ∧
    (∀ y ∈ L'.ex, y ∈ L.ex ∨ (part = .Extra ∧ P y))

theorem Grows.refl (part : responder.resolve.Part) (P : Dns.RR → Prop) (L : Secs) : Grows part P L L :=
  ⟨rfl, rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem Grows.trans {part : responder.resolve.Part} {P : Dns.RR → Prop} {L L1 L2 : Secs}
    (h1 : Grows part P L L1) (h2 : Grows part P L1 L2) : Grows part P L L2 := by
  obtain ⟨a1, n1, g1, e1⟩ := h1
  obtain ⟨a2, n2, g2, e2⟩ := h2
  refine ⟨a2.trans a1, n2.trans n1, fun y hy => ?_, fun y hy => ?_⟩
  · rcases g2 y hy with h | h
    · exact g1 y h
    · exact Or.inr h
  · rcases e2 y hy with h | h
    · exact e1 y h
    · exact Or.inr h

theorem Grows.mono {part : responder.resolve.Part} {P Q : Dns.RR → Prop} {L L' : Secs}
    (h : Grows part P L L') (hPQ : ∀ y, P y → Q y) : Grows part Q L L' := by
  obtain ⟨a, n, g, e⟩ := h
  refine ⟨a, n, fun y hy => ?_, fun y hy => ?_⟩
  · rcases g y hy with h | ⟨hp, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp, hPQ y h⟩
  · rcases e y hy with h | ⟨hp, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp, hPQ y h⟩

theorem grows_add {part : responder.resolve.Part} (hpart : part = .Glue ∨ part = .Extra) {P : Dns.RR → Prop}
    (L : Secs) {y : Dns.RR} (hy : P y) : Grows part P L (L.add part y) := by
  rcases hpart with rfl | rfl
  · refine ⟨rfl, rfl, fun x hx => ?_, fun x hx => Or.inl hx⟩
    simp only [Secs.add, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, hy⟩
  · refine ⟨rfl, rfl, fun x hx => Or.inl hx, fun x hx => ?_⟩
    simp only [Secs.add, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, hy⟩

/-- An address RR for the name `tn`: A, or AAAA when `six`, of class `cls`,
owned by `tn`. -/
def AddrOf (six : Bool) (cls : U16) (tn : Dns.Name) (y : Dns.RR) : Prop :=
  (y.type.val = Dns.RRType.a ∨ (six = true ∧ y.type.val = Dns.RRType.aaaa)) ∧ y.rclass.val = cls.val ∧
    Dns.Name.Equiv y.name tn

theorem A_val : responder.store.A.val = 1 := by unfold responder.store.A; rfl
theorem AAAA_val : responder.store.AAAA.val = 28 := by unfold responder.store.AAAA; rfl

/-- `addresses_of`'s loop for the name `tn` staged at `t` (RFC 1034 4.3.2
step 3b, RFC 3596 3): every RR it adds, to `part`, is an A (or, with `six`,
AAAA) RR held for `tn` in class `cls`; nothing else changes. -/
theorem addresses_of_loop_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    (t : Usize) (tn : Dns.Name) (htv : tn.Valid) (six : Bool) (cls : U16) (part : responder.resolve.Part)
    (hpart : part = .Glue ∨ part = .Extra) :
    ∀ k (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) (L : Secs) r s' rp',
      s.records_len.val - i.val ≤ k → RState MI config held rows o s rp L → L.Open part →
      DnsResponderLookupExact.StagedName MI s rp t tn →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → ∃ L', RState MI config held rows o s' rp' L' ∧ L'.Open part ∧
        Grows part (AddrOf six cls tn) L L') := by
  intro k
  induction k with
  | zero =>
    intro s rp i L r s' rp' hn hS ho hm h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => ⟨L, hS, ho, Grows.refl _ _ _⟩⟩
  | succ k ih =>
    intro s rp i L r s' rp' hn hS ho hm h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      have hr0 := hS.rows
      have ho0 := hS.oct
      subst hr0 ho0
      obtain ⟨hil0, y0, hrec, hrow⟩ := row_view MI hlaw (hS.good.toW MI none) i hi
      obtain ⟨row, hrow1, h⟩ := bind_eq_ok h
      rw [hrec, ok.injEq] at hrow1; subst hrow1
      split at h
      · rename_i hc
        have addr := addrRow_of_test MI hlaw hS.good part i hi hrec hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        rw [hoc, ok.injEq] at ho1; subst ho1
        obtain ⟨st, hst, h⟩ := bind_eq_ok h
        obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ t y0.name tn _ _ hrow.owner.1 htv
          (drop_of_nameAt oc hov hrow.owner) hrest
        rw [hcb, ok.injEq] at hb; subst hb
        split at h
        · rename_i hb
          have heqv := hcv.mp hb
          obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, e1, hadd⟩ := add_ref MI hlaw hS part ho i hi addr h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hil, y, hy, S1⟩ := hadd _ (branch_cont hcf)
              have hyy : y = y0 := Option.some.inj (hy.symm.trans hrow.rr)
              subst hyy
              have hP : AddrOf six cls tn y := by
                obtain ⟨hty, hcl, -⟩ := rrOf_fields hrow.rr
                refine ⟨?_, ?_, heqv⟩
                · rw [hty, fin16_val]
                  rcases hc.1 with hk | ⟨h6, hk⟩
                  · left; rw [hk, A_val]; rfl
                  · right; exact ⟨h6, by rw [hk, AAAA_val]; rfl⟩
                · rw [hcl, fin16_val, hc.2]
              obtain ⟨hs, hr⟩ := ih s1 rp1 i1 (L.add part y) r s' rp'
                (by rw [hm1.keeps.records_len]; omega) S1 (open_add _ ho)
                (DnsResponderLookupExact.StagedName.moves MI hlaw hm hm1) h
              refine ⟨e1.trans hs, fun hok => ?_⟩
              obtain ⟨L', S', ho', hg'⟩ := hr hok
              exact ⟨L', S', ho', (grows_add hpart L hP).trans hg'⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              obtain ⟨e, rfl⟩ := from_residual_err hr2
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨e1, fun h => by cases h⟩
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact ih s rp i1 L r s' rp' (by omega) hS ho hm h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp i1 L r s' rp' (by omega) hS ho hm h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp i1 L r s' rp' (by omega) hS ho hm h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => ⟨L, hS, ho, Grows.refl _ _ _⟩⟩

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ j (h1 : j < l1.length) (h2 : j < l2.length),
      R (l1[j]'h1) (l2[j]'h2)
  | _, _, .nil, j, h1, _ => absurd h1 (by simp)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hr, j + 1, h1, h2 => by
    simpa using forall₂_getElem hr j (by simpa using h1) (by simpa using h2)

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

/-- An address RR a referral's pass `pick` takes for the authority RRs `N`
(RFC 1034 4.3.2 step 3b, RFC 9471 3.1): A or AAAA, owned by the target of an
NS RR of `N` in its class; for the glue pass that target is at or below the
NS RR's owner, for the other pass it is not. -/
def RefAddr (pick : responder.resolve.Pick) (N : List Dns.RR) (y : Dns.RR) : Prop :=
  (y.type.val = Dns.RRType.a ∨ y.type.val = Dns.RRType.aaaa) ∧
  ∃ ns ∈ N, ns.type.val = Dns.RRType.ns ∧ ns.rclass = y.rclass ∧ ∃ t, ns.rdata = .ns t ∧
    Dns.Name.Equiv y.name t ∧ (pick = .Glue → Dns.Name.AtOrBelow t ns.name) ∧
    (pick = .NotGlue → ¬ Dns.Name.AtOrBelow t ns.name)

/-- `addresses_of`: what its loop adds, from the start. -/
theorem addresses_of_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs}
    (hS : RState MI config held rows o s rp L) (t : Usize) (tn : Dns.Name) (htv : tn.Valid)
    (hm : DnsResponderLookupExact.StagedName MI s rp t tn) (six : Bool) (cls : U16) (glue : Bool)
    (ho : L.Open (addrPart glue)) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → ∃ L', RState MI config held rows o s' rp' L' ∧ L'.Open (addrPart glue) ∧
      Grows (addrPart glue) (AddrOf six cls tn) L L') := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp : part = addrPart glue := by
    unfold addrPart; split at hpart <;> rename_i hg <;> simp only [ok.injEq] at hpart <;> subst hpart <;> simp [hg]
  subst hp
  exact addresses_of_loop_ref MI hlaw t tn htv six cls _ (by unfold addrPart; split <;> simp) _ s rp 0#usize L
    r s' rp' le_rfl hS ho hm h

/-- `addresses`' loop over the authority RRs `N` of a referral, for the glue
pass or the other one: every RR it adds is one `RefAddr` describes. -/
theorem addresses_loop_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    (A N : List Dns.RR) (hNS : ∀ x ∈ N, x.type.val = Dns.RRType.ns) (upto : Usize)
    (hup : upto.val = A.length + N.length) (pick : responder.resolve.Pick)
    (hpick : pick = .Glue ∨ pick = .NotGlue) :
    ∀ k (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) (L : Secs) r s' rp',
      upto.val - n.val ≤ k → A.length ≤ n.val → RState MI config held rows o s rp L →
      L.Open (pickPart pick) → L.an = A → L.ns = N →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → ∃ L', RState MI config held rows o s' rp' L' ∧
        L'.Open (pickPart pick) ∧ Grows (pickPart pick) (RefAddr pick N) L L') := by
  intro k
  induction k with
  | zero =>
    intro s rp n L r s' rp' hn hA0 hS ho hLA hLN h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by omega : upto.val ≤ n.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => ⟨L, hS, ho, Grows.refl _ _ _⟩⟩
  | succ k ih =>
    intro s rp n L r s' rp' hn hA0 hS ho hLA hLN h
    rcases L with ⟨an, ns, gl, ex⟩
    simp only at hLA hLN
    subst an ns
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    split at h
    · rename_i hlt
      have hnu : n.val < upto.val := by simpa using hlt
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨ot, hot, h⟩ := bind_eq_ok h
      -- the row is the authority RR `x` at `n`
      obtain ⟨st', rws, _hba⟩ := hS.built
      have hst' := _hba.stage_ref; have hrws := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
      have hN := _hba.authorities_len; have hcnt := _hba.sections_fit; have fN := _hba.authorities_flat
      rw [hst, ok.injEq] at hst'; subst hst'
      simp only at hA hN fN
      have hnl : n.val < rws.length := by have := optN_le rp; omega
      rw [row_spec MI s rws hrws n hnl, ok.injEq] at hr0
      subst hr0
      have hjN : n.val - A.length < N.length := by omega
      have hjS : n.val - A.length <
          (rws.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)).length := by
        rw [fN.length_eq]; exact hjN
      have hfx := forall₂_getElem fN (n.val - A.length) hjS hjN
      obtain ⟨hidx, hsl⟩ := slice_getElem rws.val _ _ _ hjS
      have hix : rp.answers.val + (n.val - A.length) = n.val := by omega
      simp only [hsl] at hfx
      have hxN : (N[n.val - A.length]'hjN) ∈ N := List.getElem_mem hjN
      generalize hx : (N[n.val - A.length]'hjN) = x at hfx hxN
      have hrow : rws.val[rp.answers.val + (n.val - A.length)]'hidx = rws.val[n.val]'(by simpa [Slice.length] using hnl) :=
        getElem_idx _ _ _ hix
      rw [hrow] at hfx
      generalize hrw : rws.val[n.val]'(by simpa [Slice.length] using hnl) = r0 at hfx h hot
      have _hs11 := hfx; have hty := _hs11.type_eq; have hcl := _hs11.class_eq
      have hatn := _hs11.name_at; have hatd := _hs11.data_at; have hxv := _hs11.name_valid
      have hfit := _hs11.rdata_fits
      have hx2 := hNS x hxN
      have hkind : r0.kind = responder.store.NS := by
        apply UScalar.eq_of_val_eq; rw [← hty, hx2, NS_val]; rfl
      obtain ⟨tn, hxr, htv⟩ := ns_rdata hx2 hfit
      rw [hxr] at hatd
      unfold responder.resolve.target at hot
      simp only [hkind, ↓reduceIte, ok.injEq] at hot
      subst hot
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨rest1, hrest1⟩ := drop_of_at hatd
      obtain ⟨rest2, hrest2⟩ := drop_of_at hatn
      obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_below_rfc st st r0.data.start r0.name.wire.start tn x.name
        rest1 rest2 htv hxv (by rw [show Dns.flatRData (.ns tn) = tn.flat from rfl] at hrest1; exact hrest1) hrest2
      rw [hcb, ok.injEq] at hb; subst hb
      obtain ⟨taken, htk, h⟩ := bind_eq_ok h
      have hT : taken = true → (pick = .Glue → c = true) ∧ (pick = .NotGlue → c = false) := by
        rcases hpick with rfl | rfl <;> simp [hkind] at htk <;> subst htk <;> simp
      split at h
      · rename_i htt
        obtain ⟨glue, hglue, h⟩ := bind_eq_ok h
        have hgp : addrPart glue = pickPart pick := by
          rcases hpick with rfl | rfl <;> simp only [ok.injEq] at hglue <;> subst hglue <;> rfl
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm : DnsResponderLookupExact.StagedName MI s rp r0.data.start tn := by
          intro st2 hst2; rw [hst, ok.injEq] at hst2; subst hst2; exact hatd
        obtain ⟨hs1, hI1⟩ := addresses_of_ref MI hlaw hS r0.data.start tn htv hm true r0.class glue
          (by rw [hgp]; exact ho) h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have := add_one_val hn1
          obtain ⟨L1, S1, ho1, hg1⟩ := hI1 (branch_cont hcf)
          rw [hgp] at ho1 hg1
          have hg1' : Grows (pickPart pick) (RefAddr pick N) ⟨A, N, gl, ex⟩ L1 := by
            refine hg1.mono fun y ⟨hyt, hyc, hye⟩ => ⟨?_, x, hxN, ⟨hx2, ?_, tn, ⟨hxr, hye, ?_, ?_⟩⟩⟩
            · rcases hyt with hyt | ⟨-, hyt⟩
              · exact Or.inl hyt
              · exact Or.inr hyt
            · exact Fin.ext (by rw [hcl, hyc])
            · intro hp; exact (hcv.mp ((hT htt).1 hp))
            · intro hp hbl; have := (hT htt).2 hp; rw [hcv.mpr hbl] at this; cases this
          obtain ⟨hs, hr⟩ := ih s1 rp1 n1 L1 r s' rp' (by omega) (by omega) S1 ho1 hg1'.1 hg1'.2.1 h
          refine ⟨hs1.trans hs, fun hok => ?_⟩
          obtain ⟨L', S', ho', hg'⟩ := hr hok
          exact ⟨L', S', ho', hg1'.trans hg'⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          obtain ⟨e, rfl⟩ := from_residual_err hr2
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hs1, fun h => by cases h⟩
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih s rp n1 _ r s' rp' (by omega) (by omega) hS ho rfl rfl h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => ⟨_, hS, ho, Grows.refl _ _ _⟩⟩

/-- The end of `referral`: the glue pass, then the other addresses, over the
authority RRs `N`. -/
theorem referral_tail_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {A N : List Dns.RR}
    (hS : RState MI config held rows o s rp ⟨A, N, [], []⟩) (hNS : ∀ x ∈ N, x.type.val = Dns.RRType.ns)
    (upto : Usize) (hup : rp.answers + rp.authorities = ok upto) {r1 s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp rp.answers upto .Glue = ok (r1, s1, rp1)) {res}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        responder.resolve.Server.addresses MI s1 rp1 rp.answers upto responder.resolve.Pick.NotGlue
      | core.ops.control_flow.ControlFlow.Break residual =>
        do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok res) :
    SameHead rp res.2.2 ∧ (res.1 = .Ok () → ∃ G E, RState MI config held rows o res.2.1 res.2.2 ⟨A, N, G, E⟩ ∧
      (∀ y ∈ G, RefAddr .Glue N y) ∧ (∀ y ∈ E, RefAddr .NotGlue N y)) := by
  obtain ⟨rr, ss, pp⟩ := res
  obtain ⟨_, _, _hba⟩ := hS.built
  have hA := _hba.answers_len; have hN := _hba.authorities_len
  simp only at hA hN
  have hupv : upto.val = A.length + N.length := by
    have := DnsResponderStore.add_val hup; omega
  obtain ⟨hs1, hI1⟩ := addresses_loop_ref MI hlaw A N hNS upto hupv .Glue (Or.inl rfl) _ s rp rp.answers
    ⟨A, N, [], []⟩ r1 s1 rp1 le_rfl (by omega) hS (by simp [pickPart, Secs.Open]) rfl rfl h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨L1, S1, -, g1⟩ := hI1 (branch_cont hcf)
    obtain ⟨hs2, hI2⟩ := addresses_loop_ref MI hlaw A N hNS upto hupv .NotGlue (Or.inr rfl) _ s1 rp1 rp.answers
      L1 rr ss pp le_rfl (by omega) S1 (by simp [pickPart, Secs.Open])
      g1.1 g1.2.1 h
    refine ⟨hs1.trans hs2, fun hok => ?_⟩
    obtain ⟨L2, S2, -, g2⟩ := hI2 hok
    obtain ⟨a2, n2, gl2, ex2⟩ := g2
    obtain ⟨a1, n1, gl1, ex1⟩ := g1
    have hL2 : L2 = ⟨A, N, L2.gl, L2.ex⟩ := by
      rcases L2 with ⟨an, ns, gl, ex⟩
      simp only at a2 n2 a1 n1 ⊢
      rw [a2, n2, a1, n1]
    rw [hL2] at S2
    refine ⟨L2.gl, L2.ex, S2, ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
    · rcases gl2 y hy with hy | ⟨hp, -⟩
      · rcases gl1 y hy with hy | ⟨-, hy⟩
        · cases hy
        · exact hy
      · cases hp
    · rcases ex2 y hy with hy | ⟨-, hy⟩
      · rcases ex1 y hy with hy | ⟨hp, -⟩
        · cases hy
        · cases hp
      · exact hy
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hs1, fun h => by cases h⟩

/-- An NS RR of a record row of zone `z` owned by the name `on`. -/
def NsRow (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (on : Dns.Name) (x : Dns.RR) : Prop :=
  ∃ (j : Nat) (hj : j < rows.length), (rows[j]'hj).zone = z ∧ (rows[j]'hj).kind = responder.store.NS ∧
    rrOf o (rows[j]'hj) = some x ∧ Dns.Name.Equiv x.name on

theorem nsRow_type {rows : List responder.RecordRow} {o : Dns.Bytes} {z : Usize} {on : Dns.Name} {x : Dns.RR}
    (h : NsRow rows o z on x) : x.type.val = Dns.RRType.ns := by
  obtain ⟨j, hj, _, _hr8⟩ := h; obtain ⟨hk, hr, -⟩ := _hr8
  obtain ⟨hty, -, -⟩ := rrOf_fields hr
  rw [hty, fin16_val, hk, NS_val]; rfl

/-- `referral`'s loop (RFC 1034 4.3.2 step 3b, "Copy the NS RRs for the
subzone into the authority section of the reply"): it puts NS RRs of zone
`z` owned by the cut's owner `on` into the authority section, then runs the
two address passes. -/
theorem referral_loop_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    (A : List Dns.RR) (z owner : Usize) (on : Dns.Name) (lim l : Nat) (hon : NameAt o lim owner.val l on) :
    ∀ k (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) (N : List Dns.RR) r s' rp',
      s.records_len.val - i.val ≤ k → RState MI config held rows o s rp ⟨A, N, [], []⟩ →
      (∀ x ∈ N, NsRow rows o z on x) →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → ∃ N' G E, RState MI config held rows o s' rp' ⟨A, N', G, E⟩ ∧
        (∀ x ∈ N', NsRow rows o z on x) ∧ (∀ y ∈ G, RefAddr .Glue N' y) ∧ (∀ y ∈ E, RefAddr .NotGlue N' y)) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (N : List Dns.RR) r s' rp',
      RState MI config held rows o s rp ⟨A, N, [], []⟩ → (∀ x ∈ N, NsRow rows o z on x) →
      (do
        let «to» ← rp.answers + rp.authorities
        let (r, self1, reply1) ←
          responder.resolve.Server.addresses MI s rp rp.answers «to» responder.resolve.Pick.Glue
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          responder.resolve.Server.addresses MI self1 reply1 rp.answers «to» responder.resolve.Pick.NotGlue
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, self1, reply1)) = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → ∃ N' G E, RState MI config held rows o s' rp' ⟨A, N', G, E⟩ ∧
        (∀ x ∈ N', NsRow rows o z on x) ∧ (∀ y ∈ G, RefAddr .Glue N' y) ∧ (∀ y ∈ E, RefAddr .NotGlue N' y)) := by
    intro s rp N r s' rp' hS hN h
    obtain ⟨upto, hupto, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨hs, hr⟩ := referral_tail_ref MI hlaw hS (fun x hx => nsRow_type (hN x hx)) upto hupto h1 h
    exact ⟨hs, fun hok => by obtain ⟨G, E, S, _hr7⟩ := hr hok; obtain ⟨hG, hE⟩ := _hr7; exact ⟨N, G, E, ⟨S, hN, hG, hE⟩⟩⟩
  intro k
  induction k with
  | zero =>
    intro s rp i N r s' rp' hn hS hN h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    exact hend s rp N r s' rp' hS hN h
  | succ k ih =>
    intro s rp i N r s' rp' hn hS hN h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      have hr := hS.rows
      have ho := hS.oct
      subst hr ho
      obtain ⟨hil0, y0, hrec, hrow⟩ := row_view MI hlaw (hS.good.toW MI none) i hi
      obtain ⟨row, hrow1, h⟩ := bind_eq_ok h
      rw [hrec, ok.injEq] at hrow1; subst hrow1
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        rw [hoc, ok.injEq] at ho1; subst ho1
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc oc _ owner y0.name on _ _ hrow.owner.1
          hon.1 (drop_of_nameAt oc hov hrow.owner) (drop_of_nameAt oc hov hon)
        rw [hcb, ok.injEq] at hb; subst hb
        split at h
        · rename_i hb
          have heqv := hcv.mp hb
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, e1, hadd⟩ := add_ref MI hlaw hS .Authority (by simp [Secs.Open]) i hi
            (addrRow_low i (by simp [rank])) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hil, y, hy, S1⟩ := hadd _ (branch_cont hcf)
            have hyy : y = y0 := Option.some.inj (hy.symm.trans hrow.rr)
            subst hyy
            obtain ⟨hs, hr⟩ := ih s1 rp1 i1 (N ++ [y]) r s' rp' (by rw [hm1.keeps.records_len]; omega) S1
              (fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · exact hN x hx
                · rw [List.mem_singleton] at hx; subst hx
                  exact ⟨i.val, hil, hc.1, ⟨hc.2, hy, heqv⟩⟩) h
            exact ⟨e1.trans hs, hr⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨e1, fun h => by cases h⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp i1 N r s' rp' (by omega) hS hN h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp i1 N r s' rp' (by omega) hS hN h
    · exact hend s rp N r s' rp' hS hN h

/-- RFC 1034 4.3.2 step 3b: `referral` for the cut owned by NS record `cut`
of zone `z`, on a reply with answer RRs `A` and nothing after them, sets
NOERROR and, unless it runs out of room, leaves RRs `⟨A, N, G, E⟩`: `N` NS
RRs of zone `z` owned by the cut record's owner, `G` in-domain glue for them
(RFC 9471 3.1), `E` other addresses of their targets. -/
theorem referral_ref (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {rows : List responder.RecordRow} {o : Dns.Bytes}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {A : List Dns.RR}
    (hS : RState MI config held rows o s rp ⟨A, [], [], []⟩) (z cut : Usize) (hcut : cut.val < s.records_len.val)
    {r s' rp'} (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (r = .Ok () → ∃ (hc : cut.val < rows.length) (yc : Dns.RR), rrOf o (rows[cut.val]'hc) = some yc ∧
        ∃ N G E, RState MI config held rows o s' rp' ⟨A, N, G, E⟩ ∧ (∀ x ∈ N, NsRow rows o z yc.name x) ∧
          (∀ y ∈ G, RefAddr .Glue N y) ∧ (∀ y ∈ E, RefAddr .NotGlue N y)) := by
  have hr := hS.rows
  have ho := hS.oct
  subst hr ho
  unfold responder.resolve.Server.referral at h
  obtain ⟨hil, yc, hrec, hrow⟩ := row_view MI hlaw (hS.good.toW MI none) cut hcut
  obtain ⟨rr, hrr, h⟩ := bind_eq_ok h
  rw [hrec, ok.injEq] at hrr; subst hrr
  obtain ⟨⟨e1, e2, e3⟩, hres⟩ := referral_loop_ref MI hlaw A z _ yc.name _ _ hrow.owner _ s
    { rp with rcode := responder.write.NOERROR } 0#usize [] r s' rp' le_rfl
    (hS.head responder.write.NOERROR rp.aa rp.blocked) (fun x hx => by cases hx) h
  exact ⟨e1, e2, e3, fun hok => ⟨hil, yc, hrow.rr, hres hok⟩⟩

/-- The referral's fields of `DnsResponderLookupDone.ContentOk` (RFC 1034
4.3.2 step 3b, RFC 2181 6.1, RFC 9471 3.1): for a reply `M` with NOERROR
whose authority section is the NS RRs `N`, all owned by `on`, none
completing the answer in its class, every NS RR is required authority, every
glue RR `referral_ref` adds is in-domain glue and no other address it adds
is. -/
theorem referral_parts {m M : Dns.Message} {N G E : List Dns.RR} {on : Dns.Name}
    (hauth : M.authority = N) (hrc : M.rcode = Dns.Rcode.noError)
    (hNS : ∀ x ∈ N, x.type.val = Dns.RRType.ns) (hown : ∀ x ∈ N, Dns.Name.Equiv x.name on)
    (hterm : ∀ x ∈ N, ¬ Dns.TerminalAnswer m M x.rclass)
    (hG : ∀ y ∈ G, RefAddr .Glue N y) (hE : ∀ y ∈ E, RefAddr .NotGlue N y) :
    (∀ r ∈ N, Dns.AuthorityRequired m M r) ∧ (∀ y ∈ G, Dns.InDomainGlue m M y) ∧
      (∀ y ∈ E, ¬ Dns.InDomainGlue m M y) := by
  have hreq : ∀ r ∈ N, Dns.AuthorityRequired m M r := by
    intro r hr
    refine Or.inr ⟨hNS r hr, hrc, hterm r hr, ?_⟩
    rintro ⟨s, hs, hst, -⟩
    rw [hauth] at hs
    rw [hNS s hs] at hst
    exact absurd hst (by decide)
  refine ⟨hreq, fun y hy => ?_, fun y hy hgl => ?_⟩
  · obtain ⟨hty, ns, hns, _hr5⟩ := hG y hy; obtain ⟨hnt, hcl, t, _hr6⟩ := _hr5
    obtain ⟨hd, he, hb, -⟩ := _hr6
    exact ⟨hty, ns, by rw [hauth]; exact hns, ⟨hreq ns hns, hnt, hcl, ⟨t, hd, he, hb rfl⟩⟩⟩
  · obtain ⟨_, ns, hns, _hr3⟩ := hE y hy; obtain ⟨_, _, t, _hr4⟩ := _hr3; obtain ⟨-, he, -, hnb⟩ := _hr4
    obtain ⟨_, ns', hns', _hr1⟩ := hgl; obtain ⟨_, _, _, _hr2⟩ := _hr1; obtain ⟨t', -, he', hb'⟩ := _hr2
    rw [hauth] at hns'
    have hnn : Dns.Name.Equiv ns'.name ns.name :=
      DnsResponderStore.eqv_trans (hown ns' hns') (DnsResponderStore.eqv_symm (hown ns hns))
    have htt : Dns.Name.Equiv t' t := DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm he') he
    exact hnb rfl (DnsResponderStore.below_congr htt hnn hb')

end Rows

/-! ## The zone a referral comes from -/

section Cut

open DnsResponderRun DnsResponderLookupFrame

/-- `ds_zone`'s loop returns `best`, or an outer zone whose cut the name is
at (`cut_of` finds a cut whose owner `at_cut` says is the name). -/
theorem ds_zone_loop_cases (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (best : Usize) (a : Usize) (stage : Slice U8) (cls : U16)
    (outer z : Usize) (fuel : Nat) (hbound : s.zones_len.val ≤ outer.val + fuel)
    (h : responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok z) :
    z = best ∨ ∃ c, responder.store.Server.cut_of MI s z stage a = ok (some c) ∧
      responder.resolve.Server.at_cut MI s c a = ok true := by
  induction fuel generalizing outer with
  | zero =>
    have hstop : ¬ outer < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    simp only [hstop, ↓reduceIte, ok.injEq] at h
    exact Or.inl h.symm
  | succ fuel ih =>
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : (do let i ← outer + 1#usize; loop i) = ok z → z = best ∨
          ∃ c, responder.store.Server.cut_of MI s z stage a = ok (some c) ∧
            responder.resolve.Server.at_cut MI s c a = ok true := by
        rw [hnext]
        exact ih next (by omega)
      simp only [hlt, ↓reduceIte] at h
      split at h
      · obtain ⟨zone, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨cut, hcut, h⟩ := bind_eq_ok h
          cases cut with
          | none => exact hcontinue h
          | some i =>
            obtain ⟨owns, hown, h⟩ := bind_eq_ok h
            split at h
            · rename_i hb
              rw [ok.injEq] at h
              subst h
              rw [hb] at hown
              exact Or.inr ⟨i, hcut, hown⟩
            · exact hcontinue h
        · exact hcontinue h
      · exact hcontinue h
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      exact Or.inl h.symm

/-- `ds_zone` returns `best`, or, for a DS query, a zone whose cut the name
is at (RFC 4035 3.1.4.1: the parent side of the cut holds the DS RRset). -/
theorem ds_zone_cases (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (best : Usize) (qtype : U16) (a z : Usize) (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) :
    z = best ∨ (qtype = responder.store.DS ∧ ∃ st c,
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      responder.store.Server.cut_of MI s z st a = ok (some c) ∧
      responder.resolve.Server.at_cut MI s c a = ok true) := by
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rw [ok.injEq] at h; exact Or.inl h.symm
  · rename_i hq
    obtain ⟨stage, hst, h⟩ := bind_eq_ok h
    obtain ⟨zone, -, h⟩ := bind_eq_ok h
    obtain ⟨octets, -, h⟩ := bind_eq_ok h
    obtain ⟨same, -, h⟩ := bind_eq_ok h
    split at h
    · rcases ds_zone_loop_cases MI s best a stage zone.class 0#usize z s.zones_len.val (by omega) h with
        e | ⟨c, hc, hac⟩
      · exact Or.inl e
      · exact Or.inr ⟨UScalar.eq_of_val_eq (by simpa using hq), stage, c, ⟨hst, hc, hac⟩⟩
    · rw [ok.injEq] at h; exact Or.inl h.symm

/-- A referral (`OneName.referral`: a cut found, not a DS query at it) comes
from the closest zone `best_zone` found: `ds_zone` moves a DS query only to
a zone whose cut the name is at, which `one_name` answers with `node`. -/
theorem referral_best (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (best z cut : Usize) (qtype : U16) (a : Usize) (st : Slice U8) (b : Bool)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hds : responder.resolve.Server.ds_zone MI s best qtype a = ok z)
    (hcut : responder.store.Server.cut_of MI s z st a = ok (some cut))
    (hat : responder.resolve.Server.at_cut MI s cut a = ok b)
    (hnot : ¬ (qtype = responder.store.DS ∧ b = true)) : z = best := by
  rcases ds_zone_cases MI s best qtype a z hds with e | ⟨hq, st', c, ⟨hst', hc, hac⟩⟩
  · exact e
  · rw [hst, ok.injEq] at hst'; subst hst'
    rw [hcut, ok.injEq, Option.some.injEq] at hc; subst hc
    rw [hat, ok.injEq] at hac
    exact absurd ⟨hq, hac⟩ hnot

/-- RFC 1034 4.3.2 step 3b, RFC 2181 6: the name a referral is for is in no
zone held of its class. The closest zone (`best_zone`) has a cut above it
(`cut_of` finds one), so it does not contain the name; a zone that did would
be the closest (`DnsResponderLookupNegative.best_of_contains`, with the
store's nesting, `DnsResponderStore.StoreGood.zonesNested`). -/
theorem referral_uncontained (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize) (n : Dns.Name)
    (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (cls : U16) (best : Usize) (hbz : responder.store.Server.best_zone MI s x a cls = ok (some best))
    (hb : best.val < s.zones_len.val) {o : Usize}
    (hcut : responder.store.Server.cut_of MI s best x a = ok (some o)) :
    ∀ p (hp : p < (zoneRows MI s).length), ((zoneRows MI s)[p]'hp).class = cls →
      ¬ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains n := by
  intro p hp hcls hc
  have hnest : DnsResponderLookupNegative.ZonesNested (dataOf MI s).zones :=
    DnsResponderStore.StoreGood.zonesNested MI hg
  obtain ⟨b, hb', hbv⟩ := DnsResponderLookupNegative.best_of_contains MI hlaw hg hnest x a n rest hv hx cls p hp
    hcls hc
  rw [hbz, ok.injEq, Option.some.injEq] at hb'
  subst hb'
  subst hbv
  have := DnsResponderLookupNegative.cut_none_of_contains MI hlaw hg best hb x a n rest hv hx hp hc hcut
  cases this

end Cut

end DnsResponderLookupReferral

#print axioms DnsResponderLookupReferral.referral_auth
#print axioms DnsResponderLookupReferral.referral_glue
#print axioms DnsResponderLookupReferral.outside_zone_rules
#print axioms DnsResponderLookupReferral.outside_zones
#print axioms DnsResponderLookupReferral.follow_outside
#print axioms DnsResponderLookupReferral.echo_rules_ede
#print axioms DnsResponderLookupReferral.outside_content
#print axioms DnsResponderLookupReferral.none_of_best_zone
#print axioms DnsResponderLookupReferral.outside_eq
#print axioms DnsResponderLookupReferral.addresses_of_loop_ref
#print axioms DnsResponderLookupReferral.addresses_loop_ref
#print axioms DnsResponderLookupReferral.referral_tail_ref
#print axioms DnsResponderLookupReferral.referral_loop_ref
#print axioms DnsResponderLookupReferral.referral_ref
#print axioms DnsResponderLookupReferral.referral_parts
#print axioms DnsResponderLookupReferral.ds_zone_cases
#print axioms DnsResponderLookupReferral.referral_best
#print axioms DnsResponderLookupReferral.referral_uncontained
