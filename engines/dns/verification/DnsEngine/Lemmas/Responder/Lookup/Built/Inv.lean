import DnsEngine.Lemmas.Responder.Lookup.Built.Stage

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish

namespace DnsResponderLookupBuilt
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## The lookup's invariant -/

/-- Every RR of the reply comes from the RRs `held`, and every glue and other
address RR is an A or AAAA RR. -/
def AllFrom (held : List Dns.RR) (L : Secs) : Prop :=
  (∀ x ∈ L.all, FromZones held x) ∧
    ∀ x ∈ L.gl ++ L.ex, x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa

/-- The order of the sections. -/
def rank (part : responder.resolve.Part) : Nat :=
  match part with
  | .Answer => 0
  | .Authority => 1
  | .Glue => 2
  | .Extra => 3

theorem open_mono {L : Secs} {p q : responder.resolve.Part} (h : L.Open p) (hpq : rank p ≤ rank q) :
    L.Open q := by
  cases p <;> cases q <;> simp only [rank] at hpq <;> simp only [Secs.Open] at h ⊢ <;>
    first | omega | tauto

theorem open_add {L : Secs} {p : responder.resolve.Part} (x : Dns.RR) (h : L.Open p) :
    (L.add p x).Open p := by
  cases p <;> simp only [Secs.Open, Secs.add] at h ⊢ <;> exact h

theorem all_add (L : Secs) (p : responder.resolve.Part) (x : Dns.RR) (y : Dns.RR) :
    y ∈ (L.add p x).all ↔ y ∈ L.all ∨ y = x := by
  cases p <;> simp [Secs.all, Secs.add] <;> tauto

theorem allFrom_add {held : List Dns.RR} {L : Secs} {p : responder.resolve.Part} {x : Dns.RR}
    (h : AllFrom held L) (hx : FromZones held x)
    (ha : 2 ≤ rank p → x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa) :
    AllFrom held (L.add p x) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases (all_add L p x y).mp hy with hy | rfl
    · exact h.1 y hy
    · exact hx
  · have key : y ∈ L.gl ++ L.ex ∨ (y = x ∧ 2 ≤ rank p) := by
      cases p <;> simp [Secs.add, rank] at hy ⊢ <;> tauto
    rcases key with hy | ⟨rfl, h2⟩
    · exact h.2 y hy
    · exact ha h2

/-- The added row's kind for `allFrom_add`: an A or AAAA row when the
section is the glue or the other addresses. -/
def AddrRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (part : responder.resolve.Part) (i : Usize) : Prop :=
  2 ≤ rank part → ∀ hil : i.val < (recordRows MI s).length,
    ((recordRows MI s)[i.val]'hil).kind.val = 1 ∨ ((recordRows MI s)[i.val]'hil).kind.val = 28

theorem addrRow_low {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {part : responder.resolve.Part} (i : Usize) (h : rank part ≤ 1) : AddrRow MI s part i :=
  fun h2 => absurd h2 (by omega)

theorem addrRow_type {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {part : responder.resolve.Part} {i : Usize} (h : AddrRow MI s part i)
    (hil : i.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y) (n : Dns.Name) :
    2 ≤ rank part → ({ y with «name» := n } : Dns.RR).type.val = Dns.RRType.a ∨
      ({ y with «name» := n } : Dns.RR).type.val = Dns.RRType.aaaa := by
  intro h2
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
  show y.type.val = 1 ∨ y.type.val = 28
  rw [hty, DnsResponderStore.fin16_val]
  exact h h2 hil

/-- What holds between the lookup's steps: the store invariant, the same RRs
held, and rows standing for RRs from them, the sections after `ph` empty. -/
structure Inv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) :
    Prop where
  good : DnsResponderStore.StoreGood MI config s
  data : (dataOf MI s).held = held
  rows : ∃ L, Built MI s rp L ∧ AllFrom held L ∧ L.Open ph

theorem Inv.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held p s rp) (hpq : rank p ≤ rank q) : Inv MI config held q s rp := by
  have _hs16 := h; have g := _hs16.good; have d := _hs16.data; obtain ⟨L, hb, hf, ho⟩ := _hs16.rows
  exact {
    good := g,
    data := d,
    rows := ⟨L, hb, hf, open_mono ho hpq⟩ }

/-- Rewriting the stage and sections in place keeps the store invariant and
the data held. -/
theorem keeps_good (MI : responder.Memory M Z R B O S X) {k : Nat} {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hk : Keeps MI k s s')
    (hg : DnsResponderStore.StoreGood MI config s) :
    DnsResponderStore.StoreGood MI config s' ∧ dataOf MI s' = dataOf MI s := by
  obtain ⟨t, t2, rfl, _hr15⟩ := hk; obtain ⟨hst, hsec⟩ := _hr15
  refine ⟨DnsResponderStore.StoreGood.frame MI hg t t2 s.scratch (fun st h => ?_) hsec, rfl⟩
  obtain ⟨st', h', hl, -⟩ := hst st h
  exact ⟨st', h', hl⟩

theorem stageLen_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) : ∃ L, StageLen MI s L := by
  obtain ⟨st, _, _, _hr14⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr14
  exact ⟨st.length, fun x hx => by rw [hst, ok.injEq] at hx; subst hx; rfl⟩

/-- The invariant does not read the reply's RCODE, AA or Blocked flag. -/
theorem Inv.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) (c : U16) (a b : Bool) :
    Inv MI config held ph s { rp with rcode := c, aa := a, blocked := b } := by
  have _hs13 := h; have g := _hs13.good; have d := _hs13.data; obtain ⟨L, hb, hf, ho⟩ := _hs13.rows
  have hb' : Built MI s { rp with rcode := c, aa := a, blocked := b } L := hb.withHead rfl rfl rfl rfl rfl rfl
  exact {
    good := g,
    data := d,
    rows := ⟨L, hb', hf, ho⟩ }

/-- The test `addresses_of_loop` makes of a row before adding it: kind A, or
AAAA when IPv6 addresses are asked, so `AddrRow` in any section. -/
theorem addrRow_of_test (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (part : responder.resolve.Part) (i : Usize)
    (hi : i.val < s.records_len.val) {row : responder.RecordRow}
    (hrow : responder.store.Server.record MI s i = ok row) {six : Bool} {cls : U16}
    (hc : (((row.kind = responder.store.A) || (six && (row.kind = responder.store.AAAA))) &&
      (row.class = cls)) = true) : AddrRow MI s part i := by
  intro _ hil
  obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hg.sizes.records i hi
  rw [hrec, ok.injEq] at hrow
  have hr : (recordRows MI s)[i.val]'hil = row := hrow
  rw [hr]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨hk | ⟨-, hk⟩, -⟩
  · left; rw [hk]; unfold responder.store.A; rfl
  · right; rw [hk]; unfold responder.store.AAAA; rfl

/-- `add` keeps the invariant, the record added at the end of `part`. -/
structure AddInv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (part : responder.resolve.Part) (i : Usize)
    (s s' : responder.Server M Z R B O S X) (rp rp' : responder.write.Reply)
    (r : core.result.Result Usize responder.resolve.Full) : Prop where
  moves : Moves MI rp.staged.val s rp s' rp'
  rcode : rp'.rcode = rp.rcode
  aa : rp'.aa = rp.aa
  blocked : rp'.blocked = rp.blocked
  on_ok : ∀ d, r = .Ok d → Inv MI config held part s' rp' ∧
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y ∧
      d.val + ((recordRows MI s)[i.val]'hil).data_len.val = rp'.staged.val ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp'.staged.val)) d.val (Dns.flatRData y.rdata)

theorem add_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (part : responder.resolve.Part) (hph : rank ph ≤ rank part) (i : Usize)
    (owner : responder.resolve.Owner) (m : Dns.Name) (hi : i.val < s.records_len.val)
    (hown : ∀ a l, owner = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat)
    (hk : AddrRow MI s part i)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp')) :
    AddInv MI config held part i s s' rp rp' r := by
  have _hs12 := hI; have hg := _hs12.good; have hd := _hs12.data; obtain ⟨L, hb, hf, ho⟩ := _hs12.rows
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp part i owner rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg rp L part i owner m hi hb (open_mono ho hph) hown h
  refine {
    moves := hmv, rcode := e1, aa := e2, blocked := e3, on_ok := fun d hdd => ?_ }
  obtain ⟨hil, y, hy, _hr11⟩ := hadd d hdd; obtain ⟨hb', hdl, hat⟩ := _hr11
  refine ⟨{
    good := hg',
    data := (by rw [hd', hd]),
    rows := ⟨_, hb', allFrom_add hf ?_ (addrRow_type hk hil hy _), open_add _ (open_mono ho hph)⟩ }, hil, y, ⟨hy, hdl, hat⟩⟩
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  exact Or.inl ⟨y, hyh, rfl⟩

/-- The last authority row, rewritten with another TTL, stands for its RR
with that TTL. -/
theorem built_ttl (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {ns0 : List Dns.RR} {x : Dns.RR}
    {L : Secs} (hb : Built MI s rp { L with ns := ns0 ++ [x] }) (hg : L.gl = []) (he : L.ex = [])
    (n : Usize) (hn : n.val + 1 = rp.answers.val + rp.authorities.val) (t : U32)
    {r1 : fictionet_proto_dns.dns_message.Record} (hr1 : responder.write.Server.row MI s n = ok r1)
    {b : Bool} {s' : responder.Server M Z R B O S X}
    (h : responder.write.Server.put MI s n { r1 with ttl := t } = ok (b, s')) :
    Built MI s' rp { L with ns := ns0 ++ [{ x with ttlRaw := fin32 t }] } := by
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  simp only at hA hN hG hE fA fN fG fE
  rw [hg] at hG fG; rw [he] at hE fE
  simp only [List.length_nil, List.length_append, List.length_singleton] at hN hG hE
  have hnl : n.val < rows.length := by omega
  rw [row_spec MI s rows hrows n hnl, ok.injEq] at hr1; subst hr1
  obtain ⟨t2, rfl, hput⟩ := put_rows MI hlaw s n _ rows hrows h
  have hrl : rows.length = rows.val.length := rfl
  have hsplit : rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val) =
      rows.val.slice rp.answers.val n.val ++ [rows.val[n.val]'(by omega)] := by
    rw [← hn, slice_append _ _ n.val _ (by omega) (by omega), slice_cons_at _ n.val _ (by omega) (by omega)]
    simp [List.slice]
  rw [hsplit] at fN
  obtain ⟨fN0, fNx⟩ := forall₂_split _ _ _ _ (by
    have := fN.length_eq; simp only [List.length_append, List.length_singleton] at this
    omega) fN
  have hx : RowFlat (st.val.take rp.staged.val) (rows.val[n.val]'(by omega)) x := by
    cases fNx with | cons h _ => exact h
  -- `put` succeeds: `n` is a row
  have hbt : b = true := by
    unfold responder.write.Server.put at h
    obtain ⟨rows', back, hm, _hr10⟩ := hlaw.sections s.arenas.sections; obtain ⟨hr, -⟩ := _hr10
    rw [hrows, ok.injEq] at hr; subst hr
    obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
    rw [hm, ok.injEq, Prod.mk.injEq] at hm1
    obtain ⟨rfl, rfl⟩ := hm1
    simp only [uncurry_apply_pair] at h
    have : ¬ n ≥ Slice.len rows := by scalar_tac
    simp only [this, ↓reduceIte] at h
    obtain ⟨rows1, -, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  subst hbt
  obtain ⟨-, hrows'⟩ := hput rfl
  have hv' : (rows.set n { rows.val[n.val]'(by omega) with ttl := t }).val =
      rows.val.set n.val { rows.val[n.val]'(by omega) with ttl := t } := by simp [Slice.set, Slice.setAtNat]
  have hl' : (rows.set n { rows.val[n.val]'(by omega) with ttl := t }).length = rows.length := by
    simp [Slice.set, Slice.setAtNat, Slice.length]
  refine ⟨st, _, {
      stage_ref := hst,
      sections_ref := hrows',
      staged_le := hstg,
      answers_len := (by simpa using hA),
      authorities_len := (by simp; omega),
      glue_len := (by simp [hg]; omega),
      extra_len := (by simp [he]; omega),
      sections_fit := (by rw [hl']; exact hcnt),
      answers_flat := ?_,
      authorities_flat := ?_,
      glue_flat := ?_,
      extra_flat := ?_ }⟩
  · rw [hv', slice_set_before _ _ _ _ (by omega)]; exact fA
  · rw [hv', ← hn, slice_set_end _ _ _ _ (by omega) (by omega)]
    refine forall₂_snoc ?_ ?_
    · exact fN0
    · have _hs9 := hx; have h1 := _hs9.not_opt; have h2 := _hs9.type_eq; have h3 := _hs9.class_eq
      have h4 := _hs9.ttl_eq; have h5 := _hs9.name_end; have h6 := _hs9.name_at; have h7 := _hs9.data_end
      have h8 := _hs9.data_at; have h9 := _hs9.data_le; have h10 := _hs9.name_valid
      have h11 := _hs9.rdata_fits
      exact {
        not_opt := h1,
        type_eq := h2,
        class_eq := h3,
        ttl_eq := rfl,
        name_end := h5,
        name_at := h6,
        data_end := h7,
        data_at := h8,
        data_le := h9,
        name_valid := h10,
        rdata_fits := h11 }
  · simp only [hg]; rw [← hG]; simp [List.slice]
  · simp only [he]; rw [← hE]; simp [List.slice]

theorem allFrom_ns {held : List Dns.RR} {L : Secs} {ns0 : List Dns.RR} {x : Dns.RR}
    (h : AllFrom held { L with ns := ns0 }) (hx : FromZones held x) :
    AllFrom held { L with ns := ns0 ++ [x] } := by
  refine ⟨fun y hy => ?_, fun y hy => h.2 y hy⟩
  simp only [Secs.all, List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy | rfl) | hy) | hy
  · exact h.1 y (by simp [Secs.all, hy])
  · exact h.1 y (by simp [Secs.all, hy])
  · exact hx
  · exact h.1 y (by simp [Secs.all, hy])
  · exact h.1 y (by simp [Secs.all, hy])

/-- The TTL `negative` gives the zone's SOA row: the row's own when it is
below the clamped MINIMUM, else the clamped MINIMUM (RFC 2308 5), so never
above the row's. -/
theorem soa_ttl_le (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {j : Usize} (hj : j.val < s.records_len.val)
    (hil : j.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j.val]'hil) = some y) {row : responder.RecordRow}
    (hrow : responder.store.Server.record MI s j = ok row) {clamped ttl : U32}
    (httl : (if row.ttl < clamped then ok row.ttl else ok clamped : Result U32) = ok ttl) :
    (fin32 ttl).val ≤ y.ttlRaw.val := by
  obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hg.sizes.records j hj
  rw [hrec, ok.injEq] at hrow
  obtain ⟨-, -, htt⟩ := DnsResponderStore.rrOf_fields hy
  rw [htt]
  show ttl.val ≤ ((recordRows MI s)[j.val]'hil).ttl.val
  have hr : ((recordRows MI s)[j.val]'hil) = row := hrow
  rw [hr]
  split at httl <;> simp only [ok.injEq] at httl <;> subst httl
  · exact le_refl _
  · rename_i hlt; have := hlt; scalar_tac

/-- `negative`: the zone's SOA, with the negative answer's TTL, at the end
of the authority section, and `rcode`; or `Full`. -/
theorem negative_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧
    (r = .Ok () → Inv MI config held .Authority s' rp' ∧ rp'.rcode = rcode ∧ rp'.aa = rp.aa ∧
      rp'.blocked = rp.blocked) := by
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := negative_moves MI hlaw s rp z rcode rp.staged.val le_rfl Ls hLs h
  refine ⟨hmv, fun hr => ?_⟩
  have _hs8 := hI; have hg := _hs8.good; have hd := _hs8.data; obtain ⟨L, hb, hf, ho⟩ := _hs8.rows
  have ho' : L.Open .Authority := open_mono ho hph
  obtain ⟨hg0, he0⟩ := ho'
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hrs := _hs.row_eq; have hrz := _hs.zone_eq; have hrk := _hs.kind_soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  unfold responder.resolve.Server.negative at h
  obtain ⟨zr, hzr', h⟩ := bind_eq_ok h
  rw [hzr, ok.injEq] at hzr'; subst hzr'
  obtain ⟨row, hrow, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨mn, -, h⟩ := bind_eq_ok h
  obtain ⟨cl, -, h⟩ := bind_eq_ok h
  obtain ⟨ttl, httl, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
    ⟨hg0, he0⟩ (fun a l h => by cases h) h1
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, -⟩ := add_moves MI hlaw s { rp with rcode := rcode } .Authority _ .Own 0 (Nat.zero_le _) Ls1 hLs1 h1
  obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hg
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    obtain ⟨hil, y, hy, _hr7⟩ := hadd _ hr1; obtain ⟨hb1, -, -⟩ := _hr7
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s2⟩, hp, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hi2v := DnsResponderStore.add_val hi2
    have hnv := DnsResponderStore.sub_val hn
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hbN : Built MI s1 rp1 { L with ns := L.ns ++ [{ y with «name» := y.name }] } := by
      have := hb1; simp only [Secs.add] at this; exact this
    have hb2 := built_ttl MI hlaw hbN hg0 he0 n (by omega) ttl hr2 hp
    have hk2 := put_keeps MI hlaw s1 n _ 0 hp
    obtain ⟨hg2, hd2⟩ := keeps_good MI (hm1.keeps.trans hk2) hg
    have hyh := held_of_row MI s _ hil hy
    have hty : y.type.val = Dns.RRType.soa := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      have : (recordRows MI s)[((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
      rw [hty, DnsResponderStore.fin16_val, this]; exact hrk
    refine ⟨{
      good := hg2,
      data := (by rw [hd2, hd]),
      rows := ⟨_, hb2, allFrom_ns ?_ ?_, ⟨hg0, he0⟩⟩ }, e1, e2, e3⟩
    · exact ⟨fun x hx => hf.1 x (by simpa [Secs.all] using hx), fun x hx => hf.2 x (by simpa using hx)⟩
    · rw [hd] at hyh
      exact Or.inr (Or.inl ⟨y, hyh, hty, ⟨soa_ttl_le MI hlaw hg hsoa hil hy hrow httl, rfl⟩⟩)
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    cases hr

/-! ## Additional addresses and referrals -/

/-- What a pass of the lookup keeps of the reply's header fields. -/
def SameHead (rp rp' : responder.write.Reply) : Prop :=
  rp'.rcode = rp.rcode ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked

theorem SameHead.refl (rp : responder.write.Reply) : SameHead rp rp := ⟨rfl, rfl, rfl⟩

theorem SameHead.trans {a b c : responder.write.Reply} (h1 : SameHead a b) (h2 : SameHead b c) :
    SameHead a c := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem addresses_of_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank part →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held part s' rp') := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      split at h
      · rename_i hcond
        obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have _hadd := add_inv MI hlaw hI part hph i .Own [] hi (fun a l h => by cases h)
              (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            have hm1 := _hadd.moves; have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked
            have hadd := _hadd.on_ok
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              obtain ⟨hs, hr⟩ := ih part s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
              exact ⟨SameHead.trans ⟨e1, e2, e3⟩ hs, hr⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              obtain ⟨e, rfl⟩ := from_residual_err hr2
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact ih ph s rp i1 r s' rp' (by omega) hI hph h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩

/-- The section `addresses_of` puts addresses in. -/
def addrPart (glue : Bool) : responder.resolve.Part := if glue then .Glue else .Extra

theorem addresses_of_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (addrPart glue) s' rp') := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp : part = addrPart glue := by
    unfold addrPart; split at hpart <;> rename_i hg <;> simp only [ok.injEq] at hpart <;> subst hpart <;> simp [hg]
  subst hp
  exact addresses_of_loop_inv MI hlaw t six cls _ _ ph s rp 0#usize r s' rp' le_rfl hI hph h

/-- The section a pass of `addresses` adds to. -/
def pickPart (pick : responder.resolve.Pick) : responder.resolve.Part :=
  match pick with
  | .Glue => .Glue
  | _ => .Extra

theorem addresses_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (upto : Usize) (pick : responder.resolve.Pick) :
    ∀ m ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      upto.val - n.val ≤ m → Inv MI config held ph s rp → rank ph ≤ rank (pickPart pick) →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (pickPart pick) s' rp') := by
  intro m
  induction m with
  | zero =>
    intro ph s rp n r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by omega : upto.val ≤ n.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩
  | succ m ih =>
    intro ph s rp n r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih ph s rp n1 r s' rp' (by omega) hI hph h
      · obtain ⟨b, -, h⟩ := bind_eq_ok h
        obtain ⟨taken, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨glue, hglue, h⟩ := bind_eq_ok h
          have hgp : addrPart glue = pickPart pick := by
            cases pick <;> simp only [ok.injEq] at hglue <;> subst hglue <;> rfl
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hs1, hI1⟩ := addresses_of_inv MI hlaw hI _ _ _ glue (by rw [hgp]; exact hph) h1
          obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
            have := add_one_val hn1
            have I1 := hI1 (branch_cont hcf)
            rw [hgp] at I1
            obtain ⟨hs, hr⟩ := ih _ s1 rp1 n1 r s' rp' (by omega) I1 le_rfl h
            exact ⟨hs1.trans hs, hr⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hs1, fun h => by cases h⟩
        · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have := add_one_val hn1
          exact ih ph s rp n1 r s' rp' (by omega) hI hph h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩

theorem addresses_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (fr upto : Usize) (pick : responder.resolve.Pick) (hph : rank ph ≤ rank (pickPart pick)) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s rp fr upto pick = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (pickPart pick) s' rp') :=
  addresses_loop_inv MI hlaw upto pick _ ph s rp fr r s' rp' le_rfl hI hph h

theorem additional_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Extra s' rp') := by
  unfold responder.resolve.Server.additional at h
  exact addresses_inv MI hlaw hI _ _ .All (by cases ph <;> simp [rank, pickPart]) h

/-- The end of `referral`: the glue, then the other addresses. -/
theorem referral_tail_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Glue) (fr upto : Usize) {r1 s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (r1, s1, rp1)) {res}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        responder.resolve.Server.addresses MI s1 rp1 fr upto responder.resolve.Pick.NotGlue
      | core.ops.control_flow.ControlFlow.Break residual =>
        do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok res) :
    SameHead rp res.2.2 ∧ (res.1 = .Ok () → Inv MI config held .Extra res.2.1 res.2.2) := by
  obtain ⟨hs1, hI1⟩ := addresses_inv MI hlaw hI fr upto .Glue hph h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hs2, hI2⟩ := addresses_inv MI hlaw (hI1 (branch_cont hcf)) fr upto .NotGlue (by simp [rank, pickPart]) h
    exact ⟨hs1.trans hs2, hI2⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq] at h; subst h
    exact ⟨hs1, fun h => by cases h⟩

theorem referral_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z owner : Usize) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank .Authority →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Extra s' rp') := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact referral_tail_inv MI hlaw hI (by cases ph <;> simp_all [rank]) _ _ h1 h
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have _hadd := add_inv MI hlaw hI .Authority hph i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked
          have hadd := _hadd.on_ok
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
            obtain ⟨hs, hr⟩ := ih .Authority s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
            exact ⟨SameHead.trans ⟨e1, e2, e3⟩ hs, hr⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · obtain ⟨upto, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact referral_tail_inv MI hlaw hI (by cases ph <;> simp_all [rank]) _ _ h1 h

theorem referral_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (r = .Ok () → Inv MI config held .Extra s' rp') := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
  obtain ⟨⟨e1, e2, e3⟩, hr⟩ := referral_loop_inv MI hlaw z rr.owner _ ph s _ 0#usize r s' rp' le_rfl hI' hph h
  exact ⟨e1, e2, e3, hr⟩

/-! ## The rows the lookup finds -/

open DnsResponderStore in
/-- `dname_above` found row `d`: a DNAME of zone `z` the name is strictly
below. -/
structure DnameAboveSomeAt (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (z : Usize) (n : Dns.Name) (d : Usize)
    (hj : d.val < (recordRows MI s).length) (y : Dns.RR) : Prop where
  in_records : d.val < s.records_len.val
  rr_eq : rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hj) = some y
  zone_eq : ((recordRows MI s)[d.val]'hj).zone = z
  kind_dname : ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME
  at_or_below : Dns.Name.AtOrBelow n y.name
  ne_name : ¬ Dns.Name.Equiv n y.name

open DnsResponderStore in
theorem dname_above_some (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (x : Slice U8)
    (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (d : Usize)
    (h : responder.store.Server.dname_above MI s z x a = ok (some d)) :
    ∃ (hj : d.val < (recordRows MI s).length) (y : Dns.RR), DnameAboveSomeAt MI s z n d hj y := by
  have hg' := hg.toW MI none
  obtain ⟨o, ho, -, hhit⟩ := scan_hit s.records_len.val
    (responder.store.Server.dname_above_loop MI s z x a) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)
    (fun j v => (∀ e, v = some e → e.val = j) ∧ ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg' i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.dname_above_loop MI s z x a) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc x oc a _ n y.name _ _ hv
          hy.owner.1 hx (drop_of_nameAt oc hov hy.owner)
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', ⟨-, -, he⟩⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          have hP : ∃ hj : i.val < (recordRows MI s).length, ∃ y,
              rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
              ((recordRows MI s)[i.val]'hj).zone = z ∧
              ((recordRows MI s)[i.val]'hj).kind = responder.store.DNAME ∧
              Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name :=
            ⟨hil, y, hy.rr, ⟨hc.1, hc.2, hbv.mp rfl⟩⟩
          exact ⟨hP, some i, hf, ⟨by simp, fun e he => by simp only [Option.some.injEq] at he; rw [he], hP⟩⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, ⟨hz, hk, -⟩⟩
        exact hc hz hk)
    (by
      intro i hi
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  have ho' : responder.store.Server.dname_above MI s z x a = ok o := ho
  rw [h, ok.injEq] at ho'; subst ho'
  obtain ⟨j, _, hjl, _hr4⟩ := hhit (by simp); obtain ⟨hd, hj, y, _hr5⟩ := _hr4
  obtain ⟨hy, hz, hk, _hr6⟩ := _hr5; obtain ⟨hb, hne⟩ := _hr6
  have := hd d rfl
  subst this
  exact ⟨hj, y, {
    in_records := hjl, rr_eq := hy, zone_eq := hz, kind_dname := hk, at_or_below := hb, ne_name := hne }⟩

open DnsResponderStore in
/-- `first_at` found row `c`: a row of zone `z` (of TYPE `k` when given)
owned by the name. -/
structure FirstAtSomeAt (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (z : Usize) (k : Option U16) (n : Dns.Name) (c : Usize)
    (hj : c.val < (recordRows MI s).length) (y : Dns.RR) : Prop where
  in_records : c.val < s.records_len.val
  rr_eq : rrOf (octetsOf MI s) ((recordRows MI s)[c.val]'hj) = some y
  zone_eq : ((recordRows MI s)[c.val]'hj).zone = z
  kind_eq : ∀ kk, k = some kk → ((recordRows MI s)[c.val]'hj).kind = kk
  name_equiv : Dns.Name.Equiv y.name n

open DnsResponderStore in
theorem first_at_some (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (x : Slice U8)
    (a : Usize) (k : Option U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (c : Usize)
    (h : responder.store.Server.first_at MI s z x a k = ok (some c)) :
    ∃ (hj : c.val < (recordRows MI s).length) (y : Dns.RR), FirstAtSomeAt MI s z k n c hj y := by
  have hg' := hg.toW MI none
  obtain ⟨o, ho, -, hhit⟩ := scan_hit s.records_len.val
    (responder.store.Server.first_at_loop MI s z x a k) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) ∧
      Dns.Name.Equiv y.name n)
    (fun j v => (∀ e, v = some e → e.val = j) ∧ ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) ∧
      Dns.Name.Equiv y.name n)
    (by
      intro i hi
      obtain ⟨hil, y, b, _hr3⟩ := owned_by_spec MI hlaw hg' i hi x a n rest hv hx
      obtain ⟨hrec, hy, hown, hb⟩ := _hr3
      have hf := responder.store.Server.first_at_loop.eq_1 MI s z x a k i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      rw [hf]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hnext : ∃ i2 : Usize, i2.val = i.val + 1 ∧
          (do let i3 ← i + 1#usize; responder.store.Server.first_at_loop MI s z x a k i3) =
            responder.store.Server.first_at_loop MI s z x a k i2 :=
        ⟨i1, by scalar_tac, by simp only [hi1, bind_ok]⟩
      have hit : ∀ (hP : ∃ hj : i.val < (recordRows MI s).length, ∃ y,
          rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
          ((recordRows MI s)[i.val]'hj).zone = z ∧
          (∀ kk, k = some kk → ((recordRows MI s)[i.val]'hj).kind = kk) ∧ Dns.Name.Equiv y.name n),
          (∃ v, (ok (some i) : Result (Option Usize)) = ok v ∧ v ≠ none ∧
            ((∀ e, v = some e → e.val = i.val) ∧ ∃ hj : i.val < (recordRows MI s).length, ∃ y,
              rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
              ((recordRows MI s)[i.val]'hj).zone = z ∧
              (∀ kk, k = some kk → ((recordRows MI s)[i.val]'hj).kind = kk) ∧ Dns.Name.Equiv y.name n)) :=
        fun hP => ⟨some i, rfl, by simp, ⟨fun e he => by simp only [Option.some.injEq] at he; rw [he], hP⟩⟩
      by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
      · rw [ite_t hz]
        cases k with
        | none =>
          simp only [bind_ok, hown, Bool.true_and]
          cases b
          · right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', hy', ⟨-, -, he⟩⟩
            rw [hy.rr, Option.some.injEq] at hy'; subst hy'
            exact absurd (hb.mpr he) (by simp)
          · left
            have hP := (⟨hil, y, hy.rr, ⟨hz, by simp, hb.mp rfl⟩⟩ : ∃ hj : i.val < (recordRows MI s).length, ∃ y,
              rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
              ((recordRows MI s)[i.val]'hj).zone = z ∧
              (∀ kk, (none : Option U16) = some kk → ((recordRows MI s)[i.val]'hj).kind = kk) ∧
              Dns.Name.Equiv y.name n)
            exact ⟨hP, by simpa using hit hP⟩
        | some kk =>
          simp only [bind_ok, hown]
          by_cases hk : ((recordRows MI s)[i.val]'hil).kind = kk
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = True from eq_true hk,
              decide_true, Bool.true_and]
            cases b
            · right
              refine ⟨?_, hnext⟩
              rintro ⟨h, y', hy', ⟨-, -, he⟩⟩
              rw [hy.rr, Option.some.injEq] at hy'; subst hy'
              exact absurd (hb.mpr he) (by simp)
            · left
              have hP := (⟨hil, y, hy.rr, ⟨hz, by simp [hk], hb.mp rfl⟩⟩ : ∃ hj : i.val < (recordRows MI s).length,
                ∃ y, rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
                ((recordRows MI s)[i.val]'hj).zone = z ∧
                (∀ k2, some kk = some k2 → ((recordRows MI s)[i.val]'hj).kind = k2) ∧
                Dns.Name.Equiv y.name n)
              exact ⟨hP, by simpa using hit hP⟩
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = False from eq_false hk,
              decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', -, ⟨-, hkk, -⟩⟩
            exact hk (hkk kk rfl)
      · rw [ite_f hz]
        right
        refine ⟨?_, hnext⟩
        rintro ⟨h, y', -, ⟨hz', -⟩⟩
        exact hz hz')
    (by
      intro i hi
      rw [responder.store.Server.first_at_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  have ho' : responder.store.Server.first_at MI s z x a k = ok o := ho
  rw [h, ok.injEq] at ho'; subst ho'
  obtain ⟨j, _, hjl, _hr1⟩ := hhit (by simp); obtain ⟨hd, hj, y, _hr2⟩ := _hr1
  obtain ⟨hy, hz, hk, he⟩ := _hr2
  have := hd c rfl
  subst this
  exact ⟨hj, y, {
    in_records := hjl, rr_eq := hy, zone_eq := hz, kind_eq := hk, name_equiv := he }⟩


end DnsResponderLookupBuilt
