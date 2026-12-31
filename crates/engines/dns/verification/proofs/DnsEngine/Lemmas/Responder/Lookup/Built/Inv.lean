import DnsEngine.Inv.Responder.Frame
import DnsEngine.Effect.Responder.Store.Kinds
import DnsEngine.Effect.Responder.Store.DnameAbove
import DnsEngine.Lemmas.Responder.Names.StrictlyBelow

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderRecord

namespace DnsResponderLookupBuilt
variable {M Z R B O S X : Type}

theorem Inv.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held p s rp) (hpq : rank p ≤ rank q) : Inv MI config held q s rp :=
  Inv.frame h [] (by resp_inv_same)
    (by intro f hf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads] at hf)

/-- Rewriting the stage and sections in place keeps the store invariant and
the data held. -/
theorem keeps_good (MI : responder.Memory M Z R B O S X) {k : Nat} {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hk : Keeps MI k s s')
    (hg : DnsResponderStore.StoreGood MI config s) :
    DnsResponderStore.StoreGood MI config s' ∧ dataOf MI s' = dataOf MI s := by
  obtain ⟨t, t2, at_⟩ := hk
  rw [at_.eq]
  refine ⟨DnsResponderStore.StoreGood.frame MI hg t t2 s.scratch (fun st h => ?_) at_.kept.sections, rfl⟩
  obtain ⟨st', h', hl, -⟩ := at_.kept.stage st h
  exact ⟨st', h', hl⟩

theorem stageLen_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) : ∃ L, StageLen MI s L := by
  obtain ⟨st, _, v⟩ := hlaw.stage s.arenas.stage
  exact ⟨st.length, fun x hx => by rw [v.as_ref, ok.injEq] at hx; subst hx; rfl⟩

/-- The invariant does not read the reply's RCODE, AA or Blocked flag. -/
theorem Inv.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) (c : U16) (a b : Bool) :
    Inv MI config held ph s { rp with rcode := c, aa := a, blocked := b } :=
  Inv.frame h [.reply .rcode, .reply .aa, .reply .blocked] (by resp_inv_same)
    (by intro f hf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads] at hf)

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
  · left; rw [hk, DnsEffect.Responder.Store.A_eq]; rfl
  · right; rw [hk, DnsEffect.Responder.Store.AAAA_eq]; rfl

/-- Zone row `i`, staged by `add` with its RDATA at `d`: its RR `y`, the
RDATA right before the end of the staged octets. -/
inductive AddedRow (MI : responder.Memory M Z R B O S X) (s s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) (i d : Usize) : Prop
  | mk (hil : i.val < (recordRows MI s).length) {y : Dns.RR}
      (rr : rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y)
      (data_end : d.val + ((recordRows MI s)[i.val]'hil).data_len.val = rp'.staged.val)
      (data_at : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp'.staged.val)) d.val (Dns.flatRData y.rdata))

/-- `add` keeps the invariant, the record added at the end of `part`. -/
structure AddInv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (part : responder.resolve.Part) (i : Usize)
    (s s' : responder.Server M Z R B O S X) (rp rp' : responder.write.Reply)
    (r : core.result.Result Usize responder.resolve.Full) : Prop where
  moves : Moves MI rp.staged.val s rp s' rp'
  rcode : rp'.rcode = rp.rcode
  aa : rp'.aa = rp.aa
  blocked : rp'.blocked = rp.blocked
  on_ok : ∀ d, r = .Ok d → Inv MI config held part s' rp' ∧ AddedRow MI s s' rp' i d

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
  have _hs12 := hI; have hg := _hs12.good; have hd := _hs12.data; obtain ⟨L, hR317⟩ := _hs12.rows; have hb := hR317.built; have hf := hR317.allFrom; have ho := hR317.isOpen
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp part i owner rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  have hAB11 := add_built MI hlaw hg rp L part i owner m hi hb (open_mono ho hph) hown h
  have e1 := hAB11.rcode; have e2 := hAB11.aa; have e3 := hAB11.blocked; have hadd := hAB11.on_ok
  refine {
    moves := hmv, rcode := e1, aa := e2, blocked := e3, on_ok := fun d hdd => ?_ }
  obtain ⟨hil, y, hAA13⟩ := hadd d hdd; have hy := hAA13.rr; have hb' := hAA13.built; have hdl := hAA13.staged; have hat := hAA13.data
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  refine ⟨Inv.frame hI (.server .stage :: .server .sections :: RespInvPart.allReply) (by
    intro p hp; cases p with
    | server q => exact serverPart_same_of_keeps hmv.keeps q (by intro hq; simp_all)
    | reply q => cases q <;> simp [RespInvPart.allReply] at hp
    | phase => exact hph) (by
    intro f htf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads, RespInvPart.allReply] at htf
    · exact hg'
    · exact ⟨_, hb', allFrom_add hf (Or.inl ⟨y, hyh, rfl⟩) (addrRow_type hk hil hy _),
        open_add _ (open_mono ho hph)⟩), ?_⟩
  exact .mk hil hy hdl hat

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
    obtain ⟨rows', back, v⟩ := hlaw.sections s.arenas.sections
    have e : rows = rows' := by have := v.as_ref; rw [hrows, ok.injEq] at this; exact this
    subst e
    cases (DnsEffect.Responder.Write.put_effect MI s n _ b _).mp h with
    | outside view out =>
      rw [v.as_mut, ok.injEq, Prod.mk.injEq] at view
      obtain ⟨e1, -⟩ := view
      subst e1
      exfalso; omega
    | stored view inside => rfl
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

/-- The TTL `negative` gives the zone's SOA row (`soaTtl`): the row's own when
it is below the clamped MINIMUM, else the clamped MINIMUM (RFC 2308 5), so
never above the row's. -/
theorem soa_ttl_le_soaTtl (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {j : Usize} (hj : j.val < s.records_len.val)
    (hil : j.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j.val]'hil) = some y) {row : responder.RecordRow}
    (hrow : responder.store.Server.record MI s j = ok row) (minimum : U32) :
    (fin32 (DnsEffect.Responder.Resolve.soaTtl row.ttl minimum)).val ≤ y.ttlRaw.val := by
  obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hg.sizes.records j hj
  rw [hrec, ok.injEq] at hrow
  obtain ⟨-, -, htt⟩ := DnsResponderStore.rrOf_fields hy
  rw [htt]
  show (DnsEffect.Responder.Resolve.soaTtl row.ttl minimum).val ≤ ((recordRows MI s)[j.val]'hil).ttl.val
  have hr : ((recordRows MI s)[j.val]'hil) = row := hrow
  rw [hr]
  unfold DnsEffect.Responder.Resolve.soaTtl
  split
  · exact le_refl _
  · rename_i hlt; scalar_tac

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
  have _hs8 := hI; have hg := _hs8.good; have hd := _hs8.data; obtain ⟨L, hR318⟩ := _hs8.rows; have hb := hR318.built; have hf := hR318.allFrom; have ho := hR318.isOpen
  have ho' : L.Open .Authority := open_mono ho hph
  obtain ⟨hg0, he0⟩ := ho'
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hrs := _hs.row_eq; have hrz := _hs.zone_eq; have hrk := _hs.kind_soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  have run := (DnsEffect.Responder.Resolve.negative_effect MI s rp z rcode r s' rp').mp h
  match run with
  | .full .. => cases hr
  | .added (row := row) (minimum := minimum) (s1 := s1) (soa := soa) (add := add) (last := last)
      (readRow := readRow) (put := put) .. =>
    match soa with
    | .mk (zone := zone) (read := read) .. =>
    rw [hzr, ok.injEq] at zone
    subst zone
    have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
    have hAB12 := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa
      hb' ⟨hg0, he0⟩ (fun a l h => by cases h) add
    have e1 := hAB12.rcode; have e2 := hAB12.aa; have e3 := hAB12.blocked; have hadd := hAB12.on_ok
    obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s
    obtain ⟨hm1, -⟩ := add_moves MI hlaw s { rp with rcode := rcode } .Authority _ .Own 0 (Nat.zero_le _)
      Ls1 hLs1 add
    obtain ⟨hil, y, hAA14⟩ := hadd _ rfl; have hy := hAA14.rr; have hb1 := hAA14.built
    have hbN : Built MI s1 rp' { L with ns := L.ns ++ [{ y with «name» := y.name }] } := by
      have := hb1; simp only [Secs.add] at this; exact this
    have hb2 := built_ttl MI hlaw hbN hg0 he0 _ last _ readRow put
    have hk2 := put_keeps MI hlaw _ _ _ 0 put
    obtain ⟨hg2, hd2⟩ := keeps_good MI (hm1.keeps.trans hk2) hg
    have hyh := held_of_row MI s _ hil hy
    have hty : y.type.val = Dns.RRType.soa := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      have : (recordRows MI s)[((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
      rw [hty, DnsResponderStore.fin16_val, this]; exact hrk
    rw [hd] at hyh
    have haf : AllFrom held { L with ns := L.ns } :=
      ⟨fun x hx => hf.1 x (by simpa [Secs.all] using hx), fun x hx => hf.2 x (by simpa using hx)⟩
    have hfz : FromZones held { y with ttlRaw := fin32 (DnsEffect.Responder.Resolve.soaTtl row.ttl minimum) } :=
      Or.inr (Or.inl ⟨y, hyh, hty, ⟨soa_ttl_le_soaTtl MI hlaw hg hsoa hil hy read minimum, rfl⟩⟩)
    refine ⟨Inv.frame hI (.phase :: .server .stage :: .server .sections :: RespInvPart.allReply) (by
      intro p hp; cases p with
      | server q => exact serverPart_same_of_keeps (hm1.keeps.trans hk2) q (by intro hq; simp_all)
      | reply q => cases q <;> simp [RespInvPart.allReply] at hp
      | phase => simp at hp) (by
      intro f htf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads, RespInvPart.allReply] at htf
      · exact hg2
      · exact ⟨_, hb2, allFrom_ns haf hfz, ⟨hg0, he0⟩⟩), e1, e2, e3⟩

/-! ## Additional addresses and referrals -/

/-- What a pass of the lookup keeps of the reply's header fields. -/
def SameHead (rp rp' : responder.write.Reply) : Prop :=
  rp'.rcode = rp.rcode ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked

theorem SameHead.refl (rp : responder.write.Reply) : SameHead rp rp := ⟨rfl, rfl, rfl⟩

theorem SameHead.trans {a b c : responder.write.Reply} (h1 : SameHead a b) (h2 : SameHead b c) :
    SameHead a c := by
  obtain ⟨rc1, aa1, bl1⟩ := h1
  obtain ⟨rc2, aa2, bl2⟩ := h2
  exact ⟨rc2.trans rc1, aa2.trans aa1, bl2.trans bl1⟩

/-- What zone row `i` is, as the walk of `addresses_of` reads it. -/
theorem addr_at_read {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {t : Usize} {six : Bool} {cls : U16} {i : Usize} {row : responder.RecordRow}
    (cell : DnsEffect.Responder.Resolve.AddressesOf.At MI s t six cls i row true) :
    i.val < s.records_len.val ∧ responder.store.Server.record MI s i = ok row ∧
      DnsEffect.Responder.Resolve.wantedB row six cls = true := by
  match cell with
  | .wanted (lt := lt) (read := read) (wanted := wanted) .. => exact ⟨lt, read, wanted⟩

/-- The walk of `addresses_of` keeps the invariant, its rows added to
`part`. -/
theorem addresses_of_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {t first stop : Usize} {six : Bool} {cls : U16}
    {part : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {i : Usize} {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part first stop s rp i r s' rp') :
    ∀ ph, Inv MI config held ph s rp → rank ph ≤ rank part →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held part s' rp') := by
  match w with
  | .done .. => intro ph hI hph; exact ⟨SameHead.refl _, fun _ => hI.mono hph⟩
  | .pass (rest := rest) .. => exact addresses_of_walk_inv MI hlaw rest
  | .present (rest := rest) .. => exact addresses_of_walk_inv MI hlaw rest
  | .added (at_ := at_) (add := add) (rest := rest) .. =>
    intro ph hI hph
    obtain ⟨hi, hrow, hcond⟩ := addr_at_read at_
    have _hadd := add_inv MI hlaw hI _ hph _ .Own [] hi (fun a l h => by cases h)
      (addrRow_of_test MI hlaw hI.good _ _ hi hrow hcond) add
    obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
    obtain ⟨hs, hr⟩ := addresses_of_walk_inv MI hlaw rest _ I1 le_rfl
    exact ⟨SameHead.trans ⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩ hs, hr⟩
  | .full (at_ := at_) (add := add) .. =>
    intro ph hI hph
    obtain ⟨hi, hrow, hcond⟩ := addr_at_read at_
    have _hadd := add_inv MI hlaw hI _ hph _ .Own [] hi (fun a l h => by cases h)
      (addrRow_of_test MI hlaw hI.good _ _ hi hrow hcond) add
    exact ⟨⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩, fun h => by cases h⟩

/-- The section `addresses_of` puts addresses in. -/
def addrPart (glue : Bool) : responder.resolve.Part := if glue then .Glue else .Extra

theorem addresses_of_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (addrPart glue) s' rp') :=
  addresses_of_walk_inv MI hlaw
    (DnsEffect.Responder.Resolve.addresses_of_walk MI s rp t six cls glue r s' rp' h).choose_spec.choose_spec.choose_spec ph hI hph

/-- The section a pass of `addresses` adds to. -/
def pickPart (pick : responder.resolve.Pick) : responder.resolve.Part :=
  match pick with
  | .Glue => .Glue
  | _ => .Extra

/-- The glue a pass of `pick` adds goes to `pickPart pick`. -/
theorem addrPart_glueOf (pick : responder.resolve.Pick) :
    addrPart (DnsEffect.Responder.Resolve.glueOf pick) = pickPart pick := by
  cases pick <;> rfl

/-- The walk of `addresses` keeps the invariant, its addresses added to
`pickPart pick`. -/
theorem addresses_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {start stop : Usize} {pick : responder.resolve.Pick}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {n : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Addresses.Walk MI start stop pick s rp n r s' rp') :
    ∀ ph, Inv MI config held ph s rp → rank ph ≤ rank (pickPart pick) →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (pickPart pick) s' rp') := by
  have hgp := addrPart_glueOf pick
  match w with
  | .done .. => intro ph hI hph; exact ⟨SameHead.refl _, fun _ => hI.mono hph⟩
  | .noTarget (rest := rest) .. => exact addresses_walk_inv MI hlaw rest
  | .notTaken (rest := rest) .. => exact addresses_walk_inv MI hlaw rest
  | .taken (addrs := addrs) (rest := rest) .. =>
    intro ph hI hph
    obtain ⟨hs1, hI1⟩ := addresses_of_inv MI hlaw hI _ _ _ _ (by rw [hgp]; exact hph) addrs
    have I1 := hI1 rfl
    rw [hgp] at I1
    obtain ⟨hs, hr⟩ := addresses_walk_inv MI hlaw rest _ I1 le_rfl
    exact ⟨hs1.trans hs, hr⟩
  | .full (addrs := addrs) .. =>
    intro ph hI hph
    obtain ⟨hs1, -⟩ := addresses_of_inv MI hlaw hI _ _ _ _ (by rw [hgp]; exact hph) addrs
    exact ⟨hs1, fun h => by cases h⟩

theorem addresses_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (fr upto : Usize) (pick : responder.resolve.Pick) (hph : rank ph ≤ rank (pickPart pick)) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s rp fr upto pick = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (pickPart pick) s' rp') :=
  addresses_walk_inv MI hlaw
    ((DnsEffect.Responder.Resolve.addresses_effect MI s rp fr upto pick r s' rp').mp h) ph hI hph

theorem additional_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Extra s' rp') := by
  rw [DnsEffect.Responder.Resolve.additional_eq] at h
  exact addresses_inv MI hlaw hI _ _ .All (by cases ph <;> simp [rank, pickPart]) h

/-- What zone row `i` is, as the walk of `referral` reads it. -/
theorem cut_read {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {z owner i : Usize} {row : responder.RecordRow} {b : Bool}
    (cut : DnsEffect.Responder.Resolve.Referral.Cut MI s z owner i row b) :
    i.val < s.records_len.val ∧ responder.store.Server.record MI s i = ok row := by
  cases cut with
  | other lt read notNs => exact ⟨lt, read⟩
  | ns lt read => exact ⟨lt, read⟩

/-- The walk of `referral`: the cut's NS rows in the authority section, then
the glue, then the other addresses. -/
theorem referral_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z owner : Usize}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Referral.Walk MI z owner s rp i r s' rp') :
    ∀ ph, Inv MI config held ph s rp → rank ph ≤ rank .Authority →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Extra s' rp') := by
  match w with
  | .pass (rest := rest) .. => exact referral_walk_inv MI hlaw rest
  | .added (cut := cut) (add := add) (rest := rest) .. =>
    intro ph hI hph
    have _hadd := add_inv MI hlaw hI .Authority hph _ .Own [] (cut_read cut).1
      (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
    obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
    obtain ⟨hs, hr⟩ := referral_walk_inv MI hlaw rest .Authority I1 le_rfl
    exact ⟨SameHead.trans ⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩ hs, hr⟩
  | .full (cut := cut) (add := add) .. =>
    intro ph hI hph
    have _hadd := add_inv MI hlaw hI .Authority hph _ .Own [] (cut_read cut).1
      (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
    exact ⟨⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩, fun h => by cases h⟩
  | .glueFull (glue := glue) .. =>
    intro ph hI hph
    obtain ⟨hs1, -⟩ := addresses_inv MI hlaw hI _ _ .Glue (by cases ph <;> simp_all [rank, pickPart]) glue
    exact ⟨hs1, fun h => by cases h⟩
  | .tail (glue := glue) (others := others) .. =>
    intro ph hI hph
    obtain ⟨hs1, hI1⟩ := addresses_inv MI hlaw hI _ _ .Glue (by cases ph <;> simp_all [rank, pickPart]) glue
    obtain ⟨hs2, hI2⟩ := addresses_inv MI hlaw (hI1 rfl) _ _ .NotGlue (by simp [rank, pickPart]) others
    exact ⟨hs1.trans hs2, hI2⟩

theorem referral_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (r = .Ok () → Inv MI config held .Extra s' rp') := by
  cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
  | mk read walk =>
    have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
    obtain ⟨⟨e1, e2, e3⟩, hr⟩ := referral_walk_inv MI hlaw walk ph hI' hph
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
  obtain ⟨hjl, hhit⟩ := DnsEffect.Responder.Store.Scan.some_hit
    ((DnsEffect.Responder.Store.dname_above_effect MI s z x a (some d)).mp h) rfl
  cases hhit with
  | mk read cond octets test =>
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg' _ hjl
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    rw [hrec, ok.injEq] at read
    subst read
    rw [hoc, ok.injEq] at octets
    subst octets
    obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc x oc a _ n y.name _ _ hv
      hy.owner.1 hx (drop_of_nameAt oc hov hy.owner)
    rw [hb, ok.injEq] at test
    subst test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
    obtain ⟨hab, hne⟩ := hbv.mp rfl
    exact ⟨hil, y, {
      in_records := hjl, rr_eq := hy.rr, zone_eq := cond.1, kind_dname := cond.2, at_or_below := hab,
      ne_name := hne }⟩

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
  obtain ⟨hjl, hhit⟩ := DnsEffect.Responder.Store.Scan.some_hit
    ((DnsEffect.Responder.Store.first_at_effect MI s z x a k (some c)).mp h) rfl
  cases hhit with
  | mk read zone type owned =>
    obtain ⟨hil, y, b, hO⟩ := owned_by_row MI hlaw hg' _ hjl x a n rest hv hx
    have hrec := hO.record; have hy := hO.row; have hown := hO.owned; have hb := hO.equiv
    rw [hrec, ok.injEq] at read
    subst read
    rw [hown, ok.injEq] at owned
    subst owned
    refine ⟨hil, y, {
      in_records := hjl, rr_eq := hy.rr, zone_eq := zone, kind_eq := fun kk hkk => ?_,
      name_equiv := hb.mp rfl }⟩
    subst hkk
    simpa [DnsEffect.Responder.Store.kindMatch] using type


end DnsResponderLookupBuilt
