import DnsEngine.Lemmas.Responder.Store.AddRecord1

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section AddRecord
variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- `add_record` keeps the invariant, the zone `w` names short of its apex NS
RRs included, and the policy two zones share. -/
theorem add_record_goodW (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s)
    (zone : Usize) (rec : responder.store.Data) (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.add_record MI s zone rec = ok (res, s')) :
    StoreGoodW MI w config s' ∧ AddOut MI s s' zone rec res ∧ (Cuts MI s → Cuts MI s') := by
  have hmark := hg.sizes.octets
  have hkeep : ∀ e, ok (core.result.Result.Err e, s) = ok (res, s') →
      StoreGoodW MI w config s' ∧ AddOut MI s s' zone rec res ∧ (Cuts MI s → Cuts MI s') := by
    intro e he
    rw [ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hg, ⟨(fun hr => by cases hr), fun _ _ => Kept.refl MI hmark, (Kept.refl MI hmark).grows⟩, id⟩
  unfold responder.store.Server.add_record at h
  by_cases hzz : zone ≥ s.zones_len
  · rw [ite_t hzz] at h; exact hkeep _ h
  rw [ite_f hzz] at h
  have hz : zone.val < s.zones_len.val := by
    simp only [ge_iff_le, UScalar.le_equiv, not_le] at hzz; exact hzz
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  rw [hzr, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0] at h; exact hkeep _ h
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  obtain ⟨n, hf⟩ := record_ok_spec MI hlaw hg zone hz rec.owner rec.kind rec.ttl rec.data
    (by cases u; exact hr)
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0] at h; exact hkeep _ h
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
  subst hcf1
  obtain ⟨rd2, hdel, h⟩ := bind_eq_ok h
  obtain ⟨cfd, hcfd, h⟩ := bind_eq_ok h
  cases rd2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcfd
    subst hcfd
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0] at h; exact hkeep _ h
  | Ok ud =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcfd
  subst hcfd
  have hds0 := delegation_ok_spec MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat
    (by cases ud; exact hdel)
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  swap
  · rw [ite_t rfl, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hg, ⟨fun _ => ?_, (fun e he => by cases he), (Kept.refl MI hmark).grows⟩, id⟩
    obtain ⟨j, hj, y, _hr10⟩ := held_true MI hlaw hg zone rec.owner rec.kind rec.data n
      hf.valid hf.flat (s.records_len.val + 1) 0#usize (by omega) hb
    obtain ⟨hy, hjz, hjk, he⟩ := _hr10
    refine ⟨n, hf.valid, hf.flat, ⟨y, (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz], hy⟩, ?_, he⟩⟩
    rw [(rrOf_fields hy).1, hjk]
  rw [ite_f (by simp)] at h
  obtain ⟨room, hroom, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  by_cases hbig : i > Slice.len sl
  · rw [ite_t hbig] at h; exact hkeep _ h
  rw [ite_f hbig] at h
  have hroomv : (val = none ∧ room.val = 1) ∨ (val ≠ none ∧ room.val = 2) := by
    cases val
    · left; refine ⟨rfl, ?_⟩; simp only [ok.injEq] at hroom; rw [← hroom]; rfl
    · right; refine ⟨by simp, ?_⟩; simp only [ok.injEq] at hroom; rw [← hroom]; rfl
  have hiv := add_val hi
  have hsll := listOf_ok _ _ _ hsl
  have hfit : s.records_len.val + room.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
    rw [hsll]; simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, not_lt] at hbig
    simp only [Slice.length] at hbig; omega
  obtain ⟨⟨r2, s1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨cf2, hcf2, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
    subst hcf2
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t1, n1, rfl, _hr9⟩ := append_spec MI hlaw.octets s _ rec.owner _ ha1
    obtain ⟨hl1, -, rfl, ho1⟩ := _hr9
    have hk : Kept MI s { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t1 } } :=
      {
        records := rfl,
        zones := rfl,
        blocked := rfl,
        sections := rfl,
        records_len := rfl,
        zones_len := rfl,
        blocked_len := rfl,
        octets_len := rfl,
        config := rfl,
        octets := ⟨hmark, by rw [ho1]; exact hmark, by rw [ho1]⟩,
        octets_length := hl1,
        stage := (fun st hst => ⟨st, hst, rfl⟩) }
    exact ⟨good_of_octets MI hg t1 s.octets_len ⟨hmark, by rw [ho1]; exact hmark, by rw [ho1]⟩
      (le_refl _) hl1 hmark, ⟨(fun hr => by cases hr), fun _ _ => hk, hk.grows⟩, Cuts.of_kept MI hg hk⟩
  | Ok at1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
  subst hcf2
  obtain ⟨⟨r3, s2⟩, ha2, h⟩ := bind_eq_ok h
  cases r3 with
  | Err why =>
    change ok (.Err why, { s2 with octets_len := s.octets_len }) = ok (res, s') at h
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk := append_then_err_kept MI hlaw hg rec.owner rec.data at1 why ha1 ha2
    exact ⟨append_then_err MI hlaw hg rec.owner rec.data at1 why ha1 ha2, ⟨(fun hr => by cases hr),
      fun _ _ => hk, hk.grows⟩, Cuts.of_kept MI hg hk⟩
  | Ok at2 =>
  have _hta := two_appends MI hlaw hg rec.owner rec.data at1 at2 ha1 ha2
  have hg2 := _hta.good; have hat1 := _hta.at1_eq; have hat2 := _hta.at2_val; have hn2 := _hta.octets_len_val
  have hf12 := _hta.frame; have hsl1 := _hta.slice_x; have hsl2 := _hta.slice_y; have hlim2 := _hta.octets_len_le
  have hzl2 := _hta.zones_len; have hrl2 := _hta.records_len; have hcf2' := _hta.config_eq
  have hza2 := _hta.arena_zones; have hra2 := _hta.arena_records; have hba2 := _hta.arena_blocked; have hbl2 := _hta.blocked_len
  have hsa2 := _hta.arena_stage; have hsec2 := _hta.arena_sections; have hzrr2 := _hta.zone_rrs; have hd2 := _hta.data_eq
  have hzs2 := _hta.zone_rows; have hrr2 := _hta.record_rows; have hbs2 := _hta.blocked_rows
  have hzo2 := _hta.zone_of; have hshape2 := _hta.server_eq; have hlen2 := _hta.octets_cap
  obtain ⟨⟨b1, s3⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨⟨t3, sc, hs3, hst⟩, hdec⟩ := encodableSound MI hlaw _ _ _ _ _ _ _ _ _ he
  have hg3 : StoreGoodW MI w config s3 := by
    rw [hs3]; exact StoreGoodW.frame MI hg2 t3 s2.arenas.sections sc hst (fun rs h => ⟨rs, h, rfl⟩)
  cases b1 with
  | false =>
    change ok (.Err .Data, { s3 with octets_len := s.octets_len }) = ok (res, s') at h
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hgA := good_of_octets MI hg s2.arenas.octets s.octets_len (s := s) hf12 (le_refl _) hlen2 hmark
    have hgB := StoreGoodW.frame MI hgA t3 s.arenas.sections sc (fun st hs => hst st (hsa2 ▸ hs))
      (fun rs hrs => ⟨rs, hrs, rfl⟩)
    have e : ({ s3 with octets_len := s.octets_len } : responder.Server M Z R B O S X) =
        { ({ s with octets_len := s.octets_len, arenas := { s.arenas with octets := s2.arenas.octets } } :
            responder.Server M Z R B O S X) with
          arenas := { s.arenas with octets := s2.arenas.octets, stage := t3, sections := s.arenas.sections },
          scratch := sc } := by
      rw [hs3]
      conv_lhs => rw [hshape2]
    have ho3' : octetsOf MI { s3 with octets_len := s.octets_len } = octetsOf MI s2 := by rw [hs3]; rfl
    have hk : Kept MI s { s3 with octets_len := s.octets_len } := by
      refine {
        records := ?_,
        zones := ?_,
        blocked := ?_,
        sections := ?_,
        records_len := ?_,
        zones_len := ?_,
        blocked_len := ?_,
        octets_len := rfl,
        config := ?_,
        octets := (by rw [ho3']; exact hf12),
        octets_length := (by rw [ho3']; exact hlen2),
        stage := ?_ }
      · show s3.arenas.records = s.arenas.records; rw [hs3]; exact hra2
      · show s3.arenas.zones = s.arenas.zones; rw [hs3]; exact hza2
      · show s3.arenas.blocked = s.arenas.blocked; rw [hs3]; exact hba2
      · show s3.arenas.sections = s.arenas.sections; rw [hs3]; exact hsec2
      · show s3.records_len = s.records_len; rw [hs3]; exact hrl2
      · show s3.zones_len = s.zones_len; rw [hs3]; exact hzl2
      · show s3.blocked_len = s.blocked_len; rw [hs3]; exact hbl2
      · show s3.config = s.config; rw [hs3]; exact hcf2'
      · intro st0 hst0
        show ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s3.arenas.stage = ok st' ∧ _
        rw [hs3]; exact hst st0 (by rw [hsa2]; exact hst0)
    exact ⟨by rw [e]; exact hgB, ⟨(fun hr => by cases hr), fun _ _ => hk, hk.grows⟩, Cuts.of_kept MI hg hk⟩
  | true =>
  change (do
    let self4 ← responder.store.Server.push_row MI s3
      { responder.RecordRow.EMPTY with
        zone := zone, owner := at1, owner_len := Slice.len rec.owner, kind := rec.kind,
        «class» := ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class, ttl := rec.ttl,
        data := at2, data_len := Slice.len rec.data }
    match (generalizing := false) val with
    | none => ok (core.result.Result.Ok (), self4)
    | some other => do
      let self5 ← responder.store.Server.push_row MI self4
        { responder.RecordRow.EMPTY with
          zone := other, owner := at1, owner_len := Slice.len rec.owner, kind := rec.kind,
          «class» := ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class, ttl := rec.ttl,
          data := at2, data_len := Slice.len rec.data }
      ok (core.result.Result.Ok (), self5)) = ok (res, s') at h
  -- the RDATA the encoder accepted, and the new row
  have hdl : at2.val + rec.data.length ≤ (octetsOf MI s2).length := by
    have := hlim2; rw [hn2] at this; rw [hat2]; omega
  have hownl : rec.owner.length = n.flat.length := by
    have := congrArg List.length hf.flat; simpa [wireOf] using this
  have hosl : Dns.slice (octetsOf MI s2) at1.val (Slice.len rec.owner).val = n.flat := by
    rw [hat1, ← hf.flat]; simpa using hsl1
  have hob : at1.val + (Slice.len rec.owner).val ≤ (octetsOf MI s2).length := by
    have := hlim2; rw [hn2] at this; rw [hat1]; simp only [Slice.len_val]; omega
  have hom : (octetsOf MI s2).length + 32 ≤ Usize.max := by
    obtain ⟨sec, st, _har⟩ := hg2.sizes.arenas
    have hle := _har.stage_room; have hmax := _har.stage_max
    omega
  obtain ⟨rd, tbl, hdec1, _hr8⟩ := hdec rfl (by simpa using hdl) n hf.valid
    (by simpa using hownl) hosl hob hom
  obtain ⟨hfl1, hrdl⟩ := _hr8
  have ho3 : octetsOf MI s3 = octetsOf MI s2 := by rw [hs3]; rfl
  have hol3 : s3.octets_len = s2.octets_len := by rw [hs3]
  have hzs3 : DnsResponderRun.zoneRows MI s3 = DnsResponderRun.zoneRows MI s := by
    rw [hs3]; exact hzs2
  have hrr3 : recordRows MI s3 = recordRows MI s := by rw [hs3]; exact hrr2
  have hbs3 : blockedRows MI s3 = blockedRows MI s := by rw [hs3]; exact hbs2
  have hrl3 : s3.records_len = s.records_len := by rw [hs3]; exact hrl2
  have hra3 : s3.arenas.records = s.arenas.records := by rw [hs3]; exact hra2
  have hd3 : dataOf MI s3 = dataOf MI s := by
    rw [← hd2]; simp only [dataOf]; rw [hs3]; rfl
  have hzrr3 : ∀ z, zoneRRs MI s3 z = zoneRRs MI s z := by
    intro z; rw [← hzrr2 z]; simp only [zoneRRs]; rw [hs3]; rfl
  have hzo3 : ∀ z zr, zr ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s3 z zr = zoneOf MI s z zr := by
    intro z zr hm; rw [← hzo2 z zr hm]; simp only [zoneOf]; rw [hs3]; rfl
  set zr := (DnsResponderRun.zoneRows MI s)[zone.val]'hzl with hzrdef
  set row1 : responder.RecordRow := { responder.RecordRow.EMPTY with
                                      zone := zone, owner := at1, owner_len := Slice.len rec.owner,
                                      kind := rec.kind, «class» := zr.class, ttl := rec.ttl,
                                      data := at2, data_len := Slice.len rec.data } with hrow1
  set x1 : Dns.RR := {
    «name» := n,
    type := fin16 rec.kind,
    rclass := fin16 zr.class,
    ttlRaw := fin32 rec.ttl,
    rdata := rd } with hx1
  have hrowok : RowOk (octetsOf MI s3) s3.octets_len.val (DnsResponderRun.zoneRows MI s3) row1 x1 := by
    rw [ho3, hol3, hzs3]
    refine new_rowOk row1 n rd tbl hf.valid ?_ (by show (Slice.len rec.owner).val = _; simpa using hownl)
      ?_ ?_ ?_ ?_ ?_ hf.ttlOk hf.kindOk.1
      (by show (Slice.len rec.data).val < 2 ^ 16; simpa using hrdl)
    · show Dns.slice (octetsOf MI s2) at1.val (Slice.len rec.owner).val = n.flat
      rw [hat1, ← hf.flat]; simpa using hsl1
    · show at1.val + (Slice.len rec.owner).val ≤ s2.octets_len.val
      rw [hat1, hn2]; simp
    · show Dns.decodeRData (octetsOf MI s2) false [] (Dns.rdataFormat rec.kind.val zr.class.val) at2.val
        (at2.val + (Slice.len rec.data).val) = .ok (rd, tbl)
      simpa using hdec1
    · show Dns.slice (octetsOf MI s2) at2.val (Slice.len rec.data).val = Dns.flatRData rd
      simpa using hfl1
    · show at2.val + (Slice.len rec.data).val ≤ s2.octets_len.val
      rw [hn2, hat2]; simp
    · show ((DnsResponderRun.zoneRows MI s)[zone.val]?).map responder.ZoneRow.class = some zr.class
      rw [List.getElem?_eq_getElem hzl]; rfl
  have hroomn : 1 ≤ room.val := by rcases hroomv with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hroom3 : s3.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s3.arenas.records).length := by
    rw [hrl3, hra3]; omega
  have hnew1 : NewRR (zoneRRs MI s3 row1.zone.val) x1 := by
    rw [hzrr3]
    exact newRR_of_rules MI zone n rec.kind hf.rules hf.kindOk.2 x1 rfl rfl
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  have hzorig : ∀ (z : Nat) (q : responder.ZoneRow) (m : Dns.Name),
      NameAt (octetsOf MI s) s.octets_len.val q.origin.val q.origin_len.val m →
      (zoneOf MI s z q).1.origin = m := by
    intro z q m hm; simp only [zoneOf, nameAt_of hm]; rfl
  have hb1 : ∀ (hz' : row1.zone.val < (DnsResponderRun.zoneRows MI s3).length),
      Dns.Name.AtOrBelow x1.name
        (zoneOf MI s3 row1.zone.val ((DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz')).1.origin := by
    intro hz'
    have : (DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz' = zr := by simp only [hzs3]; rfl
    rw [this, hzo3 _ _ (List.getElem_mem hzl), hzorig _ _ _ hon]
    exact hf.inZone hzl on hon
  -- one TTL per RRSet
  obtain ⟨cover, hcov, httlf⟩ := hf.ttls hzl
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hdata : wireOf rec.data.val = Dns.flatRData rd := by
    have h2 := hsl2; simp only [Slice.length] at h2; rw [← h2]; simpa using hfl1
  have hfits1 : Dns.Wire.RData.Fits (Dns.rdataFormat rec.kind.val zr.class.val) rd :=
    DnsEncFlat.decodeRData_fits _ false _ hdec1 (by omega) (by simpa using hdl)
  -- `held` said no: the zone holds no copy of the new RR
  have hnew : ∀ y ∈ zoneRRs MI s zone.val, ¬ Dns.SameRR y x1 := by
    intro y hy
    obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI s zone.val y).mp hy
    exact held_false MI hlaw hg zone rec.owner rec.kind rec.data n hf.valid hf.flat x1 (eqv_refl _) rfl
      zr.class hfits1 hdata (fun _ => rfl) (s.records_len.val + 1) 0#usize (by omega) hb j hj (Nat.zero_le _)
      y hjr (UScalar.eq_of_val_eq hjz)
  have httl1 : ∀ a ∈ (dataOf MI s).held, Dns.SameRRSet a x1 → a.ttlRaw = x1.ttlRaw := by
    intro a ha hab
    obtain ⟨j, hj, a', ⟨ha', rfl⟩⟩ : ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ a',
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some a' ∧ a' = a := by
      obtain ⟨j, hj, y, _hr7⟩ := (held_iff MI s (fun y => y = a)).mp ⟨a, ha, rfl⟩
      obtain ⟨hy, he⟩ := _hr7
      exact ⟨j, hj, y, ⟨hy, he⟩⟩
    obtain ⟨-, hrw⟩ := hg.rows _ (List.getElem_mem hj)
    have hrw' := hg.rows _ (List.getElem_mem hj)
    obtain ⟨y, hy⟩ := hrw'
    rw [hy.rr, Option.some.injEq] at ha'
    subst ha'
    obtain ⟨hyt, hyc, hyttl⟩ := rrOf_fields hy.rr
    obtain ⟨hn', hc', ht', _hr6⟩ := hab; obtain ⟨hcv', -⟩ := _hr6
    have hk : ((recordRows MI s)[j]'hj).kind = rec.kind := fin16_inj (by rw [← hyt]; exact ht')
    have hc : ((recordRows MI s)[j]'hj).class = zr.class := fin16_inj (by rw [← hyc]; exact hc')
    rw [hyttl]
    refine congrArg fin32 (httlf j hj y hy.rr hc hk hn' (fun oc' hoc' => ?_))
    rw [hoc, ok.injEq] at hoc'
    subst hoc'
    have hfy : Dns.Wire.RData.Fits (Dns.rdataFormat rec.kind.val zr.class.val) y.rdata := by
      have hrr := hy.rr
      unfold rrOf at hrr
      split at hrr
      · rename_i nn dd tt hnn hdd
        simp only [Option.some.injEq] at hrr
        rw [← hrr]
        rw [hk, hc] at hdd
        have hdl' := hy.data
        exact DnsEncFlat.decodeRData_fits _ false _ hdd (by omega) (by have := hg.sizes.octets; omega)
      · cases hrr
    have hat : Dns.Wire.At (wireOf oc.val) ((recordRows MI s)[j]'hj).data.val (Dns.flatRData y.rdata) := by
      rw [← hov]; exact at_of_slice hy.flat
    rw [covered_eq rec.kind zr.class oc rec.data _ y x1 (by rw [hyt, hk]) rfl hfy hfits1 hat hdata hcv']
    exact hcov
  have hblk1 : ∀ br ∈ blockedRows MI s3, ∀ m,
      NameAt (octetsOf MI s3) s3.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x1.name m := by
    intro br hbr m hm
    rw [hbs3] at hbr
    obtain ⟨m0, hm0, -⟩ := hg.blocked br hbr
    have hm0' := nameAt_frame hm0 hf12 (by omega : s.octets_len.val ≤ s2.octets_len.val)
    rw [ho3, hol3] at hm
    rw [nameAt_unique hm hm0']
    exact hf.notBlocked br hbr m0 hm0
  have hds1 : ∀ (hz' : row1.zone.val < (DnsResponderRun.zoneRows MI s3).length),
      NewDS (zoneOf MI s3 row1.zone.val ((DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz')).1.origin
        (zoneRRs MI s3 row1.zone.val) x1 := by
    intro hz'
    have : (DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz' = zr := by simp only [hzs3]; rfl
    rw [this, hzo3 _ _ (List.getElem_mem hzl), hzorig _ _ _ hon, hzrr3]
    obtain ⟨hd1, hd2⟩ := hds0 hzl on hon
    exact ⟨fun h43 => hd1 (by rw [← fin16_val]; exact h43),
      fun hns hb hne => hd2 (by rw [← fin16_val]; exact hns) hb hne⟩
  obtain ⟨s4, hp4, h⟩ := bind_eq_ok h
  have hg4 := good_push_row MI hlaw hg3 row1 x1 hrowok hroom3 hnew1 hb1
    (by rw [hd3]; exact httl1) hblk1 hds1 hp4
  have hzrr4' := (push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4).zone_rrs
  obtain ⟨t4, i4', hs4, _hr5⟩ := push_row_spec MI hlaw s3 s4 row1 hroom3 hp4; obtain ⟨-, -, -⟩ := _hr5
  have hgr4 : Grows MI s s4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs4]; show s3.arenas.zones = _; rw [hs3]; exact hza2
    · rw [hs4]; show s3.zones_len = _; rw [hs3]; exact hzl2
    · rw [show octetsOf MI s4 = octetsOf MI s2 by rw [hs4, hs3]; rfl]; exact hf12
    · rw [hs4]; show s.octets_len.val ≤ s3.octets_len.val; rw [hs3, hn2]; omega
  have hx4 : x1 ∈ zoneRRs MI s4 zone.val := by
    rw [hzrr4' zone.val, ite_t rfl]; exact List.mem_append_right _ (List.mem_singleton_self _)
  cases val with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcuts : Cuts MI s → Cuts MI s4 := by
      intro hc
      have _hpv4 := push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
      have hzs4 := _hpv4.zone_rows; have hzrr4 := _hpv4.zone_rrs; have hzo4 := _hpv4.zone_origin
      have hz4 : DnsResponderRun.zoneRows MI s4 = DnsResponderRun.zoneRows MI s := by rw [hzs4, hzs3]
      have ho4 : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s →
          (zoneOf MI s4 k zr).1.origin = (zoneOf MI s k zr).1.origin := by
        intro k zr hm; rw [hzo4 k zr, hzo3 k zr hm]
      have hrrs : ∀ k, zoneRRs MI s4 k = zoneRRs MI s k ++ (if zone.val = k then [x1] else []) := by
        intro k
        have e := hzrr4 k
        rw [hzrr3 k] at e
        exact e
      obtain ⟨horg, -⟩ := orgOf_push MI hz4 ho4
      have hB := base_of MI hg
      have hoz : orgOf MI s zone.val = on := orgOf_nameAt MI s hzl hon
      have hxc : x1.rclass = clOf MI s zone.val := (clOf_eq MI s hzl).symm
      have hxb : Dns.Name.AtOrBelow x1.name (orgOf MI s zone.val) := by
        rw [hoz]; exact hf.inZone hzl on hon
      have hshare : DnsResponderStoreShare.Share (DnsResponderRun.zoneRows MI s).length (orgOf MI s)
          (clOf MI s) (zoneRRs MI s4) := by
        rcases cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat none hr1 with
          ⟨hmax, hdel⟩ | ⟨hk43, b, hb, ⟨hbz, hcb, hnb, ⟨y, hy, hyt, hye⟩⟩⟩
        · refine DnsResponderStoreShare.Share.add_own hB hc.share hzl x1 _ hrrs hxc hxb hmax ?_ ?_
          · intro hxt hxe
            have hk : rec.kind = responder.store.NS := by
              apply UScalar.eq_of_val_eq
              have h1 : (fin16 rec.kind).val = 2 := hxt
              rw [fin16_val] at h1
              rw [h1, NS_val]
            exact hdel hk hxe
          · intro hxt hxe
            have hds := (base_of MI hg4).dsOff zone.val (by rw [hz4]; exact hzl) x1 hx4 hxt
            rw [horg] at hds
            exact hds hxe
        · refine DnsResponderStoreShare.Share.add_ds hB hc.share hzl hb hbz hcb x1 _ hrrs hxc ?_ hnb y hy hye
          show (fin16 rec.kind).val = 43
          rw [fin16_val, hk43, DS_val]
      refine cuts_push MI hc hz4 ho4 hshare (fun k r hr => by rw [hrrs k]; exact List.mem_append_left _ hr)
        (fun k hk => ?_)
      rw [hrrs k]
      by_cases hzk : zone.val = k
      · subst hzk
        rw [ite_t rfl, List.pairwise_append]
        exact ⟨hc.nodup _ hk, List.pairwise_singleton _ _,
          fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hnew a ha⟩
      · rw [ite_f hzk, List.append_nil]; exact hc.nodup k hk
    exact ⟨hg4, ⟨fun _ => ⟨n, hf.valid, hf.flat, ⟨x1, hx4, rfl, eqv_refl _⟩⟩, (fun e he => by cases he),
      hgr4⟩, hcuts⟩
  | some other =>
  obtain ⟨s5, hp5, h⟩ := bind_eq_ok h
  rw [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hkns, hne, hzl', _hr4⟩ := cut_partner_spec MI hlaw hg zone hz rec.owner rec.kind n
    hf.valid hf.flat other hr1
  obtain ⟨hol, hocls, hcase⟩ := _hr4
  have _hpv4 := push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
  have ho4 := _hpv4.octets; have hzs4 := _hpv4.zone_rows; have hbs4 := _hpv4.blocked_rows
  have hol4 := _hpv4.octets_len; have hrl4 := _hpv4.records_len; have hlen4 := _hpv4.records_cap
  have hzrr4 := _hpv4.zone_rrs; have hheld4 := _hpv4.held
  set row2 : responder.RecordRow := { responder.RecordRow.EMPTY with
                                      zone := other, owner := at1, owner_len := Slice.len rec.owner,
                                      kind := rec.kind, «class» := zr.class, ttl := rec.ttl,
                                      data := at2, data_len := Slice.len rec.data } with hrow2
  have hrowok2 : RowOk (octetsOf MI s4) s4.octets_len.val (DnsResponderRun.zoneRows MI s4) row2 x1 := by
    rw [ho4, hol4, hzs4]
    refine {
      rr := hrowok.rr,
      owner := hrowok.owner,
      data := hrowok.data,
      flat := hrowok.flat,
      zone := ?_,
      ttl := hrowok.ttl,
      kind := hrowok.kind,
      rdlen := hrowok.rdlen }
    rw [hzs3]
    show ((DnsResponderRun.zoneRows MI s)[other.val]?).map responder.ZoneRow.class = some zr.class
    rw [List.getElem?_eq_getElem hol]; simp only [Option.map_some, Option.some.injEq]
    exact hocls
  have hroom4 : s4.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s4.arenas.records).length := by
    rw [hrl4, hlen4, hrl3, hra3]
    rcases hroomv with ⟨h1, -⟩ | ⟨-, h2⟩
    · cases h1
    · omega
  have hzo_rules := hg.zones (zoneOf MI s other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)) (by
    simp only [dataOf, List.mem_map]
    exact ⟨(_, other.val), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hol]), rfl⟩)
  obtain ⟨ono, hono⟩ := (hg.zoneRowsOk other.val hol).origin
  have hoorig := hzorig other.val _ ono hono
  have hzrr_o : zoneRRs MI s4 other.val = zoneRRs MI s other.val := by
    rw [hzrr4, hzrr3]
    have : ¬ row1.zone.val = other.val := fun he => hne (UScalar.eq_of_val_eq he).symm
    rw [ite_f this, List.append_nil]
  have hcase' : Dns.Name.Equiv ono x1.name ∨
      ∃ y ∈ zoneRRs MI s other.val, y.type.val = 2 ∧ Dns.Name.Equiv y.name x1.name := by
    rcases hcase with ⟨on', hon', he⟩ | ⟨j, hj, y, ⟨hy, hjz, hjk, he⟩⟩
    · left; rw [nameAt_unique hono hon']; exact he
    · right
      refine ⟨y, (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz], hy⟩, ?_, he⟩
      rw [(rrOf_fields hy).1, fin16_val]; beta_reduce at hjk; rw [hjk, NS_val]
  have hrules_o : RulesSans ⟨ono, cutsOf ono (zoneRRs MI s other.val)⟩
      (fin16 ((DnsResponderRun.zoneRows MI s)[other.val]'hol).class) (zoneRRs MI s other.val) := by
    have := hzo_rules; simp only [zoneOf] at this; rw [← hoorig]; exact this
  have hx1t : x1.type.val = 2 := by
    show (fin16 rec.kind).val = 2; rw [fin16_val, hkns, NS_val]
  have hnew2 : NewRR (zoneRRs MI s4 row2.zone.val) x1 := by
    show NewRR (zoneRRs MI s4 other.val) x1
    rw [hzrr_o]
    exact newRR_ns ono _ _ hrules_o x1 hx1t hcase'
  have hb2 : ∀ (hz' : row2.zone.val < (DnsResponderRun.zoneRows MI s4).length),
      Dns.Name.AtOrBelow x1.name
        (zoneOf MI s4 row2.zone.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin := by
    intro hz'
    have e1 : (DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz' =
        (DnsResponderRun.zoneRows MI s)[other.val]'hol := by simp only [hzs4, hzs3]; rfl
    have e2 : (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin =
        (zoneOf MI s other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin := by
      simp only [zoneOf, ho4]
      have := hzo3 other.val _ (List.getElem_mem hol)
      simp only [zoneOf] at this
      exact congrArg (fun p => p.1.origin) this
    show Dns.Name.AtOrBelow x1.name
      (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin
    rw [e1, e2, hoorig]
    rcases hcase' with he | ⟨y, hy, -, he⟩
    · exact below_of_eqv (eqv_symm he)
    · exact below_congr he (eqv_refl _) (hrules_o.in_zone y hy).2
  have httl2 : ∀ a ∈ (dataOf MI s4).held, Dns.SameRRSet a x1 → a.ttlRaw = x1.ttlRaw := by
    intro a ha hab
    rw [hheld4, hd3, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact httl1 a ha hab
    · rfl
  have hblk2 : ∀ br ∈ blockedRows MI s4, ∀ m,
      NameAt (octetsOf MI s4) s4.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x1.name m := by
    intro br hbr m hm
    rw [hbs4] at hbr; rw [ho4, hol4] at hm
    exact hblk1 br hbr m hm
  have hds2 : ∀ (hz' : row2.zone.val < (DnsResponderRun.zoneRows MI s4).length),
      NewDS (zoneOf MI s4 row2.zone.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin
        (zoneRRs MI s4 row2.zone.val) x1 := by
    intro hz'
    have e1 : (DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz' =
        (DnsResponderRun.zoneRows MI s)[other.val]'hol := by simp only [hzs4, hzs3]; rfl
    have e2 : (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin =
        (zoneOf MI s other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin := by
      simp only [zoneOf, ho4]
      have := hzo3 other.val _ (List.getElem_mem hol)
      simp only [zoneOf] at this
      exact congrArg (fun p => p.1.origin) this
    show NewDS (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin
      (zoneRRs MI s4 other.val) x1
    rw [e1, e2, hoorig, hzrr_o]
    exact newDS_ns ono _ _ hrules_o x1 hx1t hcase'
  have hg5 := good_push_row MI hlaw hg4 row2 x1 hrowok2 hroom4 hnew2 hb2 httl2 hblk2 hds2 hp5
  have hzrr5 := (push_view MI hlaw s4 s5 row2 x1 hrowok2.rr hroom4 hp5).zone_rrs
  obtain ⟨t5, i5', hs5, _hr3⟩ := push_row_spec MI hlaw s4 s5 row2 hroom4 hp5; obtain ⟨-, -, -⟩ := _hr3
  have hgr5 : Grows MI s s5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs5]; exact hgr4.zones
    · rw [hs5]; exact hgr4.zones_len
    · rw [show octetsOf MI s5 = octetsOf MI s4 by rw [hs5]; rfl]; exact hgr4.octets
    · rw [hs5]; exact hgr4.mark
  refine ⟨hg5, ⟨fun _ => ⟨n, hf.valid, hf.flat, ⟨x1, ?_, rfl, eqv_refl _⟩⟩, (fun e he => by cases he), hgr5⟩,
    ?_⟩
  · rw [hzrr5 zone.val]; exact List.mem_append_left _ hx4
  · intro hc
    have _hpv5 := push_view MI hlaw s4 s5 row2 x1 hrowok2.rr hroom4 hp5
    have hzs5 := _hpv5.zone_rows; have hzrr5' := _hpv5.zone_rrs; have hzo5 := _hpv5.zone_origin
    have _hpv4 := push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
    have hzs4' := _hpv4.zone_rows; have hzrr4' := _hpv4.zone_rrs; have hzo4 := _hpv4.zone_origin
    have hz5 : DnsResponderRun.zoneRows MI s5 = DnsResponderRun.zoneRows MI s := by rw [hzs5, hzs4', hzs3]
    have ho5 : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s →
        (zoneOf MI s5 k zr).1.origin = (zoneOf MI s k zr).1.origin := by
      intro k zr hm; rw [hzo5 k zr, hzo4 k zr, hzo3 k zr hm]
    have hrrs : ∀ k, zoneRRs MI s5 k =
        zoneRRs MI s k ++ (if zone.val = k then [x1] else []) ++ (if other.val = k then [x1] else []) := by
      intro k
      have e := hzrr5' k
      rw [hzrr4' k, hzrr3 k] at e
      exact e
    have hB := base_of MI hg
    have hxc : x1.rclass = clOf MI s zone.val := (clOf_eq MI s hzl).symm
    have hshare : DnsResponderStoreShare.Share (DnsResponderRun.zoneRows MI s).length (orgOf MI s)
        (clOf MI s) (zoneRRs MI s5) := by
      obtain ⟨_, hol', hoz', _hr2⟩ := cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n
        hf.valid hf.flat (some other) hr1
      obtain ⟨hcl', hcase2⟩ := _hr2
      rcases hcase2 with ⟨hnz, y, hy, ⟨hyt, hye⟩⟩ | ⟨hno, y, hy, ⟨hyt, hye⟩⟩
      · exact DnsResponderStoreShare.Share.add_pair hB hc.share hzl hol' (Ne.symm hoz') hcl'.symm
          (Or.inl ⟨rfl, rfl⟩) x1 _ hrrs hxc hx1t hnz y hy hyt hye
      · exact DnsResponderStoreShare.Share.add_pair hB hc.share hol' hzl hoz' hcl'
          (Or.inr ⟨rfl, rfl⟩) x1 _ hrrs (hxc.trans hcl'.symm) hx1t hno y hy hyt hye
    -- the other zone holds no copy either: one would have a copy in `zone` (`Share`)
    have hnew2 : ∀ y ∈ zoneRRs MI s other.val, ¬ Dns.SameRR y x1 := by
      intro y hy hyx
      obtain ⟨_, hol', hoz', _hr1⟩ := cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n
        hf.valid hf.flat (some other) hr1
      obtain ⟨hcl', hcase2⟩ := _hr1
      have hyt : y.type.val = Dns.RRType.ns := by rw [hyx.1.2.2.1]; exact hx1t
      rcases hcase2 with ⟨hnz, y', hy', ⟨hyt', hye'⟩⟩ | ⟨hno, y', hy', ⟨hyt', hye'⟩⟩
      · obtain ⟨c, hc', hcy⟩ := hc.share.mirror zone.val other.val hzl hol' hoz' y hy hyt
          (by rw [hyx.1.2.1, hxc]) (eqv_trans hyx.1.1 hnz)
        exact hnew c hc' (DnsResponderLookupSets.sameRR_trans hcy hyx)
      · have hyc' := (hB.inZone zone.val hzl y' hy').1
        have hs : Dns.SameRRSet y' y := DnsResponderStoreShare.sameSet_ns hyt' hyt
          (eqv_trans hye' (eqv_symm hyx.1.1)) (by rw [hyc', hyx.1.2.1, hxc])
        obtain ⟨-, c, hc', hcy⟩ := hc.share.rrsets zone.val other.val hzl hol' (Ne.symm hoz') y' hy' y hy hs
        exact hnew c hc' (DnsResponderLookupSets.sameRR_trans hcy hyx)
    have hzo : zone.val ≠ other.val := fun he => hne (UScalar.eq_of_val_eq he).symm
    refine cuts_push MI hc hz5 ho5 hshare
      (fun k r hr => by rw [hrrs k, List.append_assoc]; exact List.mem_append_left _ hr) (fun k hk => ?_)
    rw [hrrs k]
    by_cases hzk : zone.val = k
    · subst hzk
      rw [ite_t rfl, ite_f (Ne.symm hzo), List.append_nil, List.pairwise_append]
      exact ⟨hc.nodup _ hk, List.pairwise_singleton _ _,
        fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hnew a ha⟩
    · rw [ite_f hzk, List.append_nil]
      by_cases hok : other.val = k
      · subst hok
        rw [ite_t rfl, List.pairwise_append]
        exact ⟨hc.nodup _ hk, List.pairwise_singleton _ _,
          fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hnew2 a ha⟩
      · rw [ite_f hok, List.append_nil]; exact hc.nodup k hk


/-- `add_record` keeps the invariant. -/
theorem add_record_good (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (zone : Usize) (rec : responder.store.Data) (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.add_record MI s zone rec = ok (res, s')) : StoreGood MI config s' :=
  have hr := add_record_goodW MI hlaw (hg.toW MI none) zone rec res h
  StoreGood.ofCuts MI hr.1 (fun _ _ h => by cases h) (hr.2.2 (Cuts.of_good MI hg))
end AddRecord


end DnsResponderStore
