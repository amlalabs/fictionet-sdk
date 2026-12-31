import DnsEngine.Lemmas.Responder.Store.AddRecord1
import DnsEngine.Lemmas.Responder.Store.CutPartner
import DnsEngine.Lemmas.Responder.Store.HeldTtl
import DnsEngine.Lemmas.Responder.Store.Marks
import DnsEngine.Lemmas.Responder.Store.Stage
import DnsEngine.Effect.Responder.Store.AddRecord

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Store

namespace DnsResponderStore

section AddRecord
variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `add_record` refused because the encoder does not write the record back:
the mark set back, nothing read changed. -/
theorem add_record_not_encodable (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s2 s3 : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (rec : DnsEffect.Responder.Store.StagedRecord)
    {at1 at2 : Usize} {cls : U16}
    (appended : DnsEffect.Responder.Store.AddRecord.Appended MI s rec at1 at2 s2)
    (he : responder.store.Server.encodable MI s2 at1 (Slice.len rec.owner) rec.kind cls at2
      (Slice.len rec.data) = ok (false, s3)) :
    StoreGoodW MI w config { s3 with octets_len := s.octets_len } ∧
      Kept MI s { s3 with octets_len := s.octets_len } := by
  have hmark := hg.sizes.octets
  cases appended with
  | mk ha1 ha2 =>
  have _hta := two_appends MI hlaw hg rec.owner rec.data at1 at2 ha1 ha2
  have hg2 := _hta.good; have hat1 := _hta.at1_eq; have hat2 := _hta.at2_val; have hn2 := _hta.octets_len_val
  have hf12 := _hta.frame; have hsl1 := _hta.slice_x; have hsl2 := _hta.slice_y; have hlim2 := _hta.octets_len_le
  have hzl2 := _hta.zones_len; have hrl2 := _hta.records_len; have hcf2' := _hta.config_eq
  have hza2 := _hta.arena_zones; have hra2 := _hta.arena_records; have hba2 := _hta.arena_blocked; have hbl2 := _hta.blocked_len
  have hsa2 := _hta.arena_stage; have hsec2 := _hta.arena_sections; have hzrr2 := _hta.zone_rrs; have hd2 := _hta.data_eq
  have hzs2 := _hta.zone_rows; have hrr2 := _hta.record_rows; have hbs2 := _hta.blocked_rows
  have hzo2 := _hta.zone_of; have hshape2 := _hta.server_eq; have hlen2 := _hta.octets_cap
  have heo := encodableSound MI hlaw _ _ _ _ _ _ _ _ _ he
  obtain ⟨t3, sc, hs3, hst⟩ := heo.writes
  have hdec := heo.decodes
  have hg3 : StoreGoodW MI w config s3 := by
    rw [hs3]; exact StoreGoodW.frame MI hg2 t3 s2.arenas.sections sc hst (fun rs h => ⟨rs, h, rfl⟩)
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
  exact ⟨by rw [e]; exact hgB, hk⟩

/-- What `add_staged` leaves once the new record's rows are in the zones `zs`, its owner at `at_`, before `mark_cut` sets the marks. -/
structure RecordPushed (w : Option Nat) (config : responder.Config) (s s' : responder.Server M Z R B O S X) (zone : Usize)
    (rec : DnsEffect.Responder.Store.StagedRecord) (n : Dns.Name) (at_ : Usize) (zs : List Nat) : Prop where
  good : StoreGoodW MI w config s'
  out : AddOut MI s s' zone n rec.kind rec.ttl (wireOf rec.data.val) (.Ok ())
  cuts : Cuts MI s → Cuts MI s'
  named : NameAt (octetsOf MI s') s'.octets_len.val at_.val (Slice.len rec.owner).val n
  inUse : ∀ z ∈ zs, z < (zoneRows MI s').length
  marked : MarkedBut MI w n zs s'

/-- `mark_cut` sets the marks in the first of the zones. -/
theorem RecordPushed.mark (hlaw : DnsResponderArena.MemoryLawful MI) {w : Option Nat} {config : responder.Config}
    {s s' t : responder.Server M Z R B O S X} {zone z at_ : Usize} {rec : DnsEffect.Responder.Store.StagedRecord} {n : Dns.Name} {zs : List Nat}
    (pushed : RecordPushed MI w config s s' zone rec n at_ (z.val :: zs)) (h : responder.store.Server.mark_cut MI s' z at_ = ok t) :
    RecordPushed MI w config s t zone rec n at_ zs := by
  have ⟨same, marked⟩ := mark_cut_spec hlaw pushed.good (pushed.inUse z.val (by simp)) pushed.named pushed.marked h
  have good := same.good pushed.good
  have out := pushed.out.remarked same
  have cuts := fun cuts => (pushed.cuts cuts).of_view MI same.view
  obtain ⟨_, rfl⟩ := same.kept
  exact { good, out, cuts, named := pushed.named, inUse := fun z mem => pushed.inUse z (List.mem_cons_of_mem _ mem), marked }

/-- `add_record` adding the record: its row in zone `zone`, and at a cut held
on both sides a copy in the other zone. -/
theorem add_record_added (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (marked : MarkedW MI w s) (zone : Usize) (rec : DnsEffect.Responder.Store.StagedRecord)
    {n : Dns.Name} (hv : n.Valid) (hx : wireOf rec.owner.val = n.flat) {zr : responder.ZoneRow}
    {val : Option Usize} {at1 at2 : Usize}
    {s2 s3 s4 : responder.Server M Z R B O S X} {row1 : responder.RecordRow}
    (checked : DnsEffect.Responder.Store.AddRecord.Checked MI s zone rec zr val)
    (fits : DnsEffect.Responder.Store.AddRecord.Fits MI s zone rec val)
    (appended : DnsEffect.Responder.Store.AddRecord.Appended MI s rec at1 at2 s2)
    (he : responder.store.Server.encodable MI s2 at1 (Slice.len rec.owner) rec.kind zr.class at2
      (Slice.len rec.data) = ok (true, s3))
    (fields : DnsEffect.Responder.Store.AddRecord.RowFields row1 zone at1 (Slice.len rec.owner)
      rec.kind zr.class rec.ttl at2 (Slice.len rec.data))
    (hp4 : responder.store.Server.push_row MI s3 row1 = ok s4)
    (tail : ∀ other, val = some other →
      responder.store.Server.push_row MI s4 { row1 with zone := other } = ok s')
    (last : val = none → s' = s4) :
    RecordPushed MI w config s s' zone rec n at1 (val.toList.map UScalar.val ++ [zone.val]) := by
  have hmark := hg.sizes.octets
  match checked with
  | .mk (held := hzz) (read := read) (checks := hr0) (partner := hr1) (cuts := hdel) .. =>
  match fits with
  | .mk (n := i) (rows := sl) (new := hb) (need := hi) (view := hsl) (room := hbig) =>
  cases appended with
  | mk ha1 ha2 =>
  have hz : zone.val < s.zones_len.val := by
    simp only [ge_iff_le, UScalar.le_equiv, not_le] at hzz; exact hzz
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  rw [hzr, ok.injEq] at read
  subst read
  have hf := record_ok_spec MI hlaw hg zone hz rec.owner rec.kind rec.ttl rec.data hv hx hr0
  have hds0 := delegation_ok_spec MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat hdel
  have hroomv : (val = none ∧ (DnsEffect.Responder.Store.AddRecord.room val).val = 1) ∨ (val ≠ none ∧ (DnsEffect.Responder.Store.AddRecord.room val).val = 2) := by
    cases val
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by simp, rfl⟩
  have hiv := add_val hi
  have hsll := listOf_ok _ _ _ hsl
  have hfit : s.records_len.val + (DnsEffect.Responder.Store.AddRecord.room val).val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
    rw [hsll]; simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, not_lt] at hbig
    simp only [Slice.length] at hbig; omega
  have _hta := two_appends MI hlaw hg rec.owner rec.data at1 at2 ha1 ha2
  have hg2 := _hta.good; have hat1 := _hta.at1_eq; have hat2 := _hta.at2_val; have hn2 := _hta.octets_len_val
  have hf12 := _hta.frame; have hsl1 := _hta.slice_x; have hsl2 := _hta.slice_y; have hlim2 := _hta.octets_len_le
  have hzl2 := _hta.zones_len; have hrl2 := _hta.records_len; have hcf2' := _hta.config_eq
  have hza2 := _hta.arena_zones; have hra2 := _hta.arena_records; have hba2 := _hta.arena_blocked; have hbl2 := _hta.blocked_len
  have hsa2 := _hta.arena_stage; have hsec2 := _hta.arena_sections; have hzrr2 := _hta.zone_rrs; have hd2 := _hta.data_eq
  have hzs2 := _hta.zone_rows; have hrr2 := _hta.record_rows; have hbs2 := _hta.blocked_rows
  have hzo2 := _hta.zone_of; have hshape2 := _hta.server_eq; have hlen2 := _hta.octets_cap
  have heo := encodableSound MI hlaw _ _ _ _ _ _ _ _ _ he
  obtain ⟨t3, sc, hs3, hst⟩ := heo.writes
  have hdec := heo.decodes
  have hg3 : StoreGoodW MI w config s3 := by
    rw [hs3]; exact StoreGoodW.frame MI hg2 t3 s2.arenas.sections sc hst (fun rs h => ⟨rs, h, rfl⟩)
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
  obtain ⟨rd, tbl, hda⟩ := hdec rfl (by simpa using hdl) n hf.valid
    (by simpa using hownl) hosl hob hom
  have hdec1 := hda.decode; have hfl1 := hda.flat; have hrdl := hda.rdlen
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
  set x1 : Dns.RR := {
    «name» := n,
    type := fin16 rec.kind,
    rclass := fin16 zr.class,
    ttlRaw := fin32 rec.ttl,
    rdata := rd } with hx1
  have hrowok : RowOk (octetsOf MI s3) s3.octets_len.val (DnsResponderRun.zoneRows MI s3) row1 x1 := by
    rw [ho3, hol3, hzs3]
    have hnr := new_rowOk (o := octetsOf MI s2) (lim := s2.octets_len.val)
      (zs := DnsResponderRun.zoneRows MI s) row1 n rd tbl hf.valid ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fields.kind_, fields.cls_, fields.ttl_] at hnr; exact hnr
    · rw [fields.owner_, fields.owner_len, hat1, ← hf.flat]; simpa using hsl1
    · rw [fields.owner_len]; simpa using hownl
    · rw [fields.owner_, fields.owner_len, hat1, hn2]; simp
    · rw [fields.kind_, fields.cls_, fields.data_at, fields.data_len]; simpa using hdec1
    · rw [fields.data_at, fields.data_len]; simpa using hfl1
    · rw [fields.data_at, fields.data_len, hn2, hat2]; simp
    · rw [fields.zone_, fields.cls_, List.getElem?_eq_getElem hzl]; rfl
    · rw [fields.ttl_]; exact hf.ttlOk
    · rw [fields.kind_]; exact hf.kindOk.1
    · rw [fields.data_len]; simpa using hrdl
  have hroomn : 1 ≤ (DnsEffect.Responder.Store.AddRecord.room val).val := by rcases hroomv with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hroom3 : s3.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s3.arenas.records).length := by
    rw [hrl3, hra3]; omega
  have hnew1 : NewRR (zoneRRs MI s3 row1.zone.val) x1 := by
    rw [hzrr3, fields.zone_]
    exact newRR_of_rules MI zone n rec.kind (hf.rules hb) hf.kindOk.2 x1 rfl rfl
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  have hzorig : ∀ (z : Nat) (q : responder.ZoneRow) (m : Dns.Name),
      NameAt (octetsOf MI s) s.octets_len.val q.origin.val q.origin_len.val m →
      (zoneOf MI s z q).1.origin = m := by
    intro z q m hm; simp only [zoneOf, nameAt_of hm]; rfl
  have hb1 : ∀ (hz' : row1.zone.val < (DnsResponderRun.zoneRows MI s3).length),
      Dns.Name.AtOrBelow x1.name
        (zoneOf MI s3 row1.zone.val ((DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz')).1.origin := by
    rw [fields.zone_]
    intro hz'
    have : (DnsResponderRun.zoneRows MI s3)[zone.val]'hz' = zr := by simp only [hzs3]; rfl
    rw [this, hzo3 _ _ (List.getElem_mem hzl), hzorig _ _ _ hon]
    exact hf.inZone hzl on hon
  have hdata : wireOf rec.data.val = Dns.flatRData rd := by
    have h2 := hsl2; simp only [Slice.length] at h2; rw [← h2]; simpa using hfl1
  have hfits1 : Dns.Wire.RData.Fits (Dns.rdataFormat rec.kind.val zr.class.val) rd :=
    DnsEncFlat.decodeRData_fits _ false _ hdec1 (by omega) (by simpa using hdl)
  -- `held` said no: the zone holds no copy of the new RR
  have hnew : ∀ y ∈ zoneRRs MI s zone.val, ¬ Dns.SameRR y x1 := by
    intro y hy
    obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI s zone.val y).mp hy
    exact held_false MI hlaw hg zone rec.owner rec.kind rec.data n hf.valid hf.flat x1 (eqv_refl _) rfl
      zr.class hfits1 hdata (fun _ => rfl) hb j hj y hjr (UScalar.eq_of_val_eq hjz)
  have hrec : RecordRR (clOf MI s zone.val) n rec.kind rec.ttl (wireOf rec.data.val) x1 :=
    { owner := rfl, type := rfl, rclass := (clOf_eq MI s hzl).symm, ttlRaw := rfl,
      fits := by rw [clOf_eq MI s hzl, fin16_val]; exact hfits1, flat := hdata }
  have httl1 := held_ttl MI hlaw hg hzl hf hrec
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
    rw [fields.zone_]
    intro hz'
    have : (DnsResponderRun.zoneRows MI s3)[zone.val]'hz' = zr := by simp only [hzs3]; rfl
    rw [this, hzo3 _ _ (List.getElem_mem hzl), hzorig _ _ _ hon, hzrr3]
    obtain ⟨hd1, hd2⟩ := hds0 hzl on hon
    exact ⟨fun h43 => hd1 (by rw [← fin16_val]; exact h43),
      fun hns hb hne => hd2 (by rw [← fin16_val]; exact hns) hb hne⟩
  -- the data is written past the octets in use
  have hapart1 : ∀ a ∈ recordRows MI s3, Apart a row1 := by
    rw [hrr3]
    intro a ha
    obtain ⟨_, old⟩ := hg.rows a ha
    have := old.data
    exact .inr (.inl (by rw [fields.data_at]; omega))
  have hg4 := good_push_row MI hlaw hg3 row1 x1 hrowok hroom3 hnew1 hb1
    (by rw [hd3]; exact httl1) hblk1 hds1 hapart1 hp4
  have _hpv4 := push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
  have hzrr4' := _hpv4.zone_rrs
  have hheld4 := hd3 ▸ _hpv4.held
  have marked4 : MarkedBut MI w n [zone.val] s4 := fields.zone_ ▸ MarkedBut.push (zs := [])
    (markedBut_nil.mpr (Marked.of_frame MI marked hg hzs3 hrr3 (ho3 ▸ hf12))) hg4 (by simp) fields.unmarked _hpv4
  have named4 : NameAt (octetsOf MI s4) s4.octets_len.val at1.val (Slice.len rec.owner).val n := by
    rw [_hpv4.octets, _hpv4.octets_len, ← fields.owner_, ← fields.owner_len]; exact hrowok.owner
  obtain ⟨t4, i4', hs4, pushed4⟩ := push_row_spec MI hlaw s3 s4 row1 hroom3 hp4
  have hgr4 : Grows MI s s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs4]; show s3.arenas.zones = _; rw [hs3]; exact hza2
    · rw [hs4]; show s3.zones_len = _; rw [hs3]; exact hzl2
    · rw [show octetsOf MI s4 = octetsOf MI s2 by rw [hs4, hs3]; rfl]; exact hf12
    · rw [hs4]; show s.octets_len.val ≤ s3.octets_len.val; rw [hs3, hn2]; omega
    · rw [hs4]; show s3.arenas.sections = _; rw [hs3]; exact hsec2
    · have room3 : SameRoom MI s s3 := by rw [hs3]; exact _hta.room.trans MI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hs4]; exact room3.trans MI ⟨rfl, pushed4.length_eq, rfl, rfl, rfl, rfl⟩
  have octets4 : s4.octets_len.val ≤ s.octets_len.val + n.flat.length + (wireOf rec.data.val).length := by
    rw [hs4]
    show s3.octets_len.val ≤ _
    rw [hs3, hn2, hownl]
    simp [wireOf]
  have hx4 : x1 ∈ zoneRRs MI s4 zone.val := by
    rw [hzrr4' zone.val, ite_t (by rw [fields.zone_])]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  cases val with
  | none =>
    have e := last rfl
    subst s'
    have hcuts : Cuts MI s → Cuts MI s4 := by
      intro hc
      have hzs4 := _hpv4.zone_rows; have hzrr4 := _hpv4.zone_rrs; have hzo4 := _hpv4.zone_origin
      have hz4 : DnsResponderRun.zoneRows MI s4 = DnsResponderRun.zoneRows MI s := by rw [hzs4, hzs3]
      have ho4 : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s →
          (zoneOf MI s4 k zr).1.origin = (zoneOf MI s k zr).1.origin := by
        intro k zr hm; rw [hzo4 k zr, hzo3 k zr hm]
      have hrrs : ∀ k, zoneRRs MI s4 k = zoneRRs MI s k ++ (if zone.val = k then [x1] else []) := by
        intro k
        have e := hzrr4 k
        rw [hzrr3 k, fields.zone_] at e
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
          ⟨hmax, hdel⟩ | ⟨hk43, b, hdp⟩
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
        · obtain ⟨y, hy⟩ := hdp.ns
          refine DnsResponderStoreShare.Share.add_ds hB hc.share hzl hdp.lt hdp.ne_zone hdp.class_eq x1 _ hrrs hxc
            ?_ hdp.origin_equiv y hy.mem hy.owner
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
    refine { good := hg4, cuts := hcuts, named := named4, marked := marked4,
             inUse := by simpa [_hpv4.zone_rows, hzs3] using hzl,
             out := { added := fun _ => .added hrec hnew (by rw [hzrr4', hzrr3, ite_t (by rw [fields.zone_])]),
                      took := fun _ => ⟨x1, hrec, by simp [hheld4], by simp [hheld4], x1, by simp [hheld4], sameRR_refl _, rfl⟩,
                      kept := fun e he => (by cases he), grows := hgr4, octets_len := octets4 } }
  | some other =>
  have hp5 := tail other rfl
  generalize s' = s5 at hp5 ⊢
  have hps := cut_partner_spec MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat other hr1
  have hkns := hps.kind_ns; have hne := hps.ne_zone; have hzl' := hps.zone_lt; have hol := hps.other_lt
  have hocls := hps.class_eq; have hcase := hps.place
  have ho4 := _hpv4.octets; have hzs4 := _hpv4.zone_rows; have hbs4 := _hpv4.blocked_rows
  have hol4 := _hpv4.octets_len; have hrl4 := _hpv4.records_len; have hlen4 := _hpv4.records_cap
  have hzrr4 := _hpv4.zone_rrs; have hheld4 := _hpv4.held
  set row2 : responder.RecordRow := { row1 with zone := other } with hrow2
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
    show ((DnsResponderRun.zoneRows MI s)[other.val]?).map responder.ZoneRow.class = some row1.class
    rw [fields.cls_, List.getElem?_eq_getElem hol]; simp only [Option.map_some, Option.some.injEq]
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
    have : ¬ row1.zone.val = other.val := fun he => hne (UScalar.eq_of_val_eq (by rw [fields.zone_] at he; exact he)).symm
    rw [ite_f this, List.append_nil]
  have hcase' : Dns.Name.Equiv ono x1.name ∨
      ∃ y ∈ zoneRRs MI s other.val, y.type.val = 2 ∧ Dns.Name.Equiv y.name x1.name := by
    rcases hcase with ⟨on', hon', he⟩ | ⟨j, y, hm⟩
    · left; rw [nameAt_unique hono hon']; exact he
    · obtain ⟨hjz, hjk, he⟩ := hm.hit
      have hyt : y.type.val = 2 := by
        rw [(rrOf_fields hm.rr).1, fin16_val]; beta_reduce at hjk; rw [hjk, NS_val]
      have hex : ∃ y ∈ zoneRRs MI s other.val, y.type.val = 2 ∧ Dns.Name.Equiv y.name x1.name :=
        ⟨y, (mem_zoneRRs MI s _ y).mpr ⟨j, hm.lt, by rw [hjz], hm.rr⟩, hyt, he⟩
      exact Or.inr hex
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
  have hapart2 : ∀ a ∈ recordRows MI s4, Apart a row2 := fun a ha => (hg4.apart a ha row1 (by
    rw [show recordRows MI s4 = recordRows MI s3 ++ [row1] by rw [hs4]; exact pushed4.rows_eq]; simp)).moved _ _
  have hg5 := good_push_row MI hlaw hg4 row2 x1 hrowok2 hroom4 hnew2 hb2 httl2 hblk2 hds2 hapart2 hp5
  have _hpv5 := push_view MI hlaw s4 s5 row2 x1 hrowok2.rr hroom4 hp5
  have hzrr5 := _hpv5.zone_rrs
  obtain ⟨t5, i5', hs5, pushed5⟩ := push_row_spec MI hlaw s4 s5 row2 hroom4 hp5
  have hgr5 : Grows MI s s5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs5]; exact hgr4.zones
    · rw [hs5]; exact hgr4.zones_len
    · rw [show octetsOf MI s5 = octetsOf MI s4 by rw [hs5]; rfl]; exact hgr4.octets
    · rw [hs5]; exact hgr4.mark
    · rw [hs5]; exact hgr4.sections
    · rw [hs5]; exact hgr4.room.trans MI ⟨rfl, pushed5.length_eq, rfl, rfl, rfl, rfl⟩
  have hheld5 := _hpv5.held
  have hzo : zone.val ≠ other.val := fun he => hne (UScalar.eq_of_val_eq he).symm
  refine {
    good := hg5, cuts := ?_, named := by rw [_hpv5.octets, _hpv5.octets_len]; exact named4
    inUse := by simpa [_hpv5.zone_rows, _hpv4.zone_rows, hzs3] using ⟨hol, hzl⟩
    marked := MarkedBut.push (row := row2) (zs := [zone.val]) marked4 hg5 (by simpa using hzo.symm) fields.unmarked _hpv5
    out := { added := fun _ => .added hrec hnew ?_,
             took := fun _ => ⟨x1, hrec, by simp [hheld5, hheld4, hd3], by simp [hheld5, hheld4, hd3], x1, by simp [hheld5], sameRR_refl _, rfl⟩,
             kept := fun e he => (by cases he), grows := hgr5, octets_len := by rw [hs5]; exact octets4 } }
  · rw [hzrr5, hzrr4', hzrr3, ite_t (by rw [fields.zone_]), ite_f (fun he => hne (UScalar.eq_of_val_eq he)), List.append_nil]
  · intro hc
    have hzs5 := _hpv5.zone_rows; have hzrr5' := _hpv5.zone_rrs; have hzo5 := _hpv5.zone_origin
    have hzs4' := _hpv4.zone_rows; have hzrr4' := _hpv4.zone_rrs; have hzo4 := _hpv4.zone_origin
    have hz5 : DnsResponderRun.zoneRows MI s5 = DnsResponderRun.zoneRows MI s := by rw [hzs5, hzs4', hzs3]
    have ho5 : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s →
        (zoneOf MI s5 k zr).1.origin = (zoneOf MI s k zr).1.origin := by
      intro k zr hm; rw [hzo5 k zr, hzo4 k zr, hzo3 k zr hm]
    have hrrs : ∀ k, zoneRRs MI s5 k =
        zoneRRs MI s k ++ (if zone.val = k then [x1] else []) ++ (if other.val = k then [x1] else []) := by
      intro k
      have e := hzrr5' k
      rw [hzrr4' k, hzrr3 k, fields.zone_] at e
      exact e
    have hB := base_of MI hg
    have hxc : x1.rclass = clOf MI s zone.val := (clOf_eq MI s hzl).symm
    have hshare : DnsResponderStoreShare.Share (DnsResponderRun.zoneRows MI s).length (orgOf MI s)
        (clOf MI s) (zoneRRs MI s5) := by
      have hpp : PartnerPair MI s zone.val n rec.kind other :=
        cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat (some other) hr1
      have hol' := hpp.other_lt; have hoz' := hpp.ne_zone; have hcl' := hpp.class_eq
      rcases hpp.place with ⟨hnz, y, hy⟩ | ⟨hno, y, hy⟩
      · exact DnsResponderStoreShare.Share.add_pair hB hc.share hzl hol' (Ne.symm hoz') hcl'.symm
          (Or.inl ⟨rfl, rfl⟩) x1 _ hrrs hxc hx1t hnz y hy.mem hy.ns hy.owner
      · exact DnsResponderStoreShare.Share.add_pair hB hc.share hol' hzl hoz' hcl'
          (Or.inr ⟨rfl, rfl⟩) x1 _ hrrs (hxc.trans hcl'.symm) hx1t hno y hy.mem hy.ns hy.owner
    -- the other zone holds no copy either: one would have a copy in `zone` (`Share`)
    have hnew2 : ∀ y ∈ zoneRRs MI s other.val, ¬ Dns.SameRR y x1 := by
      intro y hy hyx
      have hpp : PartnerPair MI s zone.val n rec.kind other :=
        cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat (some other) hr1
      have hol' := hpp.other_lt; have hoz' := hpp.ne_zone; have hcl' := hpp.class_eq
      have hysf := sameRRSet_iff.mp hyx.1
      have hyn := hysf.owner; have hyc := hysf.rclass; have hyty := hysf.type
      have hyt : y.type.val = Dns.RRType.ns := by rw [hyty]; exact hx1t
      rcases hpp.place with ⟨hnz, y', hny'⟩ | ⟨hno, y', hny'⟩
      · have hy' := hny'.mem; have hyt' := hny'.ns; have hye' := hny'.owner
        obtain ⟨c, hc', hcy⟩ := hc.share.mirror zone.val other.val hzl hol' hoz' y hy hyt
          (by rw [hyc, hxc]) (eqv_trans hyn hnz)
        exact hnew c hc' (DnsResponderLookupSets.sameRR_trans hcy hyx)
      · have hy' := hny'.mem; have hyt' := hny'.ns; have hye' := hny'.owner
        have hyc' := (hB.inZone zone.val hzl y' hy').1
        have hs : Dns.SameRRSet y' y := DnsResponderStoreShare.sameSet_ns hyt' hyt
          (eqv_trans hye' (eqv_symm hyn)) (by rw [hyc', hyc, hxc])
        obtain ⟨-, c, hc', hcy⟩ := hc.share.rrsets zone.val other.val hzl hol' (Ne.symm hoz') y' hy' y hy hs
        exact hnew c hc' (DnsResponderLookupSets.sameRR_trans hcy hyx)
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

/-- `add_staged` keeps the invariant, the zone `w` names short of its apex NS
RRs included, and the policy two zones share. -/
theorem add_staged_goodW (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (marked : MarkedW MI w s)
    (zone : Usize) (rec : DnsEffect.Responder.Store.StagedRecord) {n : Dns.Name} (hv : n.Valid)
    (hx : wireOf rec.owner.val = n.flat) (res : core.result.Result Unit responder.Refusal)
    (h : DnsEffect.Responder.Store.AddRecord.Run MI s zone rec res s') :
    StoreGoodW MI w config s' ∧ AddOut MI s s' zone n rec.kind rec.ttl (wireOf rec.data.val) res ∧ (Cuts MI s → Cuts MI s') ∧
      MarkedW MI w s' := by
  have hmark := hg.sizes.octets
  have hkeep : ∀ e, StoreGoodW MI w config s ∧ AddOut MI s s zone n rec.kind rec.ttl (wireOf rec.data.val) (.Err e) ∧
      (Cuts MI s → Cuts MI s) ∧ MarkedW MI w s :=
    fun _ => ⟨hg, (Kept.refl MI hmark).refused, id, marked⟩
  match h with
  | .noZone .. => exact hkeep _
  | .refused .. => exact hkeep _
  | .noPartner .. => exact hkeep _
  | .atCut .. => exact hkeep _
  | .noRoom .. => exact hkeep _
  | .already (checked := checked) (held := hb) .. =>
    match checked with
    | .mk (held := inUse) (checks := checks) .. =>
    have inUse := by simpa using inUse
    have facts := record_ok_spec MI hlaw hg zone inUse rec.owner rec.kind rec.ttl rec.data hv hx checks
    obtain ⟨x, read, y, mem, same⟩ := held_copy MI hlaw hg zone rec.owner rec.kind rec.ttl rec.data n hv hx (record_ok_not_soa MI checks) hb
    exact ⟨hg, { added := fun _ => .held read mem same rfl,
                 took := fun _ => ⟨x, read, List.Subset.refl _, fun _ => .inl, y, mem_held MI mem, same,
                   held_ttl MI hlaw hg (zone_view MI hlaw hg zone inUse).1 facts read y (mem_held MI mem) same.1⟩,
                 kept := fun e he => (by cases he), grows := (Kept.refl MI hmark).grows, octets_len := by omega }, id, marked⟩
  | .ownerFails (owner_ := ha1) .. =>
    obtain ⟨t1, n1, rfl, hao⟩ := append_spec MI hlaw.octets s _ rec.owner _ ha1
    have hl1 := hao.length_eq
    obtain ⟨-, rfl, ho1⟩ := hao.result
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
      (le_refl _) hl1 hmark, hk.refused,
      Cuts.of_kept MI hg hk, marked.of_kept MI hg hk⟩
  | .dataFails (owner := at1) (e := why) (owner_ := ha1) (data_ := ha2) .. =>
    have hk := append_then_err_kept MI hlaw hg rec.owner rec.data at1 why ha1 ha2
    exact ⟨append_then_err MI hlaw hg rec.owner rec.data at1 why ha1 ha2,
      hk.refused, Cuts.of_kept MI hg hk, marked.of_kept MI hg hk⟩
  | .notEncodable (appended := appended) (encode := he) .. =>
    obtain ⟨hgB, hk⟩ := add_record_not_encodable MI hlaw hg rec appended he
    exact ⟨hgB, hk.refused, Cuts.of_kept MI hg hk, marked.of_kept MI hg hk⟩
  | .added (checked := checked) (fits := fits) (appended := appended) (encode := he) (fields := fields)
      (push := hp4) (mark := mark) .. =>
    have pushed := add_record_added MI hlaw hg marked zone rec hv hx checked fits appended he fields hp4
      (fun _ h => by cases h) (fun _ => rfl)
    have done := pushed.mark MI hlaw mark
    exact ⟨done.good, done.out, done.cuts, markedBut_nil.mp done.marked⟩
  | .addedPair (checked := checked) (fits := fits) (appended := appended) (encode := he) (fields := fields)
      (push := hp4) (pushOther := hp5) (markOther := markOther) (mark := mark) .. =>
    have pushed := add_record_added MI hlaw hg marked zone rec hv hx checked fits appended he fields hp4
      (fun _ h => by cases h; exact hp5) (fun h => by cases h)
    have done := (pushed.mark MI hlaw markOther).mark MI hlaw mark
    exact ⟨done.good, done.out, done.cuts, markedBut_nil.mp done.marked⟩

/-- `add_record` keeps the invariant, the zone `w` names short of its apex NS
RRs included, and the policy two zones share. -/
theorem add_record_goodW (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (marked : MarkedW MI w s) (zone : Usize) (rec : records.Record) {n : Dns.Name}
    (named : IsName rec.owner n) {kind : U16} (hkind : rec.data.kind = ok kind)
    (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.add_record MI s zone rec = ok (res, s')) :
    StoreGoodW MI w config s' ∧ AddOut MI s s' zone n kind rec.ttl_s (wireOf (dataOctets rec.data)) res ∧ (Cuts MI s → Cuts MI s') ∧
      MarkedW MI w s' := by
  match (DnsEffect.Responder.Store.add_record_effect MI s zone rec res s').mp h with
  | .refused wrote =>
    have hk := wrote_kept MI hlaw hg (write_data_fills rec.data) wrote
    exact ⟨good_of_kept MI hg hk, hk.refused, Cuts.of_kept MI hg hk, marked.of_kept MI hg hk⟩
  | .staged wrote kind_ add =>
    rw [hkind, ok.injEq] at kind_
    subst kind_
    have hk := wrote_kept MI hlaw hg (write_data_fills rec.data) wrote
    obtain ⟨data, isData, front⟩ := wrote_front MI hlaw (write_data_fills rec.data) wrote
    obtain ⟨hg', out, cuts, marked⟩ := add_staged_goodW MI hlaw (good_of_kept MI hg hk) (marked.of_kept MI hg hk) zone _ named.1 named.2 res
      ((DnsEffect.Responder.Store.add_staged_effect MI front ..).mp add)
    rw [isData] at out
    have view := SameView.of_kept MI hg hk
    have ⟨_, cls, _, rrs⟩ := view.funs
    exact ⟨hg', { added := fun he => by rw [← cls, ← rrs]; exact out.added he,
                  took := fun he => by rw [← cls, ← hk.data MI hg]; exact out.took he, kept := fun e he => hk.trans MI (out.kept e he),
                  grows := hk.grows.trans MI out.grows, octets_len := hk.octets_len ▸ out.octets_len }, cuts ∘ Cuts.of_kept MI hg hk, marked⟩

/-- `add_record` keeps the invariant. -/
theorem add_record_good (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (zone : Usize) (rec : records.Record) (named : NameOk rec.owner)
    (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.add_record MI s zone rec = ok (res, s')) : StoreGood MI config s' :=
  have ⟨_, named⟩ := named
  have ⟨_, hkind⟩ := data_kind_ok rec.data
  have hr := add_record_goodW MI hlaw (hg.toW MI none) hg.marked zone rec named hkind res h
  StoreGood.ofCuts MI hr.1 (fun _ _ h => by cases h) (hr.2.2.1 (Cuts.of_good MI hg)) hr.2.2.2
end AddRecord


end DnsResponderStore
