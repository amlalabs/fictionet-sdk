import DnsEngine.Effect.Responder.Store.Scan
import DnsEngine.Effect.Responder.Store.Try
import DnsEngine.Effect.Responder.Store.Stage
import DnsEngine.Effect.Names.NameBytes

/-! # `Server::add_record`, the one place proofs read it

`add_record` writes the record's RDATA to the front of the stage
(`data::write_data`, whose refusal it passes on) and hands the record to
`add_staged`; `add_record_effect` states it as `AddRecord.Call`.

`add_staged` adds one record `rec` to zone `zone`. In order: a zone index
past the zones held is refused (`Zone`); where the record goes (`cut_partner`:
this zone only, or also the other side of a cut), its checks (`record_ok`)
and the DS/NS rule at cuts (`delegation_ok`) pass on
their refusals; a record already held (`held`) is not added again; the
records arena must have room for one row, or two at a cut (`NoRoom`); the
owner and RDATA are appended to the octets arena (`append`), the record
must be one the encoder writes back (`encodable`, else `Data`), and on
those refusals `octets_len` is set back; then its row is pushed
(`push_row`), and at a cut a copy for the other zone, and the rows at cuts of
each zone with a new row are marked (`mark_cut`). `add_staged_effect`
states it as `AddRecord.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Names

namespace DnsEffect.Responder.Store

set_option linter.unusedSimpArgs false

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- A record with its owner and RDATA as octets. -/
structure StagedRecord where
  owner : Slice U8
  kind : U16
  ttl : U32
  data : Slice U8

/-- The rows a record needs: one, or two at a cut held on both sides. -/
def AddRecord.room (pair : Option Usize) : Usize :=
  match pair with
  | none => 1#usize
  | some _ => 2#usize

/-- Record row `row` is the new record's: zone `zone`, owner at `owner` of
`ownerLen` octets, TYPE `kind`, CLASS `cls`, TTL `ttl`, RDATA at `data` of
`dataLen` octets. -/
structure AddRecord.RowFields (row : responder.RecordRow) (zone owner ownerLen : Usize) (kind cls : U16)
    (ttl : U32) (data dataLen : Usize) : Prop where
  zone_ : row.zone = zone
  owner_ : row.owner = owner
  owner_len : row.owner_len = ownerLen
  kind_ : row.kind = kind
  cls_ : row.class = cls
  ttl_ : row.ttl = ttl
  data_at : row.data = data
  data_len : row.data_len = dataLen
  unmarked : row.cut = false

/-- The zone index is held, zone row `zr` read, and the record passes
`cut_partner` (answering `pair`), `record_ok` and `delegation_ok`. -/
inductive AddRecord.Checked (s : responder.Server M Z R B O S X) (zone : Usize)
    (rec : StagedRecord) : responder.ZoneRow → Option Usize → Prop
  | mk {zr : responder.ZoneRow} {pair : Option Usize} (held : ¬ zone >= s.zones_len)
      (read : responder.store.Server.zone MI s zone = ok zr)
      (partner : responder.store.Server.cut_partner MI s zone rec.owner rec.kind =
        ok (core.result.Result.Ok pair))
      (checks : responder.store.Server.record_ok MI s zone rec.owner rec.kind rec.ttl rec.data =
        ok (core.result.Result.Ok ()))
      (cuts : responder.store.Server.delegation_ok MI s zone rec.owner rec.kind =
        ok (core.result.Result.Ok ())) :
      AddRecord.Checked s zone rec zr pair

/-- The record is new and the records arena has room for its rows. -/
inductive AddRecord.Fits (s : responder.Server M Z R B O S X) (zone : Usize) (rec : StagedRecord)
    (pair : Option Usize) : Prop
  | mk {n : Usize} {rows : Slice responder.RecordRow}
      (new : responder.store.Server.held MI s zone rec.owner rec.kind rec.data = ok false)
      (need : s.records_len + AddRecord.room pair = ok n)
      (view : MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rows)
      (room : ¬ n > Slice.len rows)

/-- The owner and the RDATA appended: at `owner` and `data`, leaving `s2`. -/
inductive AddRecord.Appended (s : responder.Server M Z R B O S X) (rec : StagedRecord) :
    Usize → Usize → responder.Server M Z R B O S X → Prop
  | mk {owner data : Usize} {s1 s2 : responder.Server M Z R B O S X}
      (owner_ : responder.store.Server.append MI s rec.owner = ok (core.result.Result.Ok owner, s1))
      (data_ : responder.store.Server.append MI s1 rec.data = ok (core.result.Result.Ok data, s2)) :
      AddRecord.Appended s rec owner data s2

/-- What `add_staged` answers and the server it leaves. -/
inductive AddRecord.Run (s : responder.Server M Z R B O S X) (zone : Usize) (rec : StagedRecord) :
    core.result.Result Unit responder.Refusal → responder.Server M Z R B O S X → Prop
  | noZone (past : zone >= s.zones_len) :
      AddRecord.Run s zone rec (core.result.Result.Err responder.Refusal.Zone) s
  | noPartner {zr : responder.ZoneRow} {e : responder.Refusal} (held : ¬ zone >= s.zones_len)
      (read : responder.store.Server.zone MI s zone = ok zr)
      (partner : responder.store.Server.cut_partner MI s zone rec.owner rec.kind =
        ok (core.result.Result.Err e)) :
      AddRecord.Run s zone rec (core.result.Result.Err e) s
  | refused {zr : responder.ZoneRow} {pair : Option Usize} {e : responder.Refusal} (held : ¬ zone >= s.zones_len)
      (read : responder.store.Server.zone MI s zone = ok zr)
      (partner : responder.store.Server.cut_partner MI s zone rec.owner rec.kind =
        ok (core.result.Result.Ok pair))
      (checks : responder.store.Server.record_ok MI s zone rec.owner rec.kind rec.ttl rec.data =
        ok (core.result.Result.Err e)) :
      AddRecord.Run s zone rec (core.result.Result.Err e) s
  | atCut {zr : responder.ZoneRow} {pair : Option Usize} {e : responder.Refusal}
      (held : ¬ zone >= s.zones_len) (read : responder.store.Server.zone MI s zone = ok zr)
      (partner : responder.store.Server.cut_partner MI s zone rec.owner rec.kind =
        ok (core.result.Result.Ok pair))
      (checks : responder.store.Server.record_ok MI s zone rec.owner rec.kind rec.ttl rec.data =
        ok (core.result.Result.Ok ()))
      (cuts : responder.store.Server.delegation_ok MI s zone rec.owner rec.kind =
        ok (core.result.Result.Err e)) :
      AddRecord.Run s zone rec (core.result.Result.Err e) s
  | already {zr : responder.ZoneRow} {pair : Option Usize}
      (checked : AddRecord.Checked MI s zone rec zr pair)
      (held : responder.store.Server.held MI s zone rec.owner rec.kind rec.data = ok true) :
      AddRecord.Run s zone rec (core.result.Result.Ok ()) s
  | noRoom {zr : responder.ZoneRow} {pair : Option Usize} {n : Usize} {rows : Slice responder.RecordRow}
      (checked : AddRecord.Checked MI s zone rec zr pair)
      (new : responder.store.Server.held MI s zone rec.owner rec.kind rec.data = ok false)
      (need : s.records_len + AddRecord.room pair = ok n)
      (view : MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rows)
      (full : n > Slice.len rows) :
      AddRecord.Run s zone rec (core.result.Result.Err responder.Refusal.NoRoom) s
  | ownerFails {zr : responder.ZoneRow} {pair : Option Usize} {e : responder.Refusal}
      {s1 : responder.Server M Z R B O S X} (checked : AddRecord.Checked MI s zone rec zr pair)
      (fits : AddRecord.Fits MI s zone rec pair)
      (owner_ : responder.store.Server.append MI s rec.owner = ok (core.result.Result.Err e, s1)) :
      AddRecord.Run s zone rec (core.result.Result.Err e) s1
  | dataFails {zr : responder.ZoneRow} {pair : Option Usize} {owner : Usize} {e : responder.Refusal}
      {s1 s2 : responder.Server M Z R B O S X} (checked : AddRecord.Checked MI s zone rec zr pair)
      (fits : AddRecord.Fits MI s zone rec pair)
      (owner_ : responder.store.Server.append MI s rec.owner = ok (core.result.Result.Ok owner, s1))
      (data_ : responder.store.Server.append MI s1 rec.data = ok (core.result.Result.Err e, s2)) :
      AddRecord.Run s zone rec (core.result.Result.Err e) { s2 with octets_len := s.octets_len }
  | notEncodable {zr : responder.ZoneRow} {pair : Option Usize} {owner data : Usize}
      {s2 s3 : responder.Server M Z R B O S X} (checked : AddRecord.Checked MI s zone rec zr pair)
      (fits : AddRecord.Fits MI s zone rec pair) (appended : AddRecord.Appended MI s rec owner data s2)
      (encode : responder.store.Server.encodable MI s2 owner (Slice.len rec.owner) rec.kind zr.class
        data (Slice.len rec.data) = ok (false, s3)) :
      AddRecord.Run s zone rec (core.result.Result.Err responder.Refusal.Data)
        { s3 with octets_len := s.octets_len }
  | added {zr : responder.ZoneRow} {owner data : Usize} {s2 s3 s4 s' : responder.Server M Z R B O S X}
      {row : responder.RecordRow} (checked : AddRecord.Checked MI s zone rec zr none)
      (fits : AddRecord.Fits MI s zone rec none) (appended : AddRecord.Appended MI s rec owner data s2)
      (encode : responder.store.Server.encodable MI s2 owner (Slice.len rec.owner) rec.kind zr.class
        data (Slice.len rec.data) = ok (true, s3))
      (fields : AddRecord.RowFields row zone owner (Slice.len rec.owner) rec.kind zr.class rec.ttl
        data (Slice.len rec.data))
      (push : responder.store.Server.push_row MI s3 row = ok s4)
      (mark : responder.store.Server.mark_cut MI s4 zone owner = ok s') :
      AddRecord.Run s zone rec (core.result.Result.Ok ()) s'
  | addedPair {zr : responder.ZoneRow} {other owner data : Usize}
      {s2 s3 s4 s5 s6 s' : responder.Server M Z R B O S X} {row : responder.RecordRow}
      (checked : AddRecord.Checked MI s zone rec zr (some other))
      (fits : AddRecord.Fits MI s zone rec (some other))
      (appended : AddRecord.Appended MI s rec owner data s2)
      (encode : responder.store.Server.encodable MI s2 owner (Slice.len rec.owner) rec.kind zr.class
        data (Slice.len rec.data) = ok (true, s3))
      (fields : AddRecord.RowFields row zone owner (Slice.len rec.owner) rec.kind zr.class rec.ttl
        data (Slice.len rec.data))
      (push : responder.store.Server.push_row MI s3 row = ok s4)
      (pushOther : responder.store.Server.push_row MI s4 { row with zone := other } = ok s5)
      (markOther : responder.store.Server.mark_cut MI s5 other owner = ok s6)
      (mark : responder.store.Server.mark_cut MI s6 zone owner = ok s') :
      AddRecord.Run s zone rec (core.result.Result.Ok ()) s'

/-- An `Err` passed on by `?`: the translation's `from_residual` of it. -/
private theorem residual_ok {σ : Type} {e : responder.Refusal} {s s' : σ}
    {r : core.result.Result Unit responder.Refusal}
    (h : (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
        (core.convert.FromSame responder.Refusal) (core.result.Result.Err e)
      ok (r1, s)) = ok (r, s')) : r = core.result.Result.Err e ∧ s' = s := by
  rw [from_residual_err, bind_ok] at h
  have e' := DnsEffect.Lib.ok_inj h
  simp only [Prod.mk.injEq] at e'
  exact ⟨e'.1.symm, e'.2.symm⟩

/-- The effect of `Server::add_staged` when the RDATA `data` is at the front
of the stage. -/
theorem add_staged_effect {s : responder.Server M Z R B O S X} {len : Usize} {data : Slice U8}
    (front : Front MI s len data) (zone : Usize) (owner : Slice U8) (kind : U16) (ttl : U32)
    (r : core.result.Result Unit responder.Refusal) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.add_staged MI s zone owner kind ttl len = ok (r, s') ↔
      AddRecord.Run MI s zone { owner, kind, ttl, data } r s' := by
  obtain rfl := front.len_eq
  obtain ⟨view, room, octets⟩ := id front
  have hindex := front_index room octets
  unfold responder.store.Server.add_staged
  constructor
  · intro h
    by_cases hz : zone >= s.zones_len
    · rw [ite_yes hz] at h
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddRecord.Run.noZone hz
    rw [ite_no hz] at h
    obtain ⟨zr, hzr, h⟩ := bind_ok_iff.mp h
    rw [view, bind_ok, hindex, bind_ok] at h
    obtain ⟨r0, hr0, h⟩ := bind_ok_iff.mp h
    obtain ⟨cf, hcf, h⟩ := bind_ok_iff.mp h
    cases r0
    case Err e =>
      rw [branch_err] at hcf
      have ecf := DnsEffect.Lib.ok_inj hcf
      subst ecf
      obtain ⟨e1, e2⟩ := residual_ok h
      subst e1 e2
      exact AddRecord.Run.noPartner hz hzr hr0
    rename_i pair
    rw [branch_ok] at hcf
    have ecf := DnsEffect.Lib.ok_inj hcf
    subst ecf
    obtain ⟨r1, hr1, h⟩ := bind_ok_iff.mp h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_iff.mp h
    cases r1
    case Err e =>
      rw [branch_err] at hcf1
      have ecf := DnsEffect.Lib.ok_inj hcf1
      subst ecf
      obtain ⟨e1, e2⟩ := residual_ok h
      subst e1 e2
      exact AddRecord.Run.refused hz hzr hr0 hr1
    rename_i u
    cases u
    rw [branch_ok] at hcf1
    have ecf := DnsEffect.Lib.ok_inj hcf1
    subst ecf
    obtain ⟨r2, hr2, h⟩ := bind_ok_iff.mp h
    obtain ⟨cf2, hcf2, h⟩ := bind_ok_iff.mp h
    cases r2
    case Err e =>
      rw [branch_err] at hcf2
      have ecf := DnsEffect.Lib.ok_inj hcf2
      subst ecf
      obtain ⟨e1, e2⟩ := residual_ok h
      subst e1 e2
      exact AddRecord.Run.atCut hz hzr hr0 hr1 hr2
    rename_i u
    cases u
    rw [branch_ok] at hcf2
    have ecf := DnsEffect.Lib.ok_inj hcf2
    subst ecf
    have checked := AddRecord.Checked.mk (rec := { owner, kind, ttl, data }) hz hzr hr0 hr1 hr2
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    cases b
    case true =>
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddRecord.Run.already checked hb
    obtain ⟨rm, hrm, h⟩ := bind_ok_iff.mp h
    have hrm' : rm = AddRecord.room pair := by
      cases pair <;> exact (DnsEffect.Lib.ok_inj hrm).symm
    subst hrm'
    obtain ⟨n, hn, h⟩ := bind_ok_iff.mp h
    obtain ⟨rows, hrows, h⟩ := bind_ok_iff.mp h
    by_cases hfull : n > Slice.len rows
    · have h' : (if n > Slice.len rows then _ else _) = ok (r, s') := h
      rw [ite_yes hfull] at h'
      have e := DnsEffect.Lib.ok_inj h'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddRecord.Run.noRoom checked hb hn hrows hfull
    have h' : (if n > Slice.len rows then _ else _) = ok (r, s') := h
    rw [ite_no hfull] at h'
    have fits := AddRecord.Fits.mk (rec := { owner, kind, ttl, data }) hb hn hrows hfull
    obtain ⟨p3, hp3, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨r3, s1⟩ := p3
    obtain ⟨cf3, hcf3, h'⟩ := bind_ok_iff.mp h'
    cases r3
    case Err e =>
      rw [branch_err] at hcf3
      have ecf := DnsEffect.Lib.ok_inj hcf3
      subst ecf
      obtain ⟨e1, e2⟩ := residual_ok h'
      subst e1 e2
      exact AddRecord.Run.ownerFails checked fits hp3
    rename_i owner
    rw [branch_ok] at hcf3
    have ecf := DnsEffect.Lib.ok_inj hcf3
    subst ecf
    rw [append_staged_eq (front.append hp3)] at h'
    obtain ⟨p4, hp4, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨r4, s2⟩ := p4
    cases r4
    case Err e =>
      have e' := DnsEffect.Lib.ok_inj h'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      exact AddRecord.Run.dataFails checked fits hp3 hp4
    rename_i data
    have appended := AddRecord.Appended.mk (rec := ⟨_, kind, ttl, _⟩) hp3 hp4
    obtain ⟨p5, hp5, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨b1, s3⟩ := p5
    cases b1
    case false =>
      have e' := DnsEffect.Lib.ok_inj h'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      exact AddRecord.Run.notEncodable checked fits appended hp5
    obtain ⟨s4, hs4, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨s6, other, marked⟩ := bind_ok_iff.mp h'
    obtain ⟨s7, mark, done⟩ := bind_ok_iff.mp marked
    cases pair with
    | none =>
      obtain rfl := DnsEffect.Lib.ok_inj other
      have e' := DnsEffect.Lib.ok_inj done
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      refine AddRecord.Run.added checked fits appended hp5 ?_ hs4 mark
      exact AddRecord.RowFields.mk rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | some _ =>
      obtain ⟨s5, hs5, markOther⟩ := bind_ok_iff.mp other
      have e' := DnsEffect.Lib.ok_inj done
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      refine AddRecord.Run.addedPair checked fits appended hp5 ?_ hs4 hs5 markOther mark
      exact AddRecord.RowFields.mk rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · intro hr
    cases hr with
    | noZone hz => simp only [ite_yes hz]
    | noPartner hz hzr hr0 =>
      simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_err, from_residual_err]
    | refused hz hzr hr0 hr1 =>
      simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, branch_err, from_residual_err]
    | atCut hz hzr hr0 hr1 hr2 =>
      simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, branch_err, from_residual_err]
    | already checked hb =>
      cases checked with
      | mk hz hzr hr0 hr1 hr2 =>
        simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, hb, ↓reduceIte]
    | @noRoom zr pair n rows checked hb hn hrows hfull =>
      cases checked with
      | mk hz hzr hr0 hr1 hr2 =>
        cases pair <;> simp only [AddRecord.room] at hn <;>
          simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, hb, Bool.false_eq_true,
            ↓reduceIte, hn, hrows, ite_yes hfull]
    | @ownerFails zr pair e s1 checked fits hp3 =>
      cases checked with
      | mk hz hzr hr0 hr1 hr2 =>
        cases fits with
        | mk hb hn hrows hfull =>
            cases pair <;> simp only [AddRecord.room] at hn <;>
            simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, hb, Bool.false_eq_true,
              ↓reduceIte, hn, hrows, ite_no hfull, hp3, uncurry_apply_pair, branch_err,
              from_residual_err]
    | @dataFails zr pair owner e s1 s2 checked fits hp3 hp4 =>
      cases checked with
      | mk hz hzr hr0 hr1 hr2 =>
        cases fits with
        | mk hb hn hrows hfull =>
            cases pair <;> simp only [AddRecord.room] at hn <;>
            simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, hb, Bool.false_eq_true,
              ↓reduceIte, hn, hrows, ite_no hfull, hp3, uncurry_apply_pair,
              append_staged_eq (front.append hp3), hp4]
    | @notEncodable zr pair owner data s2 s3 checked fits appended hp5 =>
      cases checked with
      | mk hz hzr hr0 hr1 hr2 =>
        cases fits with
        | mk hb hn hrows hfull =>
          cases appended with
          | mk hp3 hp4 =>
                cases pair <;> simp only [AddRecord.room] at hn <;>
              simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, hb, Bool.false_eq_true,
                ↓reduceIte, hn, hrows, ite_no hfull, hp3, uncurry_apply_pair,
                append_staged_eq (front.append hp3), hp4, hp5]
    | @added zr owner data s2 s3 s4 _ row checked fits appended hp5 fields hs4 mark =>
      cases checked with
      | mk hz hzr hr0 hr1 hr2 =>
        cases fits with
        | mk hb hn hrows hfull =>
          cases appended with
          | mk hp3 hp4 =>
            cases row with
            | mk g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
              cases fields with
              | mk k1 k2 k3 k4 k5 k6 k7 k8 k9 =>
                simp only at k1 k2 k3 k4 k5 k6 k7 k8 k9
                subst k1 k2 k3 k4 k5 k6 k7 k8 k9
                simp only [AddRecord.room] at hn
                simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, hb, Bool.false_eq_true,
                  ↓reduceIte, hn, hrows, ite_no hfull, hp3, uncurry_apply_pair,
                  append_staged_eq (front.append hp3), hp4, hp5, hs4, mark]
    | @addedPair zr other owner data s2 s3 s4 s5 _ _ row checked fits appended hp5 fields hs4 hs5 markOther mark =>
      cases checked with
      | mk hz hzr hr0 hr1 hr2 =>
        cases fits with
        | mk hb hn hrows hfull =>
          cases appended with
          | mk hp3 hp4 =>
            cases row with
            | mk g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
              cases fields with
              | mk k1 k2 k3 k4 k5 k6 k7 k8 k9 =>
                simp only at k1 k2 k3 k4 k5 k6 k7 k8 k9
                subst k1 k2 k3 k4 k5 k6 k7 k8 k9
                simp only [AddRecord.room] at hn
                try simp only at hs5
                simp only [ite_no hz, hzr, bind_ok, view, hindex, hr0, branch_ok, hr1, hr2, hb, Bool.false_eq_true,
                  ↓reduceIte, hn, hrows, ite_no hfull, hp3, uncurry_apply_pair,
                  append_staged_eq (front.append hp3), hp4, hp5, hs4, hs5, markOther, mark]

/-- What `add_record` answers and the server it leaves. -/
inductive AddRecord.Call (s : responder.Server M Z R B O S X) (zone : Usize) (rec : records.Record) :
    core.result.Result Unit responder.Refusal → responder.Server M Z R B O S X → Prop
  | refused {e : responder.Refusal} {s1 : responder.Server M Z R B O S X}
      (wrote : Wrote MI (responder.data.write_data rec.data) s (.Err e) s1) :
      AddRecord.Call s zone rec (.Err e) s1
  | staged {len : Usize} {kind : U16} {r : core.result.Result Unit responder.Refusal}
      {s1 s' : responder.Server M Z R B O S X}
      (wrote : Wrote MI (responder.data.write_data rec.data) s (.Ok len) s1)
      (kind_ : rec.data.kind = ok kind)
      (add : responder.store.Server.add_staged MI s1 zone (nameBytes rec.owner) kind rec.ttl_s len =
        ok (r, s')) :
      AddRecord.Call s zone rec r s'

/-- The effect of `Server::add_record`. -/
theorem add_record_effect (s : responder.Server M Z R B O S X) (zone : Usize) (rec : records.Record)
    (r : core.result.Result Unit responder.Refusal) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.add_record MI s zone rec = ok (r, s') ↔ AddRecord.Call MI s zone rec r s' := by
  unfold responder.store.Server.add_record
  constructor
  · intro h
    obtain ⟨⟨st, back⟩, open_, h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨w, st1⟩, run, h⟩ := bind_ok_iff.mp h
    cases w with
    | Err e =>
      simp only [uncurry_apply_pair, branch_err, from_residual_err, bind_ok, ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .refused (.mk open_ run)
    | Ok len =>
      simp only [uncurry_apply_pair, branch_ok, bind_ok] at h
      obtain ⟨kind, kind_, h⟩ := bind_ok_iff.mp h
      rw [name_bytes_eq, bind_ok] at h
      exact .staged (.mk open_ run) kind_ h
  · intro w
    cases w with
    | refused wrote =>
      cases wrote with
      | mk open_ run =>
        simp only [open_, run, bind_ok, uncurry_apply_pair, branch_err, from_residual_err]
    | staged wrote kind_ add =>
      cases wrote with
      | mk open_ run =>
        simp only [open_, run, bind_ok, uncurry_apply_pair, branch_ok, kind_, name_bytes_eq, add]

end DnsEffect.Responder.Store
