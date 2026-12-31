import DnsEngine.Effect.Responder.Store.Scan
import DnsEngine.Effect.Responder.Store.Try
import DnsEngine.Effect.Responder.Store.Stage

/-! # `Server::zone_rows`, the one place proofs read it

`zone_rows` writes the SOA RDATA to the front of the stage
(`data::write_soa`; `zone_rows_wrote`, `zone_rows_refused`). From there it
appends the origin and the SOA RDATA to the octets arena
(`append`, whose refusals it passes on), checks the SOA record is one the
encoder writes back (`encodable`, else `Data`), and writes zone row `z`
(`ZoneRows.ZoneFields`) and the SOA record row at `records_len`
(`ZoneRows.SoaFields`); the caller counts them. `zone_rows_effect` states it
as `ZoneRows.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Zone row `zr` has origin at `at_` of `len` octets, CLASS `class` and SOA row `soa`. -/
structure ZoneRows.ZoneFields (zr : responder.ZoneRow) (at_ len : Usize) («class» : U16)
    (soa : Usize) : Prop where
  origin : zr.origin = at_
  origin_len : zr.origin_len = len
  cls : zr.class = «class»
  soa_row : zr.soa = soa

/-- Record row `row` is zone `z`'s SOA record: owner at `at_` of `len`
octets, CLASS `class`, TTL `ttl`, RDATA at `data` of `dlen` octets. -/
structure ZoneRows.SoaFields (row : responder.RecordRow) (z at_ len : Usize) («class» : U16)
    (ttl : U32) (data dlen : Usize) : Prop where
  zone : row.zone = z
  owner : row.owner = at_
  owner_len : row.owner_len = len
  kind : row.kind = responder.store.SOA
  cls : row.class = «class»
  ttl_ : row.ttl = ttl
  data_at : row.data = data
  data_len : row.data_len = dlen
  unmarked : row.cut = false

/-- Both appends made it: the origin at `at_` (server `s1`) and the SOA
RDATA at `data` (server `s2`). -/
inductive ZoneRows.Appended (s : responder.Server M Z R B O S X) (origin soa : Slice U8) :
    Usize → Usize → responder.Server M Z R B O S X → Prop
  | mk {at_ data : Usize} {s1 s2 : responder.Server M Z R B O S X}
      (origin_ : responder.store.Server.append MI s origin = ok (core.result.Result.Ok at_, s1))
      (soa_ : responder.store.Server.append MI s1 soa = ok (core.result.Result.Ok data, s2)) :
      ZoneRows.Appended s origin soa at_ data s2

/-- What `zone_rows` answers and the server it leaves, once the SOA RDATA
`soa` is at the front of the stage. -/
inductive ZoneRows.Run (s : responder.Server M Z R B O S X) (z : Usize) (origin : Slice U8)
    («class» : U16) (soa_ttl : U32) (soa : Slice U8) :
    core.result.Result Unit responder.Refusal → responder.Server M Z R B O S X → Prop
  | originFails {e : responder.Refusal} {s1 : responder.Server M Z R B O S X}
      (origin_ : responder.store.Server.append MI s origin = ok (core.result.Result.Err e, s1)) :
      ZoneRows.Run s z origin «class» soa_ttl soa (core.result.Result.Err e) s1
  | soaFails {at_ : Usize} {e : responder.Refusal} {s1 s2 : responder.Server M Z R B O S X}
      (origin_ : responder.store.Server.append MI s origin = ok (core.result.Result.Ok at_, s1))
      (soa_ : responder.store.Server.append MI s1 soa = ok (core.result.Result.Err e, s2)) :
      ZoneRows.Run s z origin «class» soa_ttl soa (core.result.Result.Err e) s2
  | notEncodable {at_ data : Usize} {s2 s3 : responder.Server M Z R B O S X}
      (appended : ZoneRows.Appended MI s origin soa at_ data s2)
      (encode : responder.store.Server.encodable MI s2 at_ (Slice.len origin) responder.store.SOA
        «class» data (Slice.len soa) = ok (false, s3)) :
      ZoneRows.Run s z origin «class» soa_ttl soa (core.result.Result.Err responder.Refusal.Data) s3
  | written {at_ data : Usize} {s2 s3 : responder.Server M Z R B O S X}
      {zs zs' : Slice responder.ZoneRow} {zback : Slice responder.ZoneRow → Z}
      {rs rs' : Slice responder.RecordRow} {rback : Slice responder.RecordRow → R}
      {zr : responder.ZoneRow} {row : responder.RecordRow}
      (appended : ZoneRows.Appended MI s origin soa at_ data s2)
      (encode : responder.store.Server.encodable MI s2 at_ (Slice.len origin) responder.store.SOA
        «class» data (Slice.len soa) = ok (true, s3))
      (openZones : MI.coreconvertAsMutSelf_ZonesSliceZoneRowInst.as_mut s3.arenas.zones =
        ok (zs, zback))
      (zoneRow : ZoneRows.ZoneFields zr at_ (Slice.len origin) «class» s3.records_len)
      (writeZone : Slice.update zs z zr = ok zs')
      (openRecords : MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst.as_mut s3.arenas.records =
        ok (rs, rback))
      (soaRow : ZoneRows.SoaFields row z at_ (Slice.len origin) «class» soa_ttl data (Slice.len soa))
      (writeRecord : Slice.update rs s3.records_len row = ok rs') :
      ZoneRows.Run s z origin «class» soa_ttl soa (core.result.Result.Ok ())
        { s3 with arenas := { s3.arenas with zones := zback zs', records := rback rs' } }

/-- `zone_rows` starts by writing the SOA RDATA to the stage. -/
theorem zone_rows_wrote {s : responder.Server M Z R B O S X} {z : Usize} {origin : Slice U8}
    {«class» : U16} {soa_ttl : U32} {soa : records.Soa}
    {r : core.result.Result Unit responder.Refusal} {s' : responder.Server M Z R B O S X}
    (h : responder.store.Server.zone_rows MI s z origin «class» soa_ttl soa = ok (r, s')) :
    ∃ w s1, Wrote MI (responder.data.write_soa soa) s w s1 := by
  unfold responder.store.Server.zone_rows at h
  obtain ⟨⟨st, back⟩, open_, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨w, st1⟩, run, -⟩ := bind_ok_iff.mp h
  exact ⟨w, _, .mk open_ run⟩

/-- An SOA record the stage has no room for is refused. -/
theorem zone_rows_refused {s s1 : responder.Server M Z R B O S X} {e : responder.Refusal}
    {soa : records.Soa} (wrote : Wrote MI (responder.data.write_soa soa) s (.Err e) s1) (z : Usize)
    (origin : Slice U8) («class» : U16) (soa_ttl : U32) :
    responder.store.Server.zone_rows MI s z origin «class» soa_ttl soa = ok (.Err e, s1) := by
  cases wrote with
  | mk open_ run =>
    unfold responder.store.Server.zone_rows
    simp only [open_, run, bind_ok, uncurry_apply_pair, branch_err, from_residual_err]

/-- The effect of `Server::zone_rows` once the SOA RDATA is in the stage. -/
theorem zone_rows_effect {s0 s : responder.Server M Z R B O S X} {len : Usize} {record : records.Soa}
    {soa : Slice U8} (wrote : Wrote MI (responder.data.write_soa record) s0 (.Ok len) s)
    (front : Front MI s len soa) (z : Usize) (origin : Slice U8) («class» : U16) (soa_ttl : U32)
    (r : core.result.Result Unit responder.Refusal) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.zone_rows MI s0 z origin «class» soa_ttl record = ok (r, s') ↔
      ZoneRows.Run MI s z origin «class» soa_ttl soa r s' := by
  obtain rfl := front.len_eq
  cases wrote with
  | mk open_ run =>
  unfold responder.store.Server.zone_rows
  simp only [open_, run, bind_ok, uncurry_apply_pair, branch_ok]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨r1, s1⟩ := p
    obtain ⟨cf, hcf, h⟩ := bind_ok_iff.mp h
    cases r1 with
    | Err e =>
      rw [branch_err] at hcf
      have ecf := DnsEffect.Lib.ok_inj hcf
      subst ecf
      obtain ⟨r2, hr2, h⟩ := bind_ok_iff.mp h
      rw [from_residual_err] at hr2
      have er := DnsEffect.Lib.ok_inj hr2
      subst er
      have e' := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      exact ZoneRows.Run.originFails hp
    | Ok at_ =>
      rw [branch_ok] at hcf
      have ecf := DnsEffect.Lib.ok_inj hcf
      subst ecf
      rw [append_staged_eq (front.append hp)] at h
      obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
      obtain ⟨r2, s2⟩ := q
      obtain ⟨cf1, hcf1, h⟩ := bind_ok_iff.mp h
      cases r2 with
      | Err e =>
        rw [branch_err] at hcf1
        have ecf := DnsEffect.Lib.ok_inj hcf1
        subst ecf
        obtain ⟨r3, hr3, h⟩ := bind_ok_iff.mp h
        rw [from_residual_err] at hr3
        have er := DnsEffect.Lib.ok_inj hr3
        subst er
        have e' := DnsEffect.Lib.ok_inj h
        simp only [Prod.mk.injEq] at e'
        obtain ⟨e1, e2⟩ := e'
        subst e1 e2
        exact ZoneRows.Run.soaFails hp hq
      | Ok data =>
        rw [branch_ok] at hcf1
        have ecf := DnsEffect.Lib.ok_inj hcf1
        subst ecf
        have appended := ZoneRows.Appended.mk hp hq
        obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
        obtain ⟨b, s3⟩ := t
        cases b
        · have e' := DnsEffect.Lib.ok_inj h
          simp only [Prod.mk.injEq] at e'
          obtain ⟨e1, e2⟩ := e'
          subst e1 e2
          exact ZoneRows.Run.notEncodable appended ht
        · obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
          obtain ⟨zs, zback⟩ := m
          obtain ⟨zs', hzw, h⟩ := bind_ok_iff.mp h
          obtain ⟨m2, hm2, h⟩ := bind_ok_iff.mp h
          obtain ⟨rs, rback⟩ := m2
          obtain ⟨rs', hrw, h⟩ := bind_ok_iff.mp h
          have e' := DnsEffect.Lib.ok_inj h
          simp only [Prod.mk.injEq] at e'
          obtain ⟨e1, e2⟩ := e'
          subst e1 e2
          exact ZoneRows.Run.written appended ht hm (ZoneRows.ZoneFields.mk rfl rfl rfl rfl) hzw hm2
            (ZoneRows.SoaFields.mk rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrw
  · intro hr
    cases hr with
    | originFails hp =>
      simp only [hp, bind_ok, uncurry_apply_pair, branch_err, from_residual_err]
    | soaFails hp hq =>
      simp only [hp, bind_ok, uncurry_apply_pair, branch_ok, append_staged_eq (front.append hp), hq,
        branch_err, from_residual_err]
    | notEncodable appended ht =>
      cases appended with
      | mk hp hq =>
        simp only [hp, bind_ok, uncurry_apply_pair, branch_ok, append_staged_eq (front.append hp), hq, ht,
          Bool.false_eq_true, ↓reduceIte]
    | @written at_ data s2 s3 zs zs' zback rs rs' rback zr row appended ht hm zf hzw hm2 rf hrw =>
      cases appended with
      | mk hp hq =>
        cases zr with
        | mk o1 o2 o3 o4 =>
          cases zf with
          | mk f1 f2 f3 f4 =>
            cases row with
            | mk g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
              cases rf with
              | mk k1 k2 k3 k4 k5 k6 k7 k8 k9 =>
                simp only at f1 f2 f3 f4 k1 k2 k3 k4 k5 k6 k7 k8 k9
                subst f1 f2 f3 f4 k1 k2 k3 k4 k5 k6 k7 k8 k9
                simp only [hp, bind_ok, uncurry_apply_pair, branch_ok, append_staged_eq (front.append hp),
                  hq, ht, ↓reduceIte, hm, hzw, hm2, hrw]

end DnsEffect.Responder.Store
