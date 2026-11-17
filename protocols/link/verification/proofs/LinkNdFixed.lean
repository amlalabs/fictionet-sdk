import FictionetProtoLink
import CodecMeaning.Emit
import CodecMeaning.Fields
import CodecMeaning.Checksum
import LinkNdSolicitation
import LinkNdAdvertisement
import LinkNdNeighbor
import LinkNdRedirect
import LinkNdValidate
import LinkWire

open Aeneas Aeneas.Std Result
open fictionet_proto_link
open fictionet_codec CodecInputProofs Wire CodecMeaning

namespace LinkNdFixed

local notation "SolicitationLayout" =>
  ndp.fixed.Solicitation.Insts.Fictionet_codecLayoutLayoutASolicitationFlawRecordSolicitationFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2PutUintBe4Flaw
local notation "AdvertisementLayout" =>
  ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw
local notation "NeighborLayout" =>
  ndp.fixed.Neighbor.Insts.Fictionet_codecLayoutLayoutANeighborFlawRecordNeighborFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutArray16Flaw
local notation "RedirectLayout" =>
  ndp.fixed.Redirect.Insts.Fictionet_codecLayoutLayoutARedirectFlawRecordRedirectFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4SeqPutArray16PutArray16Flaw
local notation "SolicitationWires" =>
  ndp.fixed.Solicitation.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU32Tuple
local notation "SolicitationFields" =>
  ndp.fixed.Solicitation.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "AdvertisementWires" =>
  ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairU8PairU8PairIntU16BePairIntU32BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU8PairU8PairU16PairU32PairU32Tuple
local notation "AdvertisementFields" =>
  ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "NeighborWires" =>
  ndp.fixed.Neighbor.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairIntU32BePairArrayU816TupleFlawSeenPartsPairU8PairU8PairU16PairU32PairArrayU816Tuple
local notation "NeighborFields" =>
  ndp.fixed.Neighbor.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "RedirectWires" =>
  ndp.fixed.Redirect.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairIntU32BePairArrayU816PairArrayU816TupleFlawSeenPartsPairU8PairU8PairU16PairU32PairArrayU816PairArrayU816Tuple
local notation "RedirectFields" =>
  ndp.fixed.Redirect.Insts.Fictionet_codecLayoutFieldsFlawSeenParts

def solicitationBytes (v : ndp.fixed.Solicitation) : Wire.Bytes :=
  beBytes 1 v.kind.val ++ (beBytes 1 v.code.val ++
    (beBytes 2 v.checksum.val ++ beBytes 4 v.reserved.val))

theorem solicitation_emitter (v : ndp.fixed.Solicitation) (bytes : Slice U8) :
    EmitsAs (SolicitationLayout).emitEmitInst ((SolicitationLayout).emitter v bytes)
      (.Ok (solicitationBytes v)) := by
  have h := emits_cons _ id (from_same _) _ _ v.kind _ bytes _ _
    (u8_emitter v.kind bytes)
    (emits_cons _ id (from_same _) _ _ v.code _ bytes _ _
      (u8_emitter v.code bytes)
      (emits_cons _ id (from_same _) _ _ v.checksum _ bytes _ _
        (int16_be_emitter v.checksum bytes)
        (emits_last _ id (from_same _) _ v.reserved bytes _
          (int32_be_emitter v.reserved bytes))))
  simp only [mapRefusal, thenOutcome] at h
  show EmitsAs _
    (ndp.fixed.Solicitation.Insts.Fictionet_codecLayoutLayoutASolicitationFlawRecordSolicitationFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2PutUintBe4Flaw.emitter v bytes) _
  unfold ndp.fixed.Solicitation.Insts.Fictionet_codecLayoutLayoutASolicitationFlawRecordSolicitationFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2PutUintBe4Flaw.emitter
  simp only [ndp.fixed.Solicitation.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU32Tuple.values,
    bind_ok]
  exact h

def advertisementBytes (v : ndp.fixed.Advertisement) : Wire.Bytes :=
  beBytes 1 v.kind.val ++ (beBytes 1 v.code.val ++
    (beBytes 2 v.checksum.val ++ (beBytes 1 v.hop_limit.val ++
    (beBytes 1 v.flags.val ++ (beBytes 2 v.lifetime.val ++
    (beBytes 4 v.reachable.val ++ beBytes 4 v.retrans.val))))))

theorem advertisement_emitter (v : ndp.fixed.Advertisement) (bytes : Slice U8) :
    EmitsAs (AdvertisementLayout).emitEmitInst ((AdvertisementLayout).emitter v bytes)
      (.Ok (advertisementBytes v)) := by
  have h := emits_cons _ id (from_same _) _ _ v.kind _ bytes _ _
    (u8_emitter v.kind bytes)
    (emits_cons _ id (from_same _) _ _ v.code _ bytes _ _
      (u8_emitter v.code bytes)
      (emits_cons _ id (from_same _) _ _ v.checksum _ bytes _ _
        (int16_be_emitter v.checksum bytes)
        (emits_cons _ id (from_same _) _ _ v.hop_limit _ bytes _ _
          (u8_emitter v.hop_limit bytes)
          (emits_cons _ id (from_same _) _ _ v.flags _ bytes _ _
            (u8_emitter v.flags bytes)
            (emits_cons _ id (from_same _) _ _ v.lifetime _ bytes _ _
              (int16_be_emitter v.lifetime bytes)
              (emits_cons _ id (from_same _) _ _ v.reachable _ bytes _ _
                (int32_be_emitter v.reachable bytes)
                (emits_last _ id (from_same _) _ v.retrans bytes _
                  (int32_be_emitter v.retrans bytes))))))))
  simp only [mapRefusal, thenOutcome] at h
  show EmitsAs _
    (ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw.emitter v bytes) _
  unfold ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw.emitter
  simp only [ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairU8PairU8PairIntU16BePairIntU32BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU8PairU8PairU16PairU32PairU32Tuple.values,
    bind_ok]
  exact h

def neighborBytes (v : ndp.fixed.Neighbor) : Wire.Bytes :=
  beBytes 1 v.kind.val ++ (beBytes 1 v.code.val ++
    (beBytes 2 v.checksum.val ++ (beBytes 4 v.flags.val ++ v.target.val)))

theorem neighbor_emitter (v : ndp.fixed.Neighbor) (bytes : Slice U8) :
    EmitsAs (NeighborLayout).emitEmitInst ((NeighborLayout).emitter v bytes)
      (.Ok (neighborBytes v)) := by
  have h := emits_cons _ id (from_same _) _ _ v.kind _ bytes _ _
    (u8_emitter v.kind bytes)
    (emits_cons _ id (from_same _) _ _ v.code _ bytes _ _
      (u8_emitter v.code bytes)
      (emits_cons _ id (from_same _) _ _ v.checksum _ bytes _ _
        (int16_be_emitter v.checksum bytes)
        (emits_cons _ id (from_same _) _ _ v.flags _ bytes _ _
          (int32_be_emitter v.flags bytes)
          (emits_last _ id (from_same _) _ v.target bytes _
            (array_emitter v.target bytes)))))
  simp only [mapRefusal, thenOutcome] at h
  show EmitsAs _
    (ndp.fixed.Neighbor.Insts.Fictionet_codecLayoutLayoutANeighborFlawRecordNeighborFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutArray16Flaw.emitter v bytes) _
  unfold ndp.fixed.Neighbor.Insts.Fictionet_codecLayoutLayoutANeighborFlawRecordNeighborFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutArray16Flaw.emitter
  simp only [ndp.fixed.Neighbor.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairIntU32BePairArrayU816TupleFlawSeenPartsPairU8PairU8PairU16PairU32PairArrayU816Tuple.values,
    bind_ok]
  exact h

def redirectBytes (v : ndp.fixed.Redirect) : Wire.Bytes :=
  beBytes 1 v.kind.val ++ (beBytes 1 v.code.val ++
    (beBytes 2 v.checksum.val ++ (beBytes 4 v.reserved.val ++
    (v.target.val ++ v.destination.val))))

theorem redirect_emitter (v : ndp.fixed.Redirect) (bytes : Slice U8) :
    EmitsAs (RedirectLayout).emitEmitInst ((RedirectLayout).emitter v bytes)
      (.Ok (redirectBytes v)) := by
  have h := emits_cons _ id (from_same _) _ _ v.kind _ bytes _ _
    (u8_emitter v.kind bytes)
    (emits_cons _ id (from_same _) _ _ v.code _ bytes _ _
      (u8_emitter v.code bytes)
      (emits_cons _ id (from_same _) _ _ v.checksum _ bytes _ _
        (int16_be_emitter v.checksum bytes)
        (emits_cons _ id (from_same _) _ _ v.reserved _ bytes _ _
          (int32_be_emitter v.reserved bytes)
          (emits_cons _ id (from_same _) _ _ v.target _ bytes _ _
            (array_emitter v.target bytes)
            (emits_last _ id (from_same _) _ v.destination bytes _
              (array_emitter v.destination bytes))))))
  simp only [mapRefusal, thenOutcome] at h
  show EmitsAs _
    (ndp.fixed.Redirect.Insts.Fictionet_codecLayoutLayoutARedirectFlawRecordRedirectFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4SeqPutArray16PutArray16Flaw.emitter v bytes) _
  unfold ndp.fixed.Redirect.Insts.Fictionet_codecLayoutLayoutARedirectFlawRecordRedirectFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4SeqPutArray16PutArray16Flaw.emitter
  simp only [ndp.fixed.Redirect.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairIntU32BePairArrayU816PairArrayU816TupleFlawSeenPartsPairU8PairU8PairU16PairU32PairArrayU816PairArrayU816Tuple.values,
    bind_ok]
  exact h

theorem finish_spec (code : U8) (header : ndp.Header) :
    ndp.fixed.finish code header = ok
      (if code.val = 0 then .Ok (some header) else .Err .Code) := by
  by_cases h : code.val = 0 <;> simp [ndp.fixed.finish, UScalar.eq_equiv, h]

theorem fixed_solicitation_none
    (p p' : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (byte : U8)
    (h : ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse SolicitationWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise SolicitationFields)
      p byte = ok (.Ok none, p')) :
    ndp.fixed.Fixed.byte (.Solicitation p) byte =
      ok (.Ok none, .Solicitation p') := by
  simp [ndp.fixed.Fixed.byte, h, core.result.Result.Insts.CoreOpsTry.branch]

theorem fixed_solicitation_last
    (p p' : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (byte : U8) (wire : ndp.fixed.Solicitation)
    (h : ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse SolicitationWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise SolicitationFields)
      p byte = ok (.Ok (some wire), p')) :
    ndp.fixed.Fixed.byte (.Solicitation p) byte =
      ok (if wire.code.val = 0 then .Ok (some .RouterSolicitation) else .Err .Code,
        .Solicitation p') := by
  simp [ndp.fixed.Fixed.byte, h, finish_spec,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem fixed_solicitation_cut
    (p p' : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (byte : U8)
    (h : ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse SolicitationWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise SolicitationFields)
      p byte = ok (.Err .Cut, p')) :
    ndp.fixed.Fixed.byte (.Solicitation p) byte =
      ok (.Err .Cut, .Solicitation p') := by
  simp [ndp.fixed.Fixed.byte, h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

def solicitationResult :
    core.result.Result (Option ndp.fixed.Solicitation) ndp.Error →
      core.result.Result (Option ndp.Header) ndp.Error
  | .Ok none => .Ok none
  | .Ok (some wire) =>
    if wire.code.val = 0 then .Ok (some .RouterSolicitation) else .Err .Code
  | .Err error => .Err error

theorem fixed_solicitation_branch
    (p p' : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (byte : U8)
    (r : core.result.Result (Option ndp.fixed.Solicitation) ndp.Error)
    (h : ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse SolicitationWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise SolicitationFields)
      p byte = ok (r, p')) :
    ndp.fixed.Fixed.byte (.Solicitation p) byte =
      ok (solicitationResult r, .Solicitation p') := by
  cases r with
  | Ok value =>
    cases value with
    | none => exact fixed_solicitation_none p p' byte h
    | some wire => simpa [solicitationResult] using fixed_solicitation_last p p' byte wire h
  | Err error =>
    simp [ndp.fixed.Fixed.byte, h, solicitationResult,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

def advertisementResult :
    core.result.Result (Option ndp.fixed.Advertisement) ndp.Error →
      core.result.Result (Option ndp.Header) ndp.Error
  | .Ok none => .Ok none
  | .Ok (some wire) =>
    if wire.code.val = 0 then
      .Ok (some (.RouterAdvertisement wire.hop_limit
        (wire.flags &&& 128#u8 != 0#u8) (wire.flags &&& 64#u8 != 0#u8)
        wire.lifetime wire.reachable wire.retrans))
    else .Err .Code
  | .Err error => .Err error

theorem fixed_advertisement_branch
    (p p' : layout.Record ndp.fixed.Advertisement error.Flaw
      ndp.fixed.Advertisement.CODEC.Seen ndp.fixed.Advertisement.CODEC.Parts)
    (byte : U8)
    (r : core.result.Result (Option ndp.fixed.Advertisement) ndp.Error)
    (h : ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse AdvertisementWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise AdvertisementFields)
      p byte = ok (r, p')) :
    ndp.fixed.Fixed.byte (.Advertisement p) byte =
      ok (advertisementResult r, .Advertisement p') := by
  cases r with
  | Ok value =>
    cases value with
    | none => simp [ndp.fixed.Fixed.byte, h, advertisementResult,
        core.result.Result.Insts.CoreOpsTry.branch]
    | some wire =>
      simp [ndp.fixed.Fixed.byte, h, advertisementResult, finish_spec,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
  | Err error =>
    simp [ndp.fixed.Fixed.byte, h, advertisementResult,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

def neighborResult :
    core.result.Result (Option ndp.fixed.Neighbor) ndp.Error →
      Result (core.result.Result (Option ndp.Header) ndp.Error)
  | .Ok none => ok (.Ok none)
  | .Ok (some wire) => do
    let target ← lift (core.num.U128.from_be_bytes wire.target)
    let header ←
      if wire.kind = ndp.kind.NEIGHBOR_SOLICITATION then
        ok (ndp.Header.NeighborSolicitation target)
      else do
        let router ← lift (wire.flags &&& 2147483648#u32)
        let solicited ← lift (wire.flags &&& 1073741824#u32)
        let overrides ← lift (wire.flags &&& 536870912#u32)
        ok (ndp.Header.NeighborAdvertisement (router != 0#u32) (solicited != 0#u32)
          (overrides != 0#u32) target)
    ndp.fixed.finish wire.code header
  | .Err error => ok (.Err error)

theorem fixed_neighbor_branch
    (p p' : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (byte : U8)
    (r : core.result.Result (Option ndp.fixed.Neighbor) ndp.Error)
    (h : ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse NeighborWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise NeighborFields)
      p byte = ok (r, p')) :
    ndp.fixed.Fixed.byte (.Neighbor p) byte =
      (do
        let result ← neighborResult r
        ok (result, .Neighbor p')) := by
  cases r with
  | Ok value =>
    cases value with
    | none => simp [ndp.fixed.Fixed.byte, h, neighborResult,
        core.result.Result.Insts.CoreOpsTry.branch]
    | some wire =>
      simp [ndp.fixed.Fixed.byte, h, neighborResult,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
  | Err error =>
    simp [ndp.fixed.Fixed.byte, h, neighborResult,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

def redirectResult :
    core.result.Result (Option ndp.fixed.Redirect) ndp.Error →
      Result (core.result.Result (Option ndp.Header) ndp.Error)
  | .Ok none => ok (.Ok none)
  | .Ok (some wire) => do
    let target ← lift (core.num.U128.from_be_bytes wire.target)
    let destination ← lift (core.num.U128.from_be_bytes wire.destination)
    ndp.fixed.finish wire.code (ndp.Header.Redirect target destination)
  | .Err error => ok (.Err error)

theorem fixed_redirect_branch
    (p p' : layout.Record ndp.fixed.Redirect error.Flaw
      ndp.fixed.Redirect.CODEC.Seen ndp.fixed.Redirect.CODEC.Parts)
    (byte : U8)
    (r : core.result.Result (Option ndp.fixed.Redirect) ndp.Error)
    (h : ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse RedirectWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise RedirectFields)
      p byte = ok (r, p')) :
    ndp.fixed.Fixed.byte (.Redirect p) byte =
      (do
        let result ← redirectResult r
        ok (result, .Redirect p')) := by
  cases r with
  | Ok value =>
    cases value with
    | none => simp [ndp.fixed.Fixed.byte, h, redirectResult,
        core.result.Result.Insts.CoreOpsTry.branch]
    | some wire =>
      simp [ndp.fixed.Fixed.byte, h, redirectResult,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
  | Err error =>
    simp [ndp.fixed.Fixed.byte, h, redirectResult,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

def fixedScan (self : ndp.fixed.Fixed) (byte : U8) :
    Result (core.result.Result (Option ndp.Header) ndp.Error × ndp.fixed.Fixed) := do
  match self with
  | .Start => ok (.Err .Type, .Start)
  | .Solicitation parser =>
    let (r, next) ← ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse SolicitationWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise SolicitationFields)
      parser byte
    ok (solicitationResult r, .Solicitation next)
  | .Advertisement parser =>
    let (r, next) ← ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse AdvertisementWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise AdvertisementFields)
      parser byte
    ok (advertisementResult r, .Advertisement next)
  | .Neighbor parser =>
    let (r, next) ← ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse NeighborWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise NeighborFields)
      parser byte
    let result ← neighborResult r
    ok (result, .Neighbor next)
  | .Redirect parser =>
    let (r, next) ← ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse RedirectWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise RedirectFields)
      parser byte
    let result ← redirectResult r
    ok (result, .Redirect next)

def fixedStep (self : ndp.fixed.Fixed) (byte : U8) :
    Result (core.result.Result (Option ndp.Header) ndp.Error × ndp.fixed.Fixed) :=
  match self with
  | .Start =>
    match byte with
    | 133#uscalar => do
      let parser ← (SolicitationLayout).parser
      fixedScan (.Solicitation parser) byte
    | 134#uscalar => do
      let parser ← (AdvertisementLayout).parser
      fixedScan (.Advertisement parser) byte
    | 135#uscalar | 136#uscalar => do
      let parser ← (NeighborLayout).parser
      fixedScan (.Neighbor parser) byte
    | 137#uscalar => do
      let parser ← (RedirectLayout).parser
      fixedScan (.Redirect parser) byte
    | _ => ok (.Err .Type, .Start)
  | other => fixedScan other byte

theorem fixed_scan_nonstart (self : ndp.fixed.Fixed) (byte : U8)
    (hself : self ≠ .Start) :
    ndp.fixed.Fixed.byte self byte = fixedScan self byte := by
  cases self with
  | Start => exact False.elim (hself rfl)
  | Solicitation parser =>
    unfold fixedScan
    simp only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Std.bind (ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse SolicitationWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise SolicitationFields)
      parser byte))
    funext x
    obtain ⟨r, next⟩ := x
    cases r with
    | Ok value =>
      cases value <;> simp [solicitationResult, core.result.Result.Insts.CoreOpsTry.branch,
        finish_spec]
    | Err error =>
      simp [solicitationResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | Advertisement parser =>
    unfold fixedScan
    simp only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Std.bind (ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse AdvertisementWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise AdvertisementFields)
      parser byte))
    funext x
    obtain ⟨r, next⟩ := x
    cases r with
    | Ok value =>
      cases value <;> simp [advertisementResult,
        core.result.Result.Insts.CoreOpsTry.branch, finish_spec, lift]
    | Err error =>
      simp [advertisementResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | Neighbor parser =>
    unfold fixedScan
    simp only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Std.bind (ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse NeighborWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise NeighborFields)
      parser byte))
    funext x
    obtain ⟨r, next⟩ := x
    cases r with
    | Ok value =>
      cases value <;> simp [neighborResult,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
    | Err error =>
      simp [neighborResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | Redirect parser =>
    unfold fixedScan
    simp only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Std.bind (ndp.fixed.read
      (layout.Record.Insts.Fictionet_codecParseParse RedirectWires)
      (layout.Record.Insts.Fictionet_codecParseBytewise RedirectFields)
      parser byte))
    funext x
    obtain ⟨r, next⟩ := x
    cases r with
    | Ok value =>
      cases value <;> simp [redirectResult,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
    | Err error =>
      simp [redirectResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem fixed_byte_step (self : ndp.fixed.Fixed) (byte : U8) :
    ndp.fixed.Fixed.byte self byte = fixedStep self byte := by
  cases self with
  | Start =>
    unfold fixedStep
    simp only [ndp.fixed.Fixed.byte, bind_ok, ↓reduceIte]
    split
    · apply congrArg (Std.bind (SolicitationLayout).parser)
      funext parser
      simpa only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
        using fixed_scan_nonstart (.Solicitation parser) (133#8#uscalar) (by simp)
    · apply congrArg (Std.bind (AdvertisementLayout).parser)
      funext parser
      simpa only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
        using fixed_scan_nonstart (.Advertisement parser) (134#8#uscalar) (by simp)
    · apply congrArg (Std.bind (NeighborLayout).parser)
      funext parser
      simpa only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
        using fixed_scan_nonstart (.Neighbor parser) (135#8#uscalar) (by simp)
    · apply congrArg (Std.bind (NeighborLayout).parser)
      funext parser
      simpa only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
        using fixed_scan_nonstart (.Neighbor parser) (136#8#uscalar) (by simp)
    · apply congrArg (Std.bind (RedirectLayout).parser)
      funext parser
      simpa only [ndp.fixed.Fixed.byte, bind_ok, Bool.false_eq_true, ↓reduceIte]
        using fixed_scan_nonstart (.Redirect parser) (137#8#uscalar) (by simp)
    · simp
  | Solicitation parser => exact fixed_scan_nonstart _ byte (by simp)
  | Advertisement parser => exact fixed_scan_nonstart _ byte (by simp)
  | Neighbor parser => exact fixed_scan_nonstart _ byte (by simp)
  | Redirect parser => exact fixed_scan_nonstart _ byte (by simp)

theorem fixed_unknown_type (byte : U8)
    (h133 : byte ≠ 133#u8) (h134 : byte ≠ 134#u8)
    (h135 : byte ≠ 135#u8) (h136 : byte ≠ 136#u8)
    (h137 : byte ≠ 137#u8) :
    ndp.fixed.Fixed.byte .Start byte = ok (.Err .Type, .Start) := by
  rw [fixed_byte_step]
  dsimp only [fixedStep]
  split
  · exact False.elim (h133 (by decide +kernel))
  · exact False.elim (h134 (by decide +kernel))
  · exact False.elim (h135 (by decide +kernel))
  · exact False.elim (h136 (by decide +kernel))
  · exact False.elim (h137 (by decide +kernel))
  · rfl

theorem read_none {P O : Type} (parse : fictionet_codec.parse.Parse P O fictionet_codec.error.Flaw)
    (bytewise : fictionet_codec.parse.Bytewise P) (parser parser1 parser2 : P)
    (byte : U8)
    (hb : bytewise.byte parser byte = ok parser1)
    (hn : parse.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next parser1 =
      ok (none, parser2)) :
    ndp.fixed.read parse bytewise parser byte = ok (.Ok none, parser2) := by
  simp [ndp.fixed.read, hb, hn]

theorem read_last {P O : Type} (parse : fictionet_codec.parse.Parse P O fictionet_codec.error.Flaw)
    (bytewise : fictionet_codec.parse.Bytewise P) (parser parser1 parser2 : P)
    (byte : U8) (value : O)
    (hb : bytewise.byte parser byte = ok parser1)
    (hn : parse.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next parser1 =
      ok (some (.Ok (.Last value)), parser2)) :
    ndp.fixed.read parse bytewise parser byte = ok (.Ok (some value), parser2) := by
  simp [ndp.fixed.read, hb, hn]

theorem read_more {P O : Type} (parse : fictionet_codec.parse.Parse P O fictionet_codec.error.Flaw)
    (bytewise : fictionet_codec.parse.Bytewise P) (parser parser1 parser2 : P)
    (byte : U8) (more : O)
    (hb : bytewise.byte parser byte = ok parser1)
    (hn : parse.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next parser1 =
      ok (some (.Ok (.More more)), parser2)) :
    ndp.fixed.read parse bytewise parser byte = ok (.Err .Cut, parser2) := by
  simp [ndp.fixed.read, hb, hn]

theorem read_error {P O : Type} (parse : fictionet_codec.parse.Parse P O fictionet_codec.error.Flaw)
    (bytewise : fictionet_codec.parse.Bytewise P) (parser parser1 parser2 : P)
    (byte : U8) (flaw : fictionet_codec.error.Flaw)
    (hb : bytewise.byte parser byte = ok parser1)
    (hn : parse.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next parser1 =
      ok (some (.Err flaw), parser2)) :
    ndp.fixed.read parse bytewise parser byte = ok (.Err .Cut, parser2) := by
  simp [ndp.fixed.read, hb, hn]

theorem read_open_from {T V P E : Type}
    (L : layout.Layout T V error.Flaw P E error.Flaw)
    (p0 p : P) (D : Wire.Bytes → Verdict V error.Flaw)
    (l : Wire.Bytes) (byte : U8)
    (hR : (layoutParser L).ReadsFrom p0 D)
    (hfeed : (layoutParser L).feed p0 l = (p, []))
    (hshort : ∃ ending, D l = .short ending)
    (hnext : ∃ ending, D (l ++ [byte]) = .short ending) :
    ∃ p', ndp.fixed.read L.parseParseInst L.parseBytewiseInst p byte =
      ok (.Ok none, p') ∧
      (layoutParser L).feed p0 (l ++ [byte]) = (p', []) := by
  let m := layoutParser L
  obtain ⟨ending, he⟩ := hshort
  have hm := hR.meets l
  rw [he] at hm
  obtain ⟨s, hs, hfull, _, _⟩ := hm
  rw [hfeed] at hs
  have hp : s = p := (Prod.mk.inj hs).1.symm
  subst s
  have hreach : m.Reach p0 p := by
    have hr := m.feed_reach (Parser.Reach.start : m.Reach p0 p0) l
    rw [hfeed] at hr
    exact hr
  have hb := hR.lawful.byte_eq p hreach byte
  have hf : m.full p = false := hfull
  have hfeed1 : m.feed p0 (l ++ [byte]) = (m.byte p byte, []) := by
    rw [m.feed_append_eq l [byte] hfeed]
    simp [Parser.feed, CodecInputProofs.feed, hf]
  obtain ⟨ending1, he1⟩ := hnext
  have hm1 := hR.meets (l ++ [byte])
  rw [he1] at hm1
  obtain ⟨s1, hs1, _, hn1, _⟩ := hm1
  rw [hfeed1] at hs1
  have hp1 : s1 = m.byte p byte := (Prod.mk.inj hs1).1.symm
  subst s1
  refine ⟨m.byte p byte, ?_, hfeed1⟩
  exact read_none L.parseParseInst L.parseBytewiseInst p _ _ byte
    (by simpa [m, layoutParser] using hb)
    (by simpa [m, layoutParser] using hn1)

theorem read_last_from {T V P E : Type}
    (L : layout.Layout T V error.Flaw P E error.Flaw)
    (p0 p : P) (D : Wire.Bytes → Verdict V error.Flaw)
    (l : Wire.Bytes) (byte : U8) (value : V) (count : Nat)
    (hR : (layoutParser L).ReadsFrom p0 D)
    (hfeed : (layoutParser L).feed p0 l = (p, []))
    (hshort : ∃ ending, D l = .short ending)
    (hnext : D (l ++ [byte]) = .last value count) :
    ∃ p', ndp.fixed.read L.parseParseInst L.parseBytewiseInst p byte =
      ok (.Ok (some value), p') ∧
      (layoutParser L).feed p0 (l ++ [byte]) = ((layoutParser L).byte p byte, []) := by
  let m := layoutParser L
  obtain ⟨ending, he⟩ := hshort
  have hm := hR.meets l
  rw [he] at hm
  obtain ⟨s, hs, hfull, _, _⟩ := hm
  rw [hfeed] at hs
  have hp : s = p := (Prod.mk.inj hs).1.symm
  subst s
  have hreach : m.Reach p0 p := by
    have hr := m.feed_reach (Parser.Reach.start : m.Reach p0 p0) l
    rw [hfeed] at hr
    exact hr
  have hb := hR.lawful.byte_eq p hreach byte
  have hf : m.full p = false := hfull
  have hfeed1 : m.feed p0 (l ++ [byte]) = (m.byte p byte, []) := by
    rw [m.feed_append_eq l [byte] hfeed]
    simp [Parser.feed, CodecInputProofs.feed, hf]
  have hm1 := hR.meets (l ++ [byte])
  rw [hnext] at hm1
  obtain ⟨_, s1, s2, hs1, _, hn1⟩ := hm1
  rw [hfeed1] at hs1
  have hp1 : s1 = m.byte p byte := (Prod.mk.inj hs1).1.symm
  subst s1
  refine ⟨s2, ?_, hfeed1⟩
  exact read_last L.parseParseInst L.parseBytewiseInst p _ _ byte value
    (by simpa [m, layoutParser] using hb)
    (by simpa [m, layoutParser] using hn1)

theorem solicitation_open
    (p0 p : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (SolicitationLayout).parser = ok p0)
    (hfeed : (layoutParser SolicitationLayout).feed p0 pre = (p, []))
    (hlen : pre.length + 1 < 8) :
    ∃ p', ndp.fixed.Fixed.byte (.Solicitation p) byte =
      ok (.Ok none, .Solicitation p') ∧
      (layoutParser SolicitationLayout).feed p0 (pre ++ [byte]) = (p', []) := by
  have hR := LinkNdSolicitation.solicitation_reads p0 hp0
  have hs : ∃ ending, LinkNdSolicitation.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdSolicitation.wireReads, show ¬ 8 ≤ pre.length by omega]
  have hn : ∃ ending, LinkNdSolicitation.wireReads (pre ++ [byte]) = .short ending := by
    refine ⟨if pre ++ [byte] = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdSolicitation.wireReads]
    omega
  obtain ⟨p', hr, hf⟩ :=
    read_open_from SolicitationLayout p0 p LinkNdSolicitation.wireReads pre byte
      hR hfeed hs hn
  refine ⟨p', ?_, hf⟩
  exact fixed_solicitation_none p p' byte (by simpa using hr)

theorem solicitation_last
    (p0 p : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (SolicitationLayout).parser = ok p0)
    (hfeed : (layoutParser SolicitationLayout).feed p0 pre = (p, []))
    (hlen : pre.length = 7) :
    ∃ p', ndp.fixed.Fixed.byte (.Solicitation p) byte =
      ok (if (LinkNdSolicitation.wireValue (pre ++ [byte])).code.val = 0
        then .Ok (some .RouterSolicitation) else .Err .Code, .Solicitation p') := by
  have hR := LinkNdSolicitation.solicitation_reads p0 hp0
  have hs : ∃ ending, LinkNdSolicitation.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdSolicitation.wireReads, show ¬ 8 ≤ pre.length by omega]
  have hn : LinkNdSolicitation.wireReads (pre ++ [byte]) =
      .last (LinkNdSolicitation.wireValue (pre ++ [byte])) 8 := by
    simp [LinkNdSolicitation.wireReads, hlen]
  obtain ⟨p', hr, _⟩ :=
    read_last_from SolicitationLayout p0 p LinkNdSolicitation.wireReads pre byte
      (LinkNdSolicitation.wireValue (pre ++ [byte])) 8 hR hfeed hs hn
  exact ⟨p', fixed_solicitation_last p p' byte _ (by simpa using hr)⟩

def fixedRun : ndp.fixed.Fixed → Wire.Bytes →
    Result (core.result.Result (Option ndp.Header) ndp.Error × ndp.fixed.Fixed)
  | state, [] => ok (.Ok none, state)
  | state, byte :: rest => do
    let (result, next) ← ndp.fixed.Fixed.byte state byte
    match result with
    | .Ok none => fixedRun next rest
    | _ => ok (result, next)

theorem fixed_run_append_terminal (state : ndp.fixed.Fixed)
    (bytes suffix : Wire.Bytes)
    (result : core.result.Result (Option ndp.Header) ndp.Error)
    (next : ndp.fixed.Fixed)
    (hrun : fixedRun state bytes = ok (result, next))
    (hterminal : result ≠ .Ok none) :
    fixedRun state (bytes ++ suffix) = ok (result, next) := by
  induction bytes generalizing state with
  | nil =>
    simp [fixedRun] at hrun
    exact False.elim (hterminal hrun.1.symm)
  | cons byte rest ih =>
    cases hb : ndp.fixed.Fixed.byte state byte with
    | vis e k => simp [fixedRun, hb] at hrun
    | div => simp [fixedRun, hb] at hrun
    | ret pair =>
      obtain ⟨r, p⟩ := pair
      cases r with
      | Ok opt =>
        cases opt with
        | none =>
          simp [fixedRun, hb] at hrun ⊢
          exact ih p hrun
        | some header => simpa [fixedRun, hb] using hrun
      | Err e => simpa [fixedRun, hb] using hrun

theorem fixed_run_open_generic {P : Type} (wrap : P → ndp.fixed.Fixed)
    (feed : P → Wire.Bytes → P × Wire.Bytes) (p0 p : P)
    (n : Nat) (pre suffix : Wire.Bytes)
    (step : ∀ p pre byte, feed p0 pre = (p, []) → pre.length + 1 < n →
      ∃ p', ndp.fixed.Fixed.byte (wrap p) byte =
        ok (.Ok none, wrap p') ∧ feed p0 (pre ++ [byte]) = (p', []))
    (hfeed : feed p0 pre = (p, []))
    (hbound : pre.length + suffix.length < n) :
    ∃ p', fixedRun (wrap p) suffix = ok (.Ok none, wrap p') ∧
      feed p0 (pre ++ suffix) = (p', []) := by
  induction suffix generalizing pre p with
  | nil =>
    refine ⟨p, by simp [fixedRun], ?_⟩
    simpa using hfeed
  | cons byte rest ih =>
    have hlen : pre.length + 1 < n := by simp at hbound; omega
    obtain ⟨p1, hbyte, hfeed1⟩ := step p pre byte hfeed hlen
    have hbound1 : (pre ++ [byte]).length + rest.length < n := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hbound ⊢
      omega
    obtain ⟨p2, hrun, hfeed2⟩ := ih p1 (pre ++ [byte]) hfeed1 hbound1
    refine ⟨p2, ?_, ?_⟩
    · simp [fixedRun, hbyte, hrun]
    · simpa [List.append_assoc] using hfeed2

theorem fixed_run_last_generic {P : Type} (wrap : P → ndp.fixed.Fixed)
    (feed : P → Wire.Bytes → P × Wire.Bytes) (p0 p : P)
    (n : Nat) (result : Wire.Bytes →
      core.result.Result (Option ndp.Header) ndp.Error)
    (pre suffix : Wire.Bytes)
    (stepOpen : ∀ p pre byte, feed p0 pre = (p, []) → pre.length + 1 < n →
      ∃ p', ndp.fixed.Fixed.byte (wrap p) byte =
        ok (.Ok none, wrap p') ∧ feed p0 (pre ++ [byte]) = (p', []))
    (stepLast : ∀ p pre byte, feed p0 pre = (p, []) → pre.length + 1 = n →
      ∃ p', ndp.fixed.Fixed.byte (wrap p) byte =
        ok (result (pre ++ [byte]), wrap p'))
    (hfeed : feed p0 pre = (p, []))
    (hpre : pre.length < n)
    (hbound : pre.length + suffix.length = n) :
    ∃ p', fixedRun (wrap p) suffix =
      ok (result (pre ++ suffix), wrap p') := by
  induction suffix generalizing pre p with
  | nil => simp at hbound; omega
  | cons byte rest ih =>
    by_cases hmore : pre.length + 1 < n
    · obtain ⟨p1, hbyte, hfeed1⟩ := stepOpen p pre byte hfeed hmore
      have hpre1 : (pre ++ [byte]).length < n := by simp; omega
      have hbound1 : (pre ++ [byte]).length + rest.length = n := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hbound ⊢
        omega
      obtain ⟨p2, hrun⟩ := ih p1 (pre ++ [byte]) hfeed1 hpre1 hbound1
      refine ⟨p2, ?_⟩
      simpa [fixedRun, hbyte, List.append_assoc] using hrun
    · have hfinal : pre.length + 1 = n := by
        simp only [List.length_cons] at hbound
        omega
      have hrest : rest = [] := by
        have hz : rest.length = 0 := by
          simp only [List.length_cons] at hbound
          omega
        exact List.length_eq_zero_iff.mp hz
      subst rest
      obtain ⟨p1, hbyte⟩ := stepLast p pre byte hfeed hfinal
      refine ⟨p1, ?_⟩
      cases hres : result (pre ++ [byte]) with
      | Ok value =>
        cases value <;> simp [fixedRun, hbyte, hres]
      | Err error => simp [fixedRun, hbyte, hres]

theorem solicitation_run_open
    (p0 p : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (pre suffix : Wire.Bytes)
    (hp0 : (SolicitationLayout).parser = ok p0)
    (hfeed : (layoutParser SolicitationLayout).feed p0 pre = (p, []))
    (hbound : pre.length + suffix.length < 8) :
    ∃ p', fixedRun (.Solicitation p) suffix =
      ok (.Ok none, .Solicitation p') ∧
      (layoutParser SolicitationLayout).feed p0 (pre ++ suffix) = (p', []) := by
  induction suffix generalizing pre p with
  | nil =>
    refine ⟨p, by simp [fixedRun], ?_⟩
    simpa using hfeed
  | cons byte rest ih =>
    have hlen : pre.length + 1 < 8 := by simp at hbound; omega
    obtain ⟨p1, hbyte, hfeed1⟩ := solicitation_open p0 p pre byte hp0 hfeed hlen
    have hbound1 : (pre ++ [byte]).length + rest.length < 8 := by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨p2, hrun, hfeed2⟩ :=
      ih p1 (pre ++ [byte]) hfeed1 hbound1
    refine ⟨p2, ?_, ?_⟩
    · simp [fixedRun, hbyte, hrun]
    · simpa [List.append_assoc] using hfeed2

theorem solicitation_run_last
    (p0 p : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (pre suffix : Wire.Bytes)
    (hp0 : (SolicitationLayout).parser = ok p0)
    (hfeed : (layoutParser SolicitationLayout).feed p0 pre = (p, []))
    (hpre : pre.length < 8)
    (hbound : pre.length + suffix.length = 8) :
    ∃ p', fixedRun (.Solicitation p) suffix =
      ok (if (LinkNdSolicitation.wireValue (pre ++ suffix)).code.val = 0
        then .Ok (some .RouterSolicitation) else .Err .Code,
        .Solicitation p') := by
  induction suffix generalizing pre p with
  | nil => simp at hbound; omega
  | cons byte rest ih =>
    by_cases hmore : pre.length + 1 < 8
    · obtain ⟨p1, hbyte, hfeed1⟩ := solicitation_open p0 p pre byte hp0 hfeed hmore
      have hpre1 : (pre ++ [byte]).length < 8 := by simp; omega
      have hbound1 : (pre ++ [byte]).length + rest.length = 8 := by
        simp only [List.length_append, List.length_cons,
          List.length_nil] at hbound ⊢
        omega
      obtain ⟨p2, hrun⟩ := ih p1 (pre ++ [byte]) hfeed1 hpre1 hbound1
      refine ⟨p2, ?_⟩
      simpa [fixedRun, hbyte, List.append_assoc] using hrun
    · have hseven : pre.length = 7 := by
        simp only [List.length_cons] at hbound
        omega
      have hrest : rest = [] := by
        have hz : rest.length = 0 := by
          simp only [List.length_cons] at hbound
          omega
        exact List.length_eq_zero_iff.mp hz
      subst rest
      obtain ⟨p1, hbyte⟩ := solicitation_last p0 p pre byte hp0 hfeed hseven
      refine ⟨p1, ?_⟩
      by_cases hc : (LinkNdSolicitation.wireValue (pre ++ [byte])).code.val = 0
      · simp [fixedRun, hbyte, hc]
      · simp [fixedRun, hbyte, hc]

theorem solicitation_first
    (p0 : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (hp0 : (SolicitationLayout).parser = ok p0) :
    ∃ p1, ndp.fixed.Fixed.byte .Start (133#8#uscalar) =
      ok (.Ok none, .Solicitation p1) ∧
      (layoutParser SolicitationLayout).feed p0 [133#8#uscalar] = (p1, []) := by
  have hnil : (layoutParser SolicitationLayout).feed p0 [] = (p0, []) := by
    simp [Parser.feed, CodecInputProofs.feed]
  obtain ⟨p1, hbyte, hfeed⟩ :=
    solicitation_open p0 p0 [] (133#8#uscalar) hp0 hnil (by decide)
  have hscan : fixedScan (.Solicitation p0) (133#8#uscalar) =
      ok (.Ok none, .Solicitation p1) := by
    rw [← fixed_scan_nonstart (.Solicitation p0) (133#8#uscalar) (by simp)]
    exact hbyte
  refine ⟨p1, ?_, hfeed⟩
  rw [fixed_byte_step]
  change (do
    let parser ← (SolicitationLayout).parser
    fixedScan (.Solicitation parser) (133#8#uscalar)) =
      ok (.Ok none, .Solicitation p1)
  rw [hp0]
  simpa using hscan

theorem solicitation_short (rest : Wire.Bytes) (hlen : rest.length < 7)
    (p0 : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (hp0 : (SolicitationLayout).parser = ok p0) :
    ∃ p, fixedRun .Start ((133#8#uscalar) :: rest) =
      ok (.Ok none, .Solicitation p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := solicitation_first p0 hp0
  obtain ⟨p2, hrun, _⟩ :=
    solicitation_run_open p0 p1 [133#8#uscalar] rest hp0 hfeed (by simp; omega)
  refine ⟨p2, ?_⟩
  simp [fixedRun, hfirst, hrun]

theorem solicitation_complete (rest : Wire.Bytes) (hlen : rest.length = 7)
    (p0 : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (hp0 : (SolicitationLayout).parser = ok p0) :
    ∃ p, fixedRun .Start ((133#8#uscalar) :: rest) =
      ok (if (LinkNdSolicitation.wireValue ((133#8#uscalar) :: rest)).code.val = 0
        then .Ok (some .RouterSolicitation) else .Err .Code,
        .Solicitation p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := solicitation_first p0 hp0
  obtain ⟨p2, hrun⟩ :=
    solicitation_run_last p0 p1 [133#8#uscalar] rest hp0 hfeed (by decide)
      (by simp [hlen])
  refine ⟨p2, ?_⟩
  simpa [fixedRun, hfirst] using hrun

theorem solicitation_code (rest : Wire.Bytes) (hlen : rest.length = 7) :
    (LinkNdSolicitation.wireValue ((133#8#uscalar : U8) :: rest)).code.val =
      Link.byteAt (((133#8#uscalar : U8) :: rest).map Link.ofWire) 1 := by
  cases rest with
  | nil => simp at hlen
  | cons code tail =>
    rw [LinkWire.byteAt_map]
    simp [LinkNdSolicitation.wireValue, LinkNdSolicitation.number,
      beNat]
    change code.val % 256 = code.val
    exact Nat.mod_eq_of_lt (by scalar_tac)

theorem solicitation_semantic (rest : Wire.Bytes) (hlen : rest.length = 7)
    (p0 : layout.Record ndp.fixed.Solicitation error.Flaw
      ndp.fixed.Solicitation.CODEC.Seen ndp.fixed.Solicitation.CODEC.Parts)
    (hp0 : (SolicitationLayout).parser = ok p0) :
    ∃ p, fixedRun .Start ((133#8#uscalar : U8) :: rest) =
      ok (if Link.byteAt (((133#8#uscalar : U8) :: rest).map Link.ofWire) 1 = 0
        then .Ok (some .RouterSolicitation) else .Err .Code,
        .Solicitation p) ∧
      Link.Nd.bodyOf .routerSolicitation
        (((133#8#uscalar : U8) :: rest).map Link.ofWire) = .rs := by
  obtain ⟨p, hrun⟩ := solicitation_complete rest hlen p0 hp0
  refine ⟨p, ?_, rfl⟩
  simpa [solicitation_code rest hlen] using hrun

theorem advertisement_open
    (p0 p : layout.Record ndp.fixed.Advertisement error.Flaw
      ndp.fixed.Advertisement.CODEC.Seen ndp.fixed.Advertisement.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (AdvertisementLayout).parser = ok p0)
    (hfeed : (layoutParser AdvertisementLayout).feed p0 pre = (p, []))
    (hlen : pre.length + 1 < 16) :
    ∃ p', ndp.fixed.Fixed.byte (.Advertisement p) byte =
      ok (.Ok none, .Advertisement p') ∧
      (layoutParser AdvertisementLayout).feed p0 (pre ++ [byte]) = (p', []) := by
  have hR := LinkNdAdvertisement.advertisement_reads p0 hp0
  have hs : ∃ ending, LinkNdAdvertisement.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdAdvertisement.wireReads, show ¬ 16 ≤ pre.length by omega]
  have hn : ∃ ending, LinkNdAdvertisement.wireReads (pre ++ [byte]) = .short ending := by
    refine ⟨if pre ++ [byte] = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdAdvertisement.wireReads]
    omega
  obtain ⟨p', hr, hf⟩ :=
    read_open_from AdvertisementLayout p0 p LinkNdAdvertisement.wireReads pre byte
      hR hfeed hs hn
  refine ⟨p', ?_, hf⟩
  simpa [advertisementResult] using fixed_advertisement_branch p p' byte
    (.Ok none) (by simpa using hr)

theorem advertisement_last
    (p0 p : layout.Record ndp.fixed.Advertisement error.Flaw
      ndp.fixed.Advertisement.CODEC.Seen ndp.fixed.Advertisement.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (AdvertisementLayout).parser = ok p0)
    (hfeed : (layoutParser AdvertisementLayout).feed p0 pre = (p, []))
    (hlen : pre.length = 15) :
    ∃ p', ndp.fixed.Fixed.byte (.Advertisement p) byte =
      ok (advertisementResult (.Ok (some
        (LinkNdAdvertisement.wireValue (pre ++ [byte])))), .Advertisement p') := by
  have hR := LinkNdAdvertisement.advertisement_reads p0 hp0
  have hs : ∃ ending, LinkNdAdvertisement.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdAdvertisement.wireReads, show ¬ 16 ≤ pre.length by omega]
  have hn : LinkNdAdvertisement.wireReads (pre ++ [byte]) =
      .last (LinkNdAdvertisement.wireValue (pre ++ [byte])) 16 := by
    simp [LinkNdAdvertisement.wireReads, hlen]
  obtain ⟨p', hr, _⟩ :=
    read_last_from AdvertisementLayout p0 p LinkNdAdvertisement.wireReads pre byte
      (LinkNdAdvertisement.wireValue (pre ++ [byte])) 16 hR hfeed hs hn
  exact ⟨p', fixed_advertisement_branch p p' byte _ (by simpa using hr)⟩

theorem advertisement_first
    (p0 : layout.Record ndp.fixed.Advertisement error.Flaw
      ndp.fixed.Advertisement.CODEC.Seen ndp.fixed.Advertisement.CODEC.Parts)
    (hp0 : (AdvertisementLayout).parser = ok p0) :
    ∃ p1, ndp.fixed.Fixed.byte .Start (134#8#uscalar) =
      ok (.Ok none, .Advertisement p1) ∧
      (layoutParser AdvertisementLayout).feed p0 [134#8#uscalar] = (p1, []) := by
  have hnil : (layoutParser AdvertisementLayout).feed p0 [] = (p0, []) := by
    simp [Parser.feed, CodecInputProofs.feed]
  obtain ⟨p1, hbyte, hfeed⟩ :=
    advertisement_open p0 p0 [] (134#8#uscalar) hp0 hnil (by decide)
  have hscan : fixedScan (.Advertisement p0) (134#8#uscalar) =
      ok (.Ok none, .Advertisement p1) := by
    rw [← fixed_scan_nonstart (.Advertisement p0) (134#8#uscalar) (by simp)]
    exact hbyte
  refine ⟨p1, ?_, hfeed⟩
  rw [fixed_byte_step]
  change (do
    let parser ← (AdvertisementLayout).parser
    fixedScan (.Advertisement parser) (134#8#uscalar)) =
      ok (.Ok none, .Advertisement p1)
  rw [hp0]
  simpa using hscan

theorem advertisement_short (rest : Wire.Bytes) (hlen : rest.length < 15)
    (p0 : layout.Record ndp.fixed.Advertisement error.Flaw
      ndp.fixed.Advertisement.CODEC.Seen ndp.fixed.Advertisement.CODEC.Parts)
    (hp0 : (AdvertisementLayout).parser = ok p0) :
    ∃ p, fixedRun .Start ((134#8#uscalar) :: rest) =
      ok (.Ok none, .Advertisement p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := advertisement_first p0 hp0
  obtain ⟨p2, hrun, _⟩ :=
    fixed_run_open_generic ndp.fixed.Fixed.Advertisement
      (layoutParser AdvertisementLayout).feed p0 p1 16 [134#8#uscalar] rest
      (fun p pre byte hf hl => advertisement_open p0 p pre byte hp0 hf hl)
      hfeed (by simp; omega)
  refine ⟨p2, ?_⟩
  simp [fixedRun, hfirst, hrun]

theorem advertisement_complete (rest : Wire.Bytes) (hlen : rest.length = 15)
    (p0 : layout.Record ndp.fixed.Advertisement error.Flaw
      ndp.fixed.Advertisement.CODEC.Seen ndp.fixed.Advertisement.CODEC.Parts)
    (hp0 : (AdvertisementLayout).parser = ok p0) :
    ∃ p, fixedRun .Start ((134#8#uscalar) :: rest) =
      ok (advertisementResult (.Ok (some
        (LinkNdAdvertisement.wireValue ((134#8#uscalar) :: rest)))),
        .Advertisement p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := advertisement_first p0 hp0
  obtain ⟨p2, hrun⟩ :=
    fixed_run_last_generic ndp.fixed.Fixed.Advertisement
      (layoutParser AdvertisementLayout).feed p0 p1 16
      (fun l => advertisementResult (.Ok (some (LinkNdAdvertisement.wireValue l))))
      [134#8#uscalar] rest
      (fun p pre byte hf hl => advertisement_open p0 p pre byte hp0 hf hl)
      (fun p pre byte hf hl => advertisement_last p0 p pre byte hp0 hf (by omega))
      hfeed (by decide) (by simp [hlen])
  refine ⟨p2, ?_⟩
  simpa [fixedRun, hfirst] using hrun

def advertisementHeader (wire : ndp.fixed.Advertisement) : ndp.Header :=
  .RouterAdvertisement wire.hop_limit
    (wire.flags &&& 128#u8 != 0#u8) (wire.flags &&& 64#u8 != 0#u8)
    wire.lifetime wire.reachable wire.retrans

def neighborHeader (wire : ndp.fixed.Neighbor) : ndp.Header :=
  let target := core.num.U128.from_be_bytes wire.target
  if wire.kind = ndp.kind.NEIGHBOR_SOLICITATION then
    .NeighborSolicitation target
  else
    .NeighborAdvertisement
      (wire.flags &&& 2147483648#u32 != 0#u32)
      (wire.flags &&& 1073741824#u32 != 0#u32)
      (wire.flags &&& 536870912#u32 != 0#u32) target

def neighborOutcome (wire : ndp.fixed.Neighbor) :
    core.result.Result (Option ndp.Header) ndp.Error :=
  if wire.code.val = 0 then .Ok (some (neighborHeader wire)) else .Err .Code

theorem neighbor_result_none : neighborResult (.Ok none) = ok (.Ok none) := rfl

theorem neighbor_result_last (wire : ndp.fixed.Neighbor) :
    neighborResult (.Ok (some wire)) = ok (neighborOutcome wire) := by
  by_cases hk : wire.kind = ndp.kind.NEIGHBOR_SOLICITATION <;>
    simp [neighborResult, neighborOutcome, neighborHeader, lift, finish_spec, hk]

theorem neighbor_open
    (p0 p : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (NeighborLayout).parser = ok p0)
    (hfeed : (layoutParser NeighborLayout).feed p0 pre = (p, []))
    (hlen : pre.length + 1 < 24) :
    ∃ p', ndp.fixed.Fixed.byte (.Neighbor p) byte =
      ok (.Ok none, .Neighbor p') ∧
      (layoutParser NeighborLayout).feed p0 (pre ++ [byte]) = (p', []) := by
  have hR := LinkNdNeighbor.neighbor_reads p0 hp0
  have hs : ∃ ending, LinkNdNeighbor.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdNeighbor.wireReads, show ¬ 24 ≤ pre.length by omega]
  have hn : ∃ ending, LinkNdNeighbor.wireReads (pre ++ [byte]) = .short ending := by
    refine ⟨if pre ++ [byte] = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdNeighbor.wireReads]
    omega
  obtain ⟨p', hr, hf⟩ :=
    read_open_from NeighborLayout p0 p LinkNdNeighbor.wireReads pre byte
      hR hfeed hs hn
  refine ⟨p', ?_, hf⟩
  have hb := fixed_neighbor_branch p p' byte (.Ok none) (by simpa using hr)
  simpa [neighbor_result_none] using hb

theorem neighbor_last
    (p0 p : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (NeighborLayout).parser = ok p0)
    (hfeed : (layoutParser NeighborLayout).feed p0 pre = (p, []))
    (hlen : pre.length = 23) :
    ∃ p', ndp.fixed.Fixed.byte (.Neighbor p) byte =
      ok (neighborOutcome (LinkNdNeighbor.wireValue (pre ++ [byte]) (by simp; omega)),
        .Neighbor p') := by
  have hR := LinkNdNeighbor.neighbor_reads p0 hp0
  have hs : ∃ ending, LinkNdNeighbor.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdNeighbor.wireReads, show ¬ 24 ≤ pre.length by omega]
  have hn : LinkNdNeighbor.wireReads (pre ++ [byte]) =
      .last (LinkNdNeighbor.wireValue (pre ++ [byte]) (by simp; omega)) 24 := by
    simp [LinkNdNeighbor.wireReads, hlen]
  obtain ⟨p', hr, _⟩ :=
    read_last_from NeighborLayout p0 p LinkNdNeighbor.wireReads pre byte
      (LinkNdNeighbor.wireValue (pre ++ [byte]) (by simp; omega))
      24 hR hfeed hs hn
  have hb := fixed_neighbor_branch p p' byte
    (.Ok (some (LinkNdNeighbor.wireValue (pre ++ [byte]) (by simp; omega))))
    (by simpa using hr)
  refine ⟨p', ?_⟩
  simpa [neighbor_result_last] using hb

theorem neighbor_first (k : U8)
    (hk : k = (135#8#uscalar : U8) ∨ k = (136#8#uscalar : U8))
    (p0 : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (hp0 : (NeighborLayout).parser = ok p0) :
    ∃ p1, ndp.fixed.Fixed.byte .Start k =
      ok (.Ok none, .Neighbor p1) ∧
      (layoutParser NeighborLayout).feed p0 [k] = (p1, []) := by
  have hnil : (layoutParser NeighborLayout).feed p0 [] = (p0, []) := by
    simp [Parser.feed, CodecInputProofs.feed]
  obtain ⟨p1, hbyte, hfeed⟩ :=
    neighbor_open p0 p0 [] k hp0 hnil (by decide)
  have hscan : fixedScan (.Neighbor p0) k = ok (.Ok none, .Neighbor p1) := by
    rw [← fixed_scan_nonstart (.Neighbor p0) k (by simp)]
    exact hbyte
  refine ⟨p1, ?_, hfeed⟩
  rcases hk with hk | hk
  · subst k
    rw [fixed_byte_step]
    change (do
      let parser ← (NeighborLayout).parser
      fixedScan (.Neighbor parser) (135#8#uscalar)) =
        ok (.Ok none, .Neighbor p1)
    rw [hp0]
    simpa using hscan
  · subst k
    rw [fixed_byte_step]
    change (do
      let parser ← (NeighborLayout).parser
      fixedScan (.Neighbor parser) (136#8#uscalar)) =
        ok (.Ok none, .Neighbor p1)
    rw [hp0]
    simpa using hscan

def neighborResultBytes (l : Wire.Bytes) :
    core.result.Result (Option ndp.Header) ndp.Error :=
  if h : 24 ≤ l.length then neighborOutcome (LinkNdNeighbor.wireValue l h)
  else .Err .Cut

def ip6OfU128 (x : U128) : Link.Nd.Ip6 :=
  Vector.ofFn fun i => Link.ofWire ((beBytes 16 x.val).getD i.val 0#u8)

theorem ip6OfU128_eq (x : U128) : ip6OfU128 x = LinkWire.ip6 x.val := by
  apply Vector.ext
  intro i hi
  simp [ip6OfU128, LinkWire.ip6, List.getD_eq_getElem?_getD]

theorem ip6_array (a : Array U8 16#usize) :
    ip6OfU128 (core.num.U128.from_be_bytes a) =
      Vector.ofFn (fun i => Link.ofWire (a.val.getD i.val 0#u8)) := by
  have hl : a.val.length = 16 := by simp
  have hb : beBytes 16 (beNat a.val) = a.val := by
    simpa [hl] using beBytes_beNat a.val
  apply Vector.ext
  intro i hi
  simp only [ip6OfU128, Vector.getElem_ofFn]
  change Link.ofWire (List.getD (beBytes 16 (core.num.U128.from_be_bytes a).val)
    i 0#u8) = Link.ofWire (a.val.getD i 0#u8)
  calc
    Link.ofWire (List.getD (beBytes 16 (core.num.U128.from_be_bytes a).val)
      i 0#u8) =
        Link.ofWire ((beBytes 16 (beNat a.val)).getD i 0#u8) := by
          exact congrArg
            (fun n => Link.ofWire ((beBytes 16 n).getD i 0#u8))
            (CodecMeaning.u128_from_be_bytes a)
    _ = Link.ofWire (a.val.getD i 0#u8) := by rw [hb]

theorem ip6_slice (l : Wire.Bytes) (i : Nat) (hi : i + 16 ≤ l.length)
    (a : Array U8 16#usize) (ha : a.val = (l.drop i).take 16) :
    ip6OfU128 (core.num.U128.from_be_bytes a) =
      Link.Nd.ip6At (l.map Link.ofWire) i := by
  rw [ip6_array]
  apply Vector.ext
  intro j hj
  simp only [Link.Nd.ip6At, Vector.getElem_ofFn]
  rw [ha]
  have hj16 : j < 16 := by omega
  have hji : i + j < l.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hj16, hji]

theorem byte_field (l : Wire.Bytes) (i : Nat) (hi : i < l.length) :
    (uintOf .U8 (beNat ((l.drop i).take 1))).val =
      Link.byteAt (l.map Link.ofWire) i := by
  rw [uintOf_val, LinkWire.be8_slice l i hi, LinkWire.byteAt_map]
  change (l.getD i 0#u8).val % 256 = (l.getD i 0#u8).val
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem word16_field (l : Wire.Bytes) (i : Nat) (hi : i + 2 ≤ l.length) :
    (uintOf .U16 (beNat ((l.drop i).take 2))).val =
      Link.be16At (l.map Link.ofWire) i := by
  rw [uintOf_val]
  rw [← LinkWire.be16_slice l i hi]
  have hb := beNat_lt ((l.drop i).take 2)
  have hl : ((l.drop i).take 2).length = 2 := by simp; omega
  rw [hl] at hb
  change beNat ((l.drop i).take 2) % 65536 = beNat ((l.drop i).take 2)
  exact Nat.mod_eq_of_lt (by simpa using hb)

theorem word32_field (l : Wire.Bytes) (i : Nat) (hi : i + 4 ≤ l.length) :
    (uintOf .U32 (beNat ((l.drop i).take 4))).val =
      Link.be32At (l.map Link.ofWire) i := by
  rw [uintOf_val]
  rw [← LinkWire.be32_slice l i hi]
  have hb := beNat_lt ((l.drop i).take 4)
  have hl : ((l.drop i).take 4).length = 4 := by simp; omega
  rw [hl] at hb
  change beNat ((l.drop i).take 4) % 4294967296 = beNat ((l.drop i).take 4)
  exact Nat.mod_eq_of_lt (by simpa using hb)

theorem flag8_128 (x : U8) :
    (x &&& 128#u8 != 0#u8) = (x.val / 128 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (128#u8).bv != (0#u8).bv) =
      (bits.toNat / 128 % 2 == 1)
    have hb : (bits &&& (128#u8).bv != (0#u8).bv) =
        bits.getLsbD 7 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (128#8 : BitVec 8) != (0#8 : BitVec 8)) =
        bits.getLsbD 7
      bv_decide
    rw [hb]
    have hlast : bits.getLsbD 7 = decide (128 ≤ bits.toNat) := by
      simpa only [UScalarTy.numBits, show 8 - 1 = 7 by decide] using
        (BitVec.getLsbD_last bits)
    rw [hlast]
    have hr : bits.toNat < 256 := bits.isLt
    rw [Bool.beq_eq_decide_eq]
    simp only [UScalarTy.numBits] at *
    by_cases h : 128 ≤ bits.toNat
    · have hd : bits.toNat / 128 % 2 = 1 := by omega
      simp [h, hd]
    · have hd : bits.toNat / 128 % 2 ≠ 1 := by omega
      simp [h, hd]

theorem flag8_64 (x : U8) :
    (x &&& 64#u8 != 0#u8) = (x.val / 64 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (64#u8).bv != (0#u8).bv) =
      (bits.toNat / 64 % 2 == 1)
    have hb : (bits &&& (64#u8).bv != (0#u8).bv) =
        bits.getLsbD 6 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (64#8 : BitVec 8) != (0#8 : BitVec 8)) =
        bits.getLsbD 6
      bv_decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem flag32_31 (x : U32) :
    (x &&& 2147483648#u32 != 0#u32) =
      (x.val / 2147483648 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (2147483648#u32).bv != (0#u32).bv) =
      (bits.toNat / 2147483648 % 2 == 1)
    have hb : (bits &&& (2147483648#u32).bv != (0#u32).bv) =
        bits.getLsbD 31 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (2147483648#32 : BitVec 32) != (0#32 : BitVec 32)) =
        bits.getLsbD 31
      bv_decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem flag32_30 (x : U32) :
    (x &&& 1073741824#u32 != 0#u32) =
      (x.val / 1073741824 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (1073741824#u32).bv != (0#u32).bv) =
      (bits.toNat / 1073741824 % 2 == 1)
    have hb : (bits &&& (1073741824#u32).bv != (0#u32).bv) =
        bits.getLsbD 30 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (1073741824#32 : BitVec 32) != (0#32 : BitVec 32)) =
        bits.getLsbD 30
      bv_decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem flag32_29 (x : U32) :
    (x &&& 536870912#u32 != 0#u32) =
      (x.val / 536870912 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (536870912#u32).bv != (0#u32).bv) =
      (bits.toNat / 536870912 % 2 == 1)
    have hb : (bits &&& (536870912#u32).bv != (0#u32).bv) =
        bits.getLsbD 29 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (536870912#32 : BitVec 32) != (0#32 : BitVec 32)) =
        bits.getLsbD 29
      bv_decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem high_word_div (n b k : Nat) (h : n / 16777216 = b) :
    n / (16777216 * k) = b / k := by
  rw [← Nat.div_div_eq_div_mul, h]

theorem advertisement_code (l : Wire.Bytes) (h : 16 ≤ l.length) :
    (LinkNdAdvertisement.wireValue l).code.val =
      Link.byteAt (l.map Link.ofWire) 1 := by
  simpa [LinkNdAdvertisement.wireValue, LinkNdAdvertisement.number] using
    byte_field l 1 (by omega)

theorem advertisement_body_view (l : Wire.Bytes) (h : 16 ≤ l.length) :
    Link.Nd.bodyOf .routerAdvertisement (l.map Link.ofWire) =
      LinkNdValidate.bodyView (advertisementHeader (LinkNdAdvertisement.wireValue l)) := by
  let w := LinkNdAdvertisement.wireValue l
  have hop : w.hop_limit.val = Link.byteAt (l.map Link.ofWire) 4 := by
    simpa [w, LinkNdAdvertisement.wireValue, LinkNdAdvertisement.number] using
      byte_field l 4 (by omega)
  have flags : w.flags.val = Link.byteAt (l.map Link.ofWire) 5 := by
    simpa [w, LinkNdAdvertisement.wireValue, LinkNdAdvertisement.number] using
      byte_field l 5 (by omega)
  have life : w.lifetime.val = Link.be16At (l.map Link.ofWire) 6 := by
    simpa [w, LinkNdAdvertisement.wireValue, LinkNdAdvertisement.number] using
      word16_field l 6 (by omega)
  have reach : w.reachable.val = Link.be32At (l.map Link.ofWire) 8 := by
    simpa [w, LinkNdAdvertisement.wireValue, LinkNdAdvertisement.number] using
      word32_field l 8 (by omega)
  have retr : w.retrans.val = Link.be32At (l.map Link.ofWire) 12 := by
    simpa [w, LinkNdAdvertisement.wireValue, LinkNdAdvertisement.number] using
      word32_field l 12 (by omega)
  have managed := flag8_128 w.flags
  have other := flag8_64 w.flags
  rw [flags] at managed other
  simp only [Link.Nd.bodyOf, advertisementHeader, LinkNdValidate.bodyView]
  rw [← hop, ← life, ← reach, ← retr, ← managed, ← other]

theorem advertisement_semantic (l rest : Wire.Bytes)
    (heq : l = (134#8#uscalar : U8) :: rest) (hlen : rest.length = 15)
    (hfull : 16 ≤ l.length)
    (p0 : layout.Record ndp.fixed.Advertisement error.Flaw
      ndp.fixed.Advertisement.CODEC.Seen ndp.fixed.Advertisement.CODEC.Parts)
    (hp0 : (AdvertisementLayout).parser = ok p0) :
    ∃ p, fixedRun .Start l =
      ok (if Link.byteAt (l.map Link.ofWire) 1 = 0 then
        .Ok (some (advertisementHeader (LinkNdAdvertisement.wireValue l)))
      else .Err .Code, .Advertisement p) ∧
      Link.Nd.bodyOf .routerAdvertisement (l.map Link.ofWire) =
        LinkNdValidate.bodyView (advertisementHeader (LinkNdAdvertisement.wireValue l)) := by
  subst l
  obtain ⟨p, hrun⟩ := advertisement_complete rest hlen p0 hp0
  refine ⟨p, ?_, advertisement_body_view _ hfull⟩
  simpa [advertisementResult, advertisementHeader,
    advertisement_code _ hfull] using hrun

theorem neighbor_ns_body (l : Wire.Bytes) (h : 24 ≤ l.length) :
    Link.Nd.bodyOf .neighborSolicitation (l.map Link.ofWire) =
      .ns (ip6OfU128 (core.num.U128.from_be_bytes
        (LinkNdNeighbor.wireValue l h).target)) := by
  have ha : (LinkNdNeighbor.wireValue l h).target.val = (l.drop 8).take 16 := by
    simp [LinkNdNeighbor.wireValue, Array.from_val]
  rw [ip6_slice l 8 (by omega) _ ha]
  rfl

theorem neighbor_na_target (l : Wire.Bytes) (h : 24 ≤ l.length) :
    ip6OfU128 (core.num.U128.from_be_bytes
      (LinkNdNeighbor.wireValue l h).target) =
      Link.Nd.ip6At (l.map Link.ofWire) 8 := by
  apply ip6_slice l 8 (by omega)
  simp [LinkNdNeighbor.wireValue, Array.from_val]

theorem neighbor_ns_body_view (l : Wire.Bytes) (h : 24 ≤ l.length) :
    Link.Nd.bodyOf .neighborSolicitation (l.map Link.ofWire) =
      LinkNdValidate.bodyView (.NeighborSolicitation
        (core.num.U128.from_be_bytes (LinkNdNeighbor.wireValue l h).target)) := by
  rw [neighbor_ns_body l h]
  simp only [LinkNdValidate.bodyView, ip6OfU128_eq]

theorem neighbor_na_body_view (l : Wire.Bytes) (h : 24 ≤ l.length) :
    let w := LinkNdNeighbor.wireValue l h
    Link.Nd.bodyOf .neighborAdvertisement (l.map Link.ofWire) =
      LinkNdValidate.bodyView (.NeighborAdvertisement
        (w.flags &&& 2147483648#u32 != 0#u32)
        (w.flags &&& 1073741824#u32 != 0#u32)
        (w.flags &&& 536870912#u32 != 0#u32)
        (core.num.U128.from_be_bytes w.target)) := by
  dsimp
  let w := LinkNdNeighbor.wireValue l h
  have flags : w.flags.val = Link.be32At (l.map Link.ofWire) 4 := by
    simpa [w, LinkNdNeighbor.wireValue, LinkNdNeighbor.number] using
      word32_field l 4 (by omega)
  have high : w.flags.val / 16777216 = Link.byteAt (l.map Link.ofWire) 4 := by
    rw [flags]
    exact LinkWire.be32_first_byte l 4
  have h31 : w.flags.val / 2147483648 =
      Link.byteAt (l.map Link.ofWire) 4 / 128 := by
    simpa using high_word_div w.flags.val _ 128 high
  have h30 : w.flags.val / 1073741824 =
      Link.byteAt (l.map Link.ofWire) 4 / 64 := by
    simpa using high_word_div w.flags.val _ 64 high
  have h29 : w.flags.val / 536870912 =
      Link.byteAt (l.map Link.ofWire) 4 / 32 := by
    simpa using high_word_div w.flags.val _ 32 high
  have router := flag32_31 w.flags
  have solicited := flag32_30 w.flags
  have overrides := flag32_29 w.flags
  rw [h31] at router
  rw [h30] at solicited
  rw [h29] at overrides
  simp only [Link.Nd.bodyOf, LinkNdValidate.bodyView]
  rw [← router, ← solicited, ← overrides, ← neighbor_na_target l h,
    ip6OfU128_eq]

theorem neighbor_code (l : Wire.Bytes) (h : 24 ≤ l.length) :
    (LinkNdNeighbor.wireValue l h).code.val =
      Link.byteAt (l.map Link.ofWire) 1 := by
  simpa [LinkNdNeighbor.wireValue, LinkNdNeighbor.number] using
    byte_field l 1 (by omega)

theorem neighbor_kind (k : U8) (rest : Wire.Bytes)
    (h : 24 ≤ (k :: rest).length) :
    (LinkNdNeighbor.wireValue (k :: rest) h).kind = k := by
  apply UScalar.eq_of_val_eq
  have hb := byte_field (k :: rest) 0 (by omega)
  rw [LinkWire.byteAt_map] at hb
  simpa [LinkNdNeighbor.wireValue, LinkNdNeighbor.number] using hb

theorem neighbor_header_ns (rest : Wire.Bytes)
    (h : 24 ≤ ((135#8#uscalar : U8) :: rest).length) :
    neighborHeader (LinkNdNeighbor.wireValue ((135#8#uscalar : U8) :: rest) h) =
      .NeighborSolicitation (core.num.U128.from_be_bytes
        (LinkNdNeighbor.wireValue ((135#8#uscalar : U8) :: rest) h).target) := by
  unfold neighborHeader
  rw [neighbor_kind]
  simp [ndp.kind.NEIGHBOR_SOLICITATION]
  decide +kernel

theorem neighbor_header_na (rest : Wire.Bytes)
    (h : 24 ≤ ((136#8#uscalar : U8) :: rest).length) :
    let w := LinkNdNeighbor.wireValue ((136#8#uscalar : U8) :: rest) h
    neighborHeader w = .NeighborAdvertisement
      (w.flags &&& 2147483648#u32 != 0#u32)
      (w.flags &&& 1073741824#u32 != 0#u32)
      (w.flags &&& 536870912#u32 != 0#u32)
      (core.num.U128.from_be_bytes w.target) := by
  dsimp
  unfold neighborHeader
  rw [neighbor_kind]
  simp [ndp.kind.NEIGHBOR_SOLICITATION]
  decide +kernel

theorem neighbor_short (k : U8)
    (hk : k = (135#8#uscalar : U8) ∨ k = (136#8#uscalar : U8))
    (rest : Wire.Bytes) (hlen : rest.length < 23)
    (p0 : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (hp0 : (NeighborLayout).parser = ok p0) :
    ∃ p, fixedRun .Start (k :: rest) = ok (.Ok none, .Neighbor p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := neighbor_first k hk p0 hp0
  obtain ⟨p2, hrun, _⟩ :=
    fixed_run_open_generic ndp.fixed.Fixed.Neighbor
      (layoutParser NeighborLayout).feed p0 p1 24 [k] rest
      (fun p pre byte hf hl => neighbor_open p0 p pre byte hp0 hf hl)
      hfeed (by simp; omega)
  refine ⟨p2, ?_⟩
  simp [fixedRun, hfirst, hrun]

theorem neighbor_complete (k : U8)
    (hk : k = (135#8#uscalar : U8) ∨ k = (136#8#uscalar : U8))
    (rest : Wire.Bytes) (hlen : rest.length = 23)
    (p0 : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (hp0 : (NeighborLayout).parser = ok p0) :
    ∃ p, fixedRun .Start (k :: rest) =
      ok (neighborResultBytes (k :: rest), .Neighbor p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := neighbor_first k hk p0 hp0
  obtain ⟨p2, hrun⟩ :=
    fixed_run_last_generic ndp.fixed.Fixed.Neighbor
      (layoutParser NeighborLayout).feed p0 p1 24 neighborResultBytes
      [k] rest
      (fun p pre byte hf hl => neighbor_open p0 p pre byte hp0 hf hl)
      (fun p pre byte hf hl => by
        obtain ⟨p', hb⟩ := neighbor_last p0 p pre byte hp0 hf (by omega)
        refine ⟨p', ?_⟩
        have hlen : pre.length = 23 := by omega
        simpa [neighborResultBytes, hlen] using hb)
      hfeed (by simp) (by simp [hlen])
  refine ⟨p2, ?_⟩
  simpa [fixedRun, hfirst] using hrun

theorem neighbor_ns_semantic (l rest : Wire.Bytes)
    (heq : l = (135#8#uscalar : U8) :: rest) (hlen : rest.length = 23)
    (hfull : 24 ≤ l.length)
    (p0 : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (hp0 : (NeighborLayout).parser = ok p0) :
    ∃ p, fixedRun .Start l =
      ok (if Link.byteAt (l.map Link.ofWire) 1 = 0 then
        .Ok (some (neighborHeader (LinkNdNeighbor.wireValue l hfull)))
      else .Err .Code, .Neighbor p) ∧
      Link.Nd.bodyOf .neighborSolicitation (l.map Link.ofWire) =
        LinkNdValidate.bodyView (neighborHeader (LinkNdNeighbor.wireValue l hfull)) := by
  subst l
  obtain ⟨p, hrun⟩ := neighbor_complete (135#8#uscalar) (Or.inl rfl)
    rest hlen p0 hp0
  refine ⟨p, ?_, ?_⟩
  · simpa [neighborResultBytes, neighborOutcome,
      neighbor_code _ hfull, hlen] using hrun
  · rw [neighbor_header_ns rest hfull]
    exact neighbor_ns_body_view _ hfull

theorem neighbor_na_semantic (l rest : Wire.Bytes)
    (heq : l = (136#8#uscalar : U8) :: rest) (hlen : rest.length = 23)
    (hfull : 24 ≤ l.length)
    (p0 : layout.Record ndp.fixed.Neighbor error.Flaw
      ndp.fixed.Neighbor.CODEC.Seen ndp.fixed.Neighbor.CODEC.Parts)
    (hp0 : (NeighborLayout).parser = ok p0) :
    ∃ p, fixedRun .Start l =
      ok (if Link.byteAt (l.map Link.ofWire) 1 = 0 then
        .Ok (some (neighborHeader (LinkNdNeighbor.wireValue l hfull)))
      else .Err .Code, .Neighbor p) ∧
      Link.Nd.bodyOf .neighborAdvertisement (l.map Link.ofWire) =
        LinkNdValidate.bodyView (neighborHeader (LinkNdNeighbor.wireValue l hfull)) := by
  subst l
  obtain ⟨p, hrun⟩ := neighbor_complete (136#8#uscalar) (Or.inr rfl)
    rest hlen p0 hp0
  refine ⟨p, ?_, ?_⟩
  · simpa [neighborResultBytes, neighborOutcome,
      neighbor_code _ hfull, hlen] using hrun
  · rw [neighbor_header_na rest hfull]
    exact neighbor_na_body_view _ hfull

def redirectHeader (wire : ndp.fixed.Redirect) : ndp.Header :=
  .Redirect (core.num.U128.from_be_bytes wire.target)
    (core.num.U128.from_be_bytes wire.destination)

def redirectOutcome (wire : ndp.fixed.Redirect) :
    core.result.Result (Option ndp.Header) ndp.Error :=
  if wire.code.val = 0 then .Ok (some (redirectHeader wire)) else .Err .Code

theorem redirect_result_none : redirectResult (.Ok none) = ok (.Ok none) := rfl

theorem redirect_result_last (wire : ndp.fixed.Redirect) :
    redirectResult (.Ok (some wire)) = ok (redirectOutcome wire) := by
  simp [redirectResult, redirectOutcome, redirectHeader, lift, finish_spec]

theorem redirect_open
    (p0 p : layout.Record ndp.fixed.Redirect error.Flaw
      ndp.fixed.Redirect.CODEC.Seen ndp.fixed.Redirect.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (RedirectLayout).parser = ok p0)
    (hfeed : (layoutParser RedirectLayout).feed p0 pre = (p, []))
    (hlen : pre.length + 1 < 40) :
    ∃ p', ndp.fixed.Fixed.byte (.Redirect p) byte =
      ok (.Ok none, .Redirect p') ∧
      (layoutParser RedirectLayout).feed p0 (pre ++ [byte]) = (p', []) := by
  have hR := LinkNdRedirect.redirect_reads p0 hp0
  have hs : ∃ ending, LinkNdRedirect.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdRedirect.wireReads, show ¬ 40 ≤ pre.length by omega]
  have hn : ∃ ending, LinkNdRedirect.wireReads (pre ++ [byte]) = .short ending := by
    refine ⟨if pre ++ [byte] = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdRedirect.wireReads]
    omega
  obtain ⟨p', hr, hf⟩ :=
    read_open_from RedirectLayout p0 p LinkNdRedirect.wireReads pre byte
      hR hfeed hs hn
  refine ⟨p', ?_, hf⟩
  have hb := fixed_redirect_branch p p' byte (.Ok none) (by simpa using hr)
  simpa [redirect_result_none] using hb

theorem redirect_last
    (p0 p : layout.Record ndp.fixed.Redirect error.Flaw
      ndp.fixed.Redirect.CODEC.Seen ndp.fixed.Redirect.CODEC.Parts)
    (pre : Wire.Bytes) (byte : U8)
    (hp0 : (RedirectLayout).parser = ok p0)
    (hfeed : (layoutParser RedirectLayout).feed p0 pre = (p, []))
    (hlen : pre.length = 39) :
    ∃ p', ndp.fixed.Fixed.byte (.Redirect p) byte =
      ok (redirectOutcome (LinkNdRedirect.wireValue (pre ++ [byte]) (by simp; omega)),
        .Redirect p') := by
  have hR := LinkNdRedirect.redirect_reads p0 hp0
  have hs : ∃ ending, LinkNdRedirect.wireReads pre = .short ending := by
    refine ⟨if pre = [] then .nothing else .refuse .Cut, ?_⟩
    simp [LinkNdRedirect.wireReads, show ¬ 40 ≤ pre.length by omega]
  have hn : LinkNdRedirect.wireReads (pre ++ [byte]) =
      .last (LinkNdRedirect.wireValue (pre ++ [byte]) (by simp; omega)) 40 := by
    simp [LinkNdRedirect.wireReads, hlen]
  obtain ⟨p', hr, _⟩ :=
    read_last_from RedirectLayout p0 p LinkNdRedirect.wireReads pre byte
      (LinkNdRedirect.wireValue (pre ++ [byte]) (by simp; omega))
      40 hR hfeed hs hn
  have hb := fixed_redirect_branch p p' byte
    (.Ok (some (LinkNdRedirect.wireValue (pre ++ [byte]) (by simp; omega))))
    (by simpa using hr)
  refine ⟨p', ?_⟩
  simpa [redirect_result_last] using hb

theorem redirect_first
    (p0 : layout.Record ndp.fixed.Redirect error.Flaw
      ndp.fixed.Redirect.CODEC.Seen ndp.fixed.Redirect.CODEC.Parts)
    (hp0 : (RedirectLayout).parser = ok p0) :
    ∃ p1, ndp.fixed.Fixed.byte .Start (137#8#uscalar) =
      ok (.Ok none, .Redirect p1) ∧
      (layoutParser RedirectLayout).feed p0 [137#8#uscalar] = (p1, []) := by
  have hnil : (layoutParser RedirectLayout).feed p0 [] = (p0, []) := by
    simp [Parser.feed, CodecInputProofs.feed]
  obtain ⟨p1, hbyte, hfeed⟩ :=
    redirect_open p0 p0 [] (137#8#uscalar) hp0 hnil (by decide)
  have hscan : fixedScan (.Redirect p0) (137#8#uscalar) =
      ok (.Ok none, .Redirect p1) := by
    rw [← fixed_scan_nonstart (.Redirect p0) (137#8#uscalar) (by simp)]
    exact hbyte
  refine ⟨p1, ?_, hfeed⟩
  rw [fixed_byte_step]
  change (do
    let parser ← (RedirectLayout).parser
    fixedScan (.Redirect parser) (137#8#uscalar)) =
      ok (.Ok none, .Redirect p1)
  rw [hp0]
  simpa using hscan

def redirectResultBytes (l : Wire.Bytes) :
    core.result.Result (Option ndp.Header) ndp.Error :=
  if h : 40 ≤ l.length then redirectOutcome (LinkNdRedirect.wireValue l h)
  else .Err .Cut

theorem redirect_body (l : Wire.Bytes) (h : 40 ≤ l.length) :
    Link.Nd.bodyOf .redirect (l.map Link.ofWire) =
      .redirect
        (ip6OfU128 (core.num.U128.from_be_bytes
          (LinkNdRedirect.wireValue l h).target))
        (ip6OfU128 (core.num.U128.from_be_bytes
          (LinkNdRedirect.wireValue l h).destination)) := by
  have ht := ip6_slice l 8 (by omega)
    (LinkNdRedirect.wireValue l h).target (show
      (LinkNdRedirect.wireValue l h).target.val = (l.drop 8).take 16 from by
        simp [LinkNdRedirect.wireValue, LinkNdRedirect.wireArray, Array.from_val])
  have hd := ip6_slice l 24 (by omega)
    (LinkNdRedirect.wireValue l h).destination (show
      (LinkNdRedirect.wireValue l h).destination.val = (l.drop 24).take 16 from by
        simp [LinkNdRedirect.wireValue, LinkNdRedirect.wireArray, Array.from_val])
  rw [ht, hd]
  rfl

theorem redirect_body_view (l : Wire.Bytes) (h : 40 ≤ l.length) :
    Link.Nd.bodyOf .redirect (l.map Link.ofWire) =
      LinkNdValidate.bodyView (redirectHeader (LinkNdRedirect.wireValue l h)) := by
  rw [redirect_body l h]
  simp only [redirectHeader, LinkNdValidate.bodyView, ip6OfU128_eq]

theorem redirect_code (l : Wire.Bytes) (h : 40 ≤ l.length) :
    (LinkNdRedirect.wireValue l h).code.val =
      Link.byteAt (l.map Link.ofWire) 1 := by
  simpa [LinkNdRedirect.wireValue, LinkNdRedirect.number] using
    byte_field l 1 (by omega)

theorem redirect_short (rest : Wire.Bytes) (hlen : rest.length < 39)
    (p0 : layout.Record ndp.fixed.Redirect error.Flaw
      ndp.fixed.Redirect.CODEC.Seen ndp.fixed.Redirect.CODEC.Parts)
    (hp0 : (RedirectLayout).parser = ok p0) :
    ∃ p, fixedRun .Start ((137#8#uscalar) :: rest) =
      ok (.Ok none, .Redirect p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := redirect_first p0 hp0
  obtain ⟨p2, hrun, _⟩ :=
    fixed_run_open_generic ndp.fixed.Fixed.Redirect
      (layoutParser RedirectLayout).feed p0 p1 40 [137#8#uscalar] rest
      (fun p pre byte hf hl => redirect_open p0 p pre byte hp0 hf hl)
      hfeed (by simp; omega)
  refine ⟨p2, ?_⟩
  simp [fixedRun, hfirst, hrun]

theorem redirect_complete (rest : Wire.Bytes) (hlen : rest.length = 39)
    (p0 : layout.Record ndp.fixed.Redirect error.Flaw
      ndp.fixed.Redirect.CODEC.Seen ndp.fixed.Redirect.CODEC.Parts)
    (hp0 : (RedirectLayout).parser = ok p0) :
    ∃ p, fixedRun .Start ((137#8#uscalar) :: rest) =
      ok (redirectResultBytes ((137#8#uscalar) :: rest), .Redirect p) := by
  obtain ⟨p1, hfirst, hfeed⟩ := redirect_first p0 hp0
  obtain ⟨p2, hrun⟩ :=
    fixed_run_last_generic ndp.fixed.Fixed.Redirect
      (layoutParser RedirectLayout).feed p0 p1 40 redirectResultBytes
      [137#8#uscalar] rest
      (fun p pre byte hf hl => redirect_open p0 p pre byte hp0 hf hl)
      (fun p pre byte hf hl => by
        obtain ⟨p', hb⟩ := redirect_last p0 p pre byte hp0 hf (by omega)
        refine ⟨p', ?_⟩
        have hlen : pre.length = 39 := by omega
        simpa [redirectResultBytes, hlen] using hb)
      hfeed (by simp) (by simp [hlen])
  refine ⟨p2, ?_⟩
  simpa [fixedRun, hfirst] using hrun

theorem redirect_semantic (l rest : Wire.Bytes)
    (heq : l = (137#8#uscalar : U8) :: rest)
    (hlen : rest.length = 39) (hfull : 40 ≤ l.length)
    (p0 : layout.Record ndp.fixed.Redirect error.Flaw
      ndp.fixed.Redirect.CODEC.Seen ndp.fixed.Redirect.CODEC.Parts)
    (hp0 : (RedirectLayout).parser = ok p0) :
    ∃ p, fixedRun .Start l =
      ok (if Link.byteAt (l.map Link.ofWire) 1 = 0 then
        .Ok (some (redirectHeader (LinkNdRedirect.wireValue l hfull)))
      else .Err .Code, .Redirect p) ∧
      Link.Nd.bodyOf .redirect (l.map Link.ofWire) =
        .redirect
          (ip6OfU128 (core.num.U128.from_be_bytes
            (LinkNdRedirect.wireValue l hfull).target))
          (ip6OfU128 (core.num.U128.from_be_bytes
            (LinkNdRedirect.wireValue l hfull).destination)) := by
  subst l
  obtain ⟨p, hrun⟩ := redirect_complete rest hlen p0 hp0
  refine ⟨p, ?_, redirect_body _ hfull⟩
  simpa [redirectResultBytes, redirectOutcome,
    redirect_code _ hfull, hlen] using hrun

theorem write_bytes {T V P E E2 : Type}
    (L : fictionet_codec.layout.Layout T V fictionet_codec.error.Flaw P E E2)
    (value : V) (room : Slice U8) (wire : Wire.Bytes)
    (h : EmitsAs L.emitEmitInst
      (L.emitter value (Array.to_slice (Std.Array.empty U8))) (.Ok wire)) :
    ∃ n done room', ndp.fixed.write L value room = ok (.Ok (n, done), room')
      ∧ n.val = min room.val.length wire.length
      ∧ room'.val = wire.take n.val ++ room.val.drop n.val
      ∧ (done = true ↔ n.val = wire.length) := by
  obtain ⟨emitter, he, hw⟩ := h
  obtain ⟨n, done, _, room', hstep, hn, hroom, hdone, _⟩ := hw.step room
  refine ⟨n, done, room', ?_, hn, hroom, hdone⟩
  simp [ndp.fixed.write, lift, he, hstep]

theorem write_refusal {T V P E E2 : Type}
    (L : fictionet_codec.layout.Layout T V fictionet_codec.error.Flaw P E E2)
    (value : V) (room : Slice U8) (flaw : fictionet_codec.error.Flaw)
    (h : L.emitter value (Array.to_slice (Std.Array.empty U8)) = ok (.Err flaw)) :
    ndp.fixed.write L value room = ok (.Err .Length, room) := by
  simp [ndp.fixed.write, lift, h]

theorem emit_solicitation (checksum : U16) (room : Slice U8) :
    ∃ n done room',
      ndp.fixed.emit .RouterSolicitation checksum room = ok (.Ok (n, done), room')
      ∧ n.val = min room.val.length
          (solicitationBytes ⟨133#u8, 0#u8, checksum, 0#u32⟩).length
      ∧ room'.val =
          (solicitationBytes ⟨133#u8, 0#u8, checksum, 0#u32⟩).take n.val
            ++ room.val.drop n.val
      ∧ (done = true ↔ n.val =
          (solicitationBytes ⟨133#u8, 0#u8, checksum, 0#u32⟩).length) := by
  have h := solicitation_emitter ⟨133#u8, 0#u8, checksum, 0#u32⟩
    (Array.to_slice (Std.Array.empty U8))
  have hw := write_bytes SolicitationLayout ⟨133#u8, 0#u8, checksum, 0#u32⟩ room _ h
  simpa [ndp.fixed.emit, ndp.kind.ROUTER_SOLICITATION] using hw

def raFlags (managed other : Bool) : U8 :=
  uintOf .U8 ((if managed then 128 else 0) + (if other then 64 else 0))

theorem ra_flags_continuation {X : Type} (managed other : Bool) (next : U8 → Result X) :
    (do
      let i ← lift (core.convert.num.FromU8Bool.from managed)
      let i1 ← i <<< 7#i32
      let i2 ← lift (core.convert.num.FromU8Bool.from other)
      let i3 ← i2 <<< 6#i32
      let flags ← lift (i1 ||| i3)
      next flags) = next (raFlags managed other) := by
  cases managed <;> cases other <;>
    dsimp [raFlags, lift, core.convert.num.FromU8Bool.from,
      HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalar.or, uintOf] <;>
    simp only [bind_ok] <;> rfl

theorem emit_advertisement (hop : U8) (managed other : Bool) (lifetime : U16)
    (reachable retrans : U32) (checksum : U16) (room : Slice U8) :
    ∃ n done room',
      ndp.fixed.emit (.RouterAdvertisement hop managed other lifetime reachable retrans)
          checksum room = ok (.Ok (n, done), room')
      ∧ n.val = min room.val.length
          (advertisementBytes ⟨134#u8, 0#u8, checksum, hop,
            raFlags managed other, lifetime, reachable, retrans⟩).length
      ∧ room'.val =
          (advertisementBytes ⟨134#u8, 0#u8, checksum, hop,
            raFlags managed other, lifetime, reachable, retrans⟩).take n.val
            ++ room.val.drop n.val
      ∧ (done = true ↔ n.val =
          (advertisementBytes ⟨134#u8, 0#u8, checksum, hop,
            raFlags managed other, lifetime, reachable, retrans⟩).length) := by
  have h := advertisement_emitter
    ⟨134#u8, 0#u8, checksum, hop, raFlags managed other, lifetime, reachable, retrans⟩
    (Array.to_slice (Std.Array.empty U8))
  have hw := write_bytes AdvertisementLayout
    ⟨134#u8, 0#u8, checksum, hop, raFlags managed other, lifetime, reachable, retrans⟩ room _ h
  let record : U8 → ndp.fixed.Advertisement := fun flags =>
    ⟨134#u8, 0#u8, checksum, hop, flags, lifetime, reachable, retrans⟩
  have heq : ndp.fixed.emit
      (.RouterAdvertisement hop managed other lifetime reachable retrans) checksum room =
      ndp.fixed.write AdvertisementLayout (record (raFlags managed other)) room := by
    simpa [ndp.fixed.emit, record, ndp.kind.ROUTER_ADVERTISEMENT] using
      (ra_flags_continuation managed other
        (fun flags => ndp.fixed.write AdvertisementLayout (record flags) room))
  rw [heq]
  exact hw

theorem emit_neighbor_solicitation (target : U128) (checksum : U16) (room : Slice U8) :
    ∃ n done room',
      ndp.fixed.emit (.NeighborSolicitation target) checksum room =
        ok (.Ok (n, done), room')
      ∧ n.val = min room.val.length
          (neighborBytes ⟨135#u8, 0#u8, checksum, 0#u32,
            core.num.U128.to_be_bytes target⟩).length
      ∧ room'.val =
          (neighborBytes ⟨135#u8, 0#u8, checksum, 0#u32,
            core.num.U128.to_be_bytes target⟩).take n.val ++ room.val.drop n.val
      ∧ (done = true ↔ n.val =
          (neighborBytes ⟨135#u8, 0#u8, checksum, 0#u32,
            core.num.U128.to_be_bytes target⟩).length) := by
  have h := neighbor_emitter
    ⟨135#u8, 0#u8, checksum, 0#u32, core.num.U128.to_be_bytes target⟩
    (Array.to_slice (Std.Array.empty U8))
  have hw := write_bytes NeighborLayout
    ⟨135#u8, 0#u8, checksum, 0#u32, core.num.U128.to_be_bytes target⟩ room _ h
  simpa [ndp.fixed.emit, lift, ndp.kind.NEIGHBOR_SOLICITATION] using hw

def naFlags (router solicited overrides : Bool) : U32 :=
  uintOf .U32 ((if router then 2147483648 else 0) +
    (if solicited then 1073741824 else 0) + (if overrides then 536870912 else 0))

theorem na_flags_continuation {X : Type} (router solicited overrides : Bool)
    (next : U32 → Result X) :
    (do
      let i ← lift (core.convert.num.FromU32Bool.from router)
      let i1 ← i <<< 31#i32
      let i2 ← lift (core.convert.num.FromU32Bool.from solicited)
      let i3 ← i2 <<< 30#i32
      let i4 ← lift (i1 ||| i3)
      let i5 ← lift (core.convert.num.FromU32Bool.from overrides)
      let i6 ← i5 <<< 29#i32
      let flags ← lift (i4 ||| i6)
      next flags) = next (naFlags router solicited overrides) := by
  cases router <;> cases solicited <;> cases overrides <;>
    dsimp [naFlags, lift, core.convert.num.FromU32Bool.from,
      HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalar.or, uintOf] <;>
    simp only [bind_ok] <;> rfl

theorem emit_neighbor_advertisement (router solicited overrides : Bool) (target : U128)
    (checksum : U16) (room : Slice U8) :
    ∃ n done room',
      ndp.fixed.emit (.NeighborAdvertisement router solicited overrides target) checksum room =
        ok (.Ok (n, done), room')
      ∧ n.val = min room.val.length
          (neighborBytes ⟨136#u8, 0#u8, checksum, naFlags router solicited overrides,
            core.num.U128.to_be_bytes target⟩).length
      ∧ room'.val =
          (neighborBytes ⟨136#u8, 0#u8, checksum, naFlags router solicited overrides,
            core.num.U128.to_be_bytes target⟩).take n.val ++ room.val.drop n.val
      ∧ (done = true ↔ n.val =
          (neighborBytes ⟨136#u8, 0#u8, checksum, naFlags router solicited overrides,
            core.num.U128.to_be_bytes target⟩).length) := by
  have h := neighbor_emitter
    ⟨136#u8, 0#u8, checksum, naFlags router solicited overrides,
      core.num.U128.to_be_bytes target⟩
    (Array.to_slice (Std.Array.empty U8))
  have hw := write_bytes NeighborLayout
    ⟨136#u8, 0#u8, checksum, naFlags router solicited overrides,
      core.num.U128.to_be_bytes target⟩ room _ h
  let record : U32 → ndp.fixed.Neighbor := fun flags =>
    ⟨136#u8, 0#u8, checksum, flags, core.num.U128.to_be_bytes target⟩
  have heq : ndp.fixed.emit (.NeighborAdvertisement router solicited overrides target)
      checksum room = ndp.fixed.write NeighborLayout
        (record (naFlags router solicited overrides)) room := by
    simpa [ndp.fixed.emit, record, lift, ndp.kind.NEIGHBOR_ADVERTISEMENT] using
      (na_flags_continuation router solicited overrides
        (fun flags => ndp.fixed.write NeighborLayout (record flags) room))
  rw [heq]
  exact hw

theorem emit_redirect (target destination : U128) (checksum : U16) (room : Slice U8) :
    ∃ n done room',
      ndp.fixed.emit (.Redirect target destination) checksum room =
        ok (.Ok (n, done), room')
      ∧ n.val = min room.val.length
          (redirectBytes ⟨137#u8, 0#u8, checksum, 0#u32,
            core.num.U128.to_be_bytes target, core.num.U128.to_be_bytes destination⟩).length
      ∧ room'.val =
          (redirectBytes ⟨137#u8, 0#u8, checksum, 0#u32,
            core.num.U128.to_be_bytes target, core.num.U128.to_be_bytes destination⟩).take n.val
            ++ room.val.drop n.val
      ∧ (done = true ↔ n.val =
          (redirectBytes ⟨137#u8, 0#u8, checksum, 0#u32,
            core.num.U128.to_be_bytes target, core.num.U128.to_be_bytes destination⟩).length) := by
  have h := redirect_emitter
    ⟨137#u8, 0#u8, checksum, 0#u32,
      core.num.U128.to_be_bytes target, core.num.U128.to_be_bytes destination⟩
    (Array.to_slice (Std.Array.empty U8))
  have hw := write_bytes RedirectLayout
    ⟨137#u8, 0#u8, checksum, 0#u32,
      core.num.U128.to_be_bytes target, core.num.U128.to_be_bytes destination⟩ room _ h
  simpa [ndp.fixed.emit, lift, ndp.kind.REDIRECT] using hw

#print axioms finish_spec
#print axioms fixed_solicitation_branch
#print axioms neighborResult
#print axioms fixed_neighbor_branch
#print axioms fixed_advertisement_branch
#print axioms fixed_redirect_branch
#print axioms fixedStep
#print axioms fixedScan
#print axioms fixed_byte_step
#print axioms read_open_from
#print axioms read_last_from
#print axioms solicitation_run_open
#print axioms solicitation_run_last
#print axioms solicitation_short
#print axioms solicitation_semantic
#print axioms read_none
#print axioms read_last
#print axioms read_more
#print axioms read_error
#print axioms write_bytes
#print axioms write_refusal
#print axioms solicitation_emitter
#print axioms advertisement_emitter
#print axioms neighbor_emitter
#print axioms redirect_emitter
#print axioms emit_solicitation
#print axioms ra_flags_continuation
#print axioms emit_advertisement
#print axioms emit_neighbor_solicitation
#print axioms na_flags_continuation
#print axioms emit_neighbor_advertisement
#print axioms emit_redirect

end LinkNdFixed
