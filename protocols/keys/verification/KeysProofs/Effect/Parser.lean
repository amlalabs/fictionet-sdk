import KeysProofs.Effect.Frame

open Aeneas Aeneas.Std Result fictionet_proto_keys

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KeysProofs.Effect

abbrev Hdr := fictionet_proto_asn1.asn1.Header
abbrev Span := fictionet_codec.parse.Span

/-! ## `Get::new` and `RsaPublic` -/

theorem rsa_read_effect (x : keys.RsaPublic) : ∃ b, keys.RsaPublic.read x = ok b := by
  unfold keys.RsaPublic.read; split <;> simp

/-- Outcome of `keys.Get.new`. -/
structure GetNewOutcome (root : keys.Kind) where
  g : keys.Get
  call : keys.Get.new root = ok g
  rootEq : g.root = root
  framesEq : g.frames = Std.Array.repeat 33#usize (fresh .Raw 0#usize)
  depthEq : g.depth = 0#usize

theorem get_new_effect (root : keys.Kind) : Nonempty (GetNewOutcome root) := by
  have hder : ∃ p, fictionet_proto_asn1.asn1.Header.parser .Der = ok p := by
    have h4 : UScalar.cast .U8 fictionet_proto_asn1.asn1.MAX_LENGTH_OCTETS = 126#u8 := by
      unfold fictionet_proto_asn1.asn1.MAX_LENGTH_OCTETS
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp
    simp only [fictionet_proto_asn1.asn1.Header.parser, fictionet_proto_asn1.asn1.Tag.universal,
      bind_ok, lift, fictionet_codec.ber.Base128.new, fictionet_codec.ber.Length.new, h4]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hder
  refine ⟨{
    g := _
    call := by
      simp only [keys.Get.new, fictionet_proto_asn1.asn1.Value.new, hp,
        fictionet_proto_asn1.asn1.Open.EMPTY, tag_null_effect,
        fictionet_proto_asn1.asn1.Check.new, frame_new_effect, bind_ok, keys.RsaPublic.new]
      rfl
    rootEq := rfl
    framesEq := rfl
    depthEq := rfl
  }⟩

/-! ## `Piece` and `Frame::step` on one octet -/

/-- Outcome of `Piece::new` on a one-octet array. -/
structure PieceOneOutcome (b : U8) where
  piece : fictionet_core.piece.Piece (Std.Array U8 1#usize)
  call : fictionet_core.piece.Piece.new
    (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) (Std.Array.make 1#usize [b]) = ok piece
  bytesEq : piece.bytes = Std.Array.make 1#usize [b]
  startEq : piece.start = 0#usize
  endVal : piece.end.val = 1

theorem piece_one_effect (b : U8) : Nonempty (PieceOneOutcome b) := by
  refine ⟨{
    piece := _
    call := by
      simp only [fictionet_core.piece.Piece.new, Std.Array.Insts.CoreConvertAsRefSlice,
        Std.Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
      rfl
    bytesEq := rfl
    startEq := rfl
    endVal := by simp [Slice.len]
  }⟩

theorem piece_next_one_effect (b : U8) (P : fictionet_core.piece.Piece (Std.Array U8 1#usize))
    (hb : P.bytes = Std.Array.make 1#usize [b]) (hs : P.start = 0#usize) (he : P.end.val = 1) :
    ∃ Q, fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
      (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) P = ok (some b, Q) ∧
      fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
        (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) Q = ok (none, Q) := by
  have h1 : Usize.checked_add 0#usize 1#usize = some 1#usize := cadd1 _ _ (by simp)
  have hlt : ¬ (P.end ≤ 0#usize) := by intro h; have : P.end.val ≤ 0 := h; omega
  refine ⟨{ P with start := 1#usize }, ?_, ?_⟩
  · simp [fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next,
      fictionet_core.piece.Piece.take_byte, fictionet_core.piece.Piece.is_empty, hs, hb, hlt,
      Std.Array.Insts.CoreConvertAsRefSlice.as_ref, core.slice.Slice.get,
      core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, h1, lift]
  · have hge : P.end ≤ 1#usize := by show P.end.val ≤ (1#usize).val; simp [he]
    simp [fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next,
      fictionet_core.piece.Piece.take_byte, fictionet_core.piece.Piece.is_empty, hge]

theorem frame_step_loop_end_effect (f : keys.Frame)
    (Q : fictionet_core.piece.Piece (Std.Array U8 1#usize))
    (hq : fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
        (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) Q = ok (none, Q)) :
    keys.Frame.Insts.Fictionet_codecMachineSMU8.step_loop
        (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
          (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize)) f Q true =
      ok (f.result, f.kind, f.fields, f.next, f.slot, f.version, f.first, f.second, f.nonzero,
        f.length, f.oid, f.algorithm, f.curve_len, f.key_len, Q, true) := by
  rw [keys.Frame.Insts.Fictionet_codecMachineSMU8.step_loop]
  cases h : f.result <;> simp [core.result.Result.is_ok, h, hq]

theorem frame_step_loop_one_effect (f : keys.Frame) (b : U8) (hres : f.result = .Ok ())
    (P Q : fictionet_core.piece.Piece (Std.Array U8 1#usize))
    (hq : fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
        (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) P = ok (some b, Q)) :
    keys.Frame.Insts.Fictionet_codecMachineSMU8.step_loop
        (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
          (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize)) f P false =
      (do
        let (r, f1) ← keys.Frame.advance_byte f b
        keys.Frame.Insts.Fictionet_codecMachineSMU8.step_loop
          (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
            (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize)) { f1 with result := r } Q true) := by
  rw [keys.Frame.Insts.Fictionet_codecMachineSMU8.step_loop]
  simp [core.result.Result.is_ok, hres, hq]

theorem frame_step_one_effect (f : keys.Frame) (b : U8) (hres : f.result = .Ok ())
    (r : core.result.Result Unit keys.Error) (f1 : keys.Frame)
    (hb : keys.Frame.advance_byte f b = ok (r, f1))
    (P : fictionet_core.piece.Piece (Std.Array U8 1#usize))
    (hpb : P.bytes = Std.Array.make 1#usize [b]) (hps : P.start = 0#usize) (hpe : P.end.val = 1) :
    ∃ t q, keys.Frame.Insts.Fictionet_codecMachineSMU8.step
          (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
            (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize)) f 0#u64 P =
        ok (t, { f1 with result := r }, q) := by
  obtain ⟨Q, hq1, hq2⟩ := piece_next_one_effect b P hpb hps hpe
  refine ⟨some 0#u64, Q, ?_⟩
  rw [keys.Frame.Insts.Fictionet_codecMachineSMU8.step, frame_step_loop_one_effect f b hres P Q hq1]
  simp [hb, frame_step_loop_end_effect _ Q hq2]

/-! ## `Get::event` and `Get::close` -/

theorem event_closure_effect (a b : fictionet_proto_asn1.asn1.Tag) :
    keys.Get.event.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once b a =
      ok (decide (a ≠ b)) := by
  simp [keys.Get.event.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, tag_eq_effect]

theorem event_root_effect (g : keys.Get) (h : Hdr) (sp : Span) (last : Bool)
    (hd : g.depth = 0#usize) (ht : kindTag g.root = some h.tag) (hk : g.root ≠ .ImplicitBits) :
    keys.Get.event g (if last then .Last (.Header h sp 0#usize) else .More (.Header h sp 0#usize))
        none =
      ok (.Ok (if last then .Last (.Header h sp 0#usize) else .More (.Header h sp 0#usize)),
        { g with frames := g.frames.set 0#usize (fresh g.root 0#usize), depth := 1#usize,
                 done := last }) := by
  have h1 : Usize.checked_add 0#usize 1#usize = some 1#usize := cadd1 _ _ (by simp)
  have hl : (0#usize).val < g.frames.val.length := by rw [frames_len]; simp
  cases last <;>
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub0, kind_tag_effect, ht, core.option.Option.is_some_and, event_closure_effect,
    frame_new_effect, kind_eq_effect, hk, lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    h1, core.option.Option.ok_or, Library.result_branch_ok, frames_back]

theorem event_child_effect (g : keys.Get) (h : Hdr) (sp : Span) (p d d1 : Usize)
    (hd : g.depth = d) (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d.val < 33)
    (parent : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (kind : keys.Kind) (slot : Usize) (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (kind, slot), parent'))
    (hk : kind ≠ .ImplicitBits) :
    keys.Get.event g (.More (.Header h sp d)) none =
      ok (.Ok (.More (.Header h sp d)),
        { g with frames := (g.frames.set p parent').set d (fresh kind slot), depth := d1,
                 done := false }) := by
  have hpl : p.val < 33 := by omega
  have hl2 : d.val < (g.frames.val.set p.val parent').length := by simp [frames_len]; omega
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub1 d p hp, hpar, hadv, Library.result_branch_ok, frame_new_effect, kind_eq_effect, hk,
    lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl2, frames_back, cadd1 d d1 hd1,
    core.option.Option.ok_or]

theorem event_child_err_effect (g : keys.Get) (h : Hdr) (sp : Span) (p d : Usize)
    (hd : g.depth = d) (hp : d.val = p.val + 1) (hlt : d.val < 33)
    (parent : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (e : keys.Error) (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Err e, parent')) :
    ∃ g', keys.Get.event g (.More (.Header h sp d)) none = ok (.Err e, g') := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub1 d p hp, hpar, hadv, lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hpl,
    Library.result_branch_err, Library.result_residual_same]

theorem event_public_effect (g : keys.Get) (h : Hdr) (sp : Span) (p d d1 : Usize)
    (hd : g.depth = d) (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d.val < 33)
    (parent : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (slot : Usize) (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (.ImplicitBits, slot), parent')) :
    keys.Get.event g (.More (.Header h sp d)) none =
      ok (.Ok (.More (.Header h sp d)),
        { g with frames := (g.frames.set p parent').set d
                   { fresh .ImplicitBits slot with algorithm := parent'.algorithm },
                 depth := d1, done := false }) := by
  have hpl : p.val < 33 := by omega
  have hl2 : d.val < (g.frames.val.set p.val parent').length := by simp [frames_len]; omega
  have hl3 : p.val < (g.frames.val.set p.val parent').length := by simp [frames_len]; omega
  have halg : keys.Get.parent_algorithm { g with frames := g.frames.set p parent', depth := d } d =
      ok parent'.algorithm := by
    simp [keys.Get.parent_algorithm, csub1 d p hp, lift, core.slice.Slice.get,
      core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl3]
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub1 d p hp, hpar, hadv, Library.result_branch_ok, frame_new_effect, kind_eq_effect,
    lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl2, frames_back, cadd1 d d1 hd1,
    core.option.Option.ok_or, halg]

theorem event_contents_effect (g : keys.Get) (sp : Span) (b : U8) (p d : Usize)
    (hd : g.depth = d) (hp : d.val = p.val + 1) (hlt : d.val < 33)
    (f : keys.Frame) (hf : g.frames.val[p.val]? = some f) (hres : f.result = .Ok ())
    (f' : keys.Frame) (hadv : keys.Frame.advance_byte f b = ok (.Ok (), f'))
    (hk : f'.kind ≠ .ImplicitBits ∨ f'.algorithm ≠ 1#u8) :
    keys.Get.event g (.More (.Contents sp)) (some b) =
      ok (.Ok (.More (.Contents sp)),
        { g with frames := g.frames.set p { f' with result := .Ok () }, done := false }) := by
  obtain ⟨po⟩ := piece_one_effect b
  obtain ⟨t, q, hst⟩ := frame_step_one_effect f b hres _ f' hadv po.piece po.bytesEq po.startEq po.endVal
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hrsa : ¬ (f'.kind = .ImplicitBits ∧ f'.algorithm = keys.alg.RSA ∧ 1 < f'.length.val) := by
    rw [alg_RSA_effect]; rintro ⟨h1, h2, -⟩
    rcases hk with hk | hk
    · exact hk h1
    · exact hk h2
  have hf' : g.frames.val[p.val]'hpl = f := by
    rw [List.getElem?_eq_getElem hpl] at hf; exact Option.some.inj hf
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    keys.Get.contents, hd, csub1 d p hp, core.option.Option.ok_or, Library.result_branch_ok, lift,
    Std.Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hpl, hf', po.call, hst, kind_eq_effect,
    frames_back, hrsa]

theorem event_end_root_effect (g : keys.Get) (t : fictionet_proto_asn1.asn1.Tag) (sp : Span)
    (hd : g.depth = 1#usize) (fr : keys.Frame) (hfr : g.frames.val[0]? = some fr)
    (r : core.result.Result Unit keys.Error) (hfin : keys.Frame.finish fr = ok r) :
    ∃ r' g', keys.Get.event g (.Last (.End t sp 0#usize)) none = ok (r', g') ∧
      (match r' with | .Ok _ => .Ok () | .Err x => .Err x) = r := by
  have h10 : Usize.checked_sub 1#usize 1#usize = some 0#usize := csub1 _ _ (by simp)
  have hl : 0 < g.frames.val.length := by rw [frames_len]; simp
  have hfr' : g.frames.val[0]'hl = fr := by
    rw [List.getElem?_eq_getElem hl] at hfr; exact Option.some.inj hfr
  cases r with
  | Err e =>
    refine ⟨.Err e, { g with depth := 0#usize }, ?_, rfl⟩
    simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
      keys.Get.close, hd, h10, lift, core.option.Option.ok_or, Library.result_branch_ok,
      Std.Array.to_slice, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin,
      Library.result_branch_err, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hrun : ∃ g', keys.Get.event g (.Last (.End t sp 0#usize)) none =
        ok (.Ok (.Last (.End t sp 0#usize)), g') := by
      simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
        keys.Get.close, hd, h10, lift, core.option.Option.ok_or, Library.result_branch_ok,
        Std.Array.to_slice, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin,
        keys.Get.finish_close, csub0, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
        kind_curve_key_length_effect]
      split <;> simp [Library.result_branch_ok]
    obtain ⟨g', hg'⟩ := hrun
    exact ⟨.Ok (.Last (.End t sp 0#usize)), g', hg', rfl⟩

theorem event_end_child_effect (g : keys.Get) (t : fictionet_proto_asn1.asn1.Tag) (sp : Span)
    (d d1 : Usize) (hd : g.depth = d1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd0 : d.val ≠ 0) (fr : keys.Frame) (hfr : g.frames.val[d.val]? = some fr)
    (r : core.result.Result Unit keys.Error) (hfin : keys.Frame.finish fr = ok r)
    (r2 : core.result.Result keys.Frame keys.Error) (g2 : keys.Get)
    (hfc : r = .Ok () → keys.Get.finish_close { g with depth := d } sp d fr = ok (r2, g2)) :
    keys.Get.event g (.More (.End t sp d)) none =
      ok (match r with
        | .Err e => (.Err e, { g with depth := d })
        | .Ok () => match r2 with
          | .Ok v => (.Ok (.More (.End t sp d)), { g2 with frames := g2.frames.set d v, done := false })
          | .Err e => (.Err e, g2)) := by
  have hl : d.val < g.frames.val.length := by rw [frames_len]; omega
  have hfr' : g.frames.val[d.val]'hl = fr := by
    rw [List.getElem?_eq_getElem hl] at hfr; exact Option.some.inj hfr
  have hd0' : d ≠ 0#usize := fun h => hd0 (by rw [h]; rfl)
  cases r with
  | Err e =>
    simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
      keys.Get.close, hd, csub1 d1 d hd1, lift, core.option.Option.ok_or, Library.result_branch_ok,
      core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin,
      Library.result_branch_err, Library.result_residual_same]
  | Ok u =>
    have hfc' := hfc rfl
    have hl2 : ∀ (g' : keys.Get), g'.frames.val.length = 33 := fun _ => frames_len _
    cases r2 with
    | Ok v =>
      simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
        keys.Get.close, hd, csub1 d1 d hd1, lift, core.option.Option.ok_or, Library.result_branch_ok,
        core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin, hd0', hfc',
        Std.Array.to_slice_mut, core.slice.Slice.get_mut, hl2, frames_back,
        List.getElem?_eq_getElem (show d.val < g2.frames.val.length by rw [hl2]; omega)]
    | Err e =>
      simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
        keys.Get.close, hd, csub1 d1 d hd1, lift, core.option.Option.ok_or, Library.result_branch_ok,
        core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin, hd0', hfc',
        Library.result_branch_err, Library.result_residual_same]

/-! ## `Get::finish_close` across all parent/child cases -/

/-- Frame kinds whose `finish_close` only records the span in the parent's `fields`. -/
inductive PlainCloseKind (parentKind : keys.Kind) : keys.Kind → Prop where
  | null : PlainCloseKind parentKind .Null
  | integer : PlainCloseKind parentKind .Integer
  | octets (hne : parentKind ≠ .EcPrivateKey) : PlainCloseKind parentKind .Octets
  | otherPrimeInfo : PlainCloseKind parentKind .OtherPrimeInfo
  | otherPrimeInfos : PlainCloseKind parentKind .OtherPrimeInfos

theorem fc_plain_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : PlainCloseKind parent.kind fr.kind) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  cases hfk : fr.kind <;> rw [hfk] at hk <;> cases hk
  all_goals simp_all [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back,
    array_back, kind_eq_effect]

theorem fc_version_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Version) (hpk : parent.kind ≠ .EcPrivateKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, version := fr.first } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk]

theorem fc_alg_oid_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Oid) (hpk : parent.kind = .AlgorithmIdentifier)
    (hs : fr.slot = 0#usize) (x : core.result.Result U8 keys.Error)
    (hx : keys.Frame.algorithm_code fr = ok x) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (match x with
        | .Ok a => (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, algorithm := a } })
        | .Err e => (.Err e, { g with frames := g.frames.set p { parent with fields := fs } })) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk, hs, hx]

theorem fc_param_oid_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Oid) (hpk : parent.kind = .AlgorithmIdentifier)
    (hs : fr.slot = 1#usize) (x : core.result.Result Usize keys.Error)
    (hx : keys.Frame.curve_width fr = ok x) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (match x with
        | .Ok w => (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, curve_len := w } })
        | .Err e => (.Err e, { g with frames := g.frames.set p { parent with fields := fs } })) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  have h10 : (1#usize : Usize) ≠ 0#usize := by decide
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk, hs, hx, h10]

theorem fc_algid_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .AlgorithmIdentifier) (hpk : parent.kind = .PrivateKeyInfo) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, algorithm := fr.algorithm, curve_len := fr.curve_len } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk]

theorem fc_public_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .ImplicitBits) (hpk : parent.kind = .PrivateKeyInfo)
    (hrsa : parent.algorithm ≠ 1#u8) (x : core.result.Result Unit keys.Error)
    (hx : keys.public_key_check parent.algorithm parent.curve_len fr.length fr.second = ok x) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (match x with
        | .Ok () => (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs } })
        | .Err e => (.Err e, { g with frames := g.frames.set p { parent with fields := fs } })) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  have hrsa' : parent.algorithm ≠ keys.alg.RSA := by rw [alg_RSA_effect]; exact hrsa
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk, hx, hrsa'] <;>
    split <;> simp

theorem fc_version_ec_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Version) (hpk : parent.kind = .EcPrivateKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (if fr.first = 1#u8 then (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, version := fr.first } })
        else (.Err .Version, { g with frames := g.frames.set p { parent with fields := fs, version := fr.first } })) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  by_cases h1 : fr.first = 1#u8 <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk, h1]

theorem fc_octets_ec_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Octets) (hpk : parent.kind = .EcPrivateKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, key_len := fr.length } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk]

theorem fc_params_oid_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Oid) (hpk : parent.kind = .Parameters)
    (hs : fr.slot = 0#usize) (x : core.result.Result Usize keys.Error)
    (hx : keys.Frame.curve_width fr = ok x) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (match x with
        | .Ok w => (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, curve_len := w } })
        | .Err e => (.Err e, { g with frames := g.frames.set p { parent with fields := fs } })) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk, hs, hx]

theorem fc_parameters_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Parameters) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, curve_len := fr.curve_len } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk]

theorem fc_bits_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Bits) (hpk : parent.kind = .PublicKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, first := fr.second, length := fr.length } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
    Library.result_residual_same, hk, hpk]

theorem fc_pubkey_ec_effect (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .PublicKey) (hpk : parent.kind = .EcPrivateKey)
    (x : core.result.Result Usize keys.Error) (hx : keys.point_length parent.curve_len fr.first = ok x) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (match x with
        | .Ok wanted => (if fr.length = wanted then .Ok fr else .Err .Length,
            { g with frames := g.frames.set p { parent with fields := fs } })
        | .Err e => (.Err e, { g with frames := g.frames.set p { parent with fields := fs } })) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read_effect g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  cases x with
  | Ok wanted =>
    by_cases hw : fr.length = wanted
    · simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
        core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back,
        array_back, kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
        Library.result_residual_same, hk, hpk, hx, hw]
    · have hw2 : fr.length.val ≠ wanted.val := fun h => hw (UScalar.eq_of_val_eq h)
      simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
        core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back,
        array_back, kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
        Library.result_residual_same, hk, hpk, hx, hw, hw2]
  | Err e =>
    simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
      core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back,
      array_back, kind_eq_effect, Library.result_branch_ok, Library.result_branch_err,
      Library.result_residual_same, hk, hpk, hx]

end KeysProofs.Effect
