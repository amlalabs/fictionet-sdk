import Library
import FictionetProtoKeys
import Keys.Spec.ProtoSpec
import Asn1.Facts.ProtoSpec
import Keys.Facts.Core
import KeysProofs.Lemmas.Checks
import Asn1Proofs.Lemmas.HeaderSteps

/-!
# The key parser, event by event

`Get` reads the events of the DER parser (`asn1::Value`): a header, the
contents octets one by one, and the end of each value. For each event
`Get::event` advances the frame of the enclosing value (`Frame::advance_tag`),
feeds the contents octet to the innermost frame (`Get::contents`, which runs
`Frame::step`), or closes a value (`Get::close`: `Frame::finish`, then
`Get::finish_close`, which records what the parent needs: the version, the
algorithm, the curve, the privateKey length, and checks the publicKey against
the algorithm).

The theorems here run the translated `Get::event` over the events of whole
values, from `Get::new`, and state what the parser decides against
`rfc/keys` (`Keys`).
-/

open Aeneas Aeneas.Std Result fictionet_proto_keys

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

noncomputable section

namespace KeysParse

open KeysChecks

/-- An event as `Get::event` takes it: the event and, for contents, the octet. -/
abbrev Ev := fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option U8

/-- The parse state between events: the first error, if any, and the parser. -/
abbrev St := core.result.Result Unit keys.Error × keys.Get

/-- One event, after an error nothing. The statements below write this
function out. -/
def step (acc : St) (e : Ev) : Result St :=
  match acc.1 with
  | .Err _ => ok acc
  | .Ok () => do
    let (r, g) ← keys.Get.event acc.2 e.1 e.2
    ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g)

theorem foldlM_err (es : List Ev) (x : keys.Error) (g : keys.Get) :
    es.foldlM step (.Err x, g) = ok (.Err x, g) := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [List.foldlM, step] using ih

/-! ## Scalars and arrays -/

theorem csub1 (a b : Usize) (h : a.val = b.val + 1) : Usize.checked_sub a 1#usize = some b := by
  have hs := Usize.checked_sub_bv_spec a 1#usize
  split at hs
  · rename_i z hz
    rw [hz]
    congr 1
    apply UScalar.eq_of_val_eq
    have := hs.2.1
    simp at this
    omega
  · simp at hs; omega

theorem csub0 : Usize.checked_sub 0#usize 1#usize = none := by
  have hs := Usize.checked_sub_bv_spec 0#usize 1#usize
  split at hs
  · simp at hs
  · rfl

theorem cadd1 (a b : Usize) (h : b.val = a.val + 1) : Usize.checked_add a 1#usize = some b := by
  have hs := Usize.checked_add_bv_spec a 1#usize
  split at hs
  · rename_i z hz
    rw [hz]
    congr 1
    apply UScalar.eq_of_val_eq
    have := hs.2.1
    simp at this
    omega
  · simp at hs
    have := b.hBounds
    scalar_tac

theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (x : α), l.set_opt i (some x) = l.set i x
  | [], _, _ => rfl
  | hd :: tl, i, x => by cases i <;> simp [List.set_opt, set_opt_some]

/-- Writing an element back through `to_slice_mut` and `get_mut`. -/
theorem array_back {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (x : α) :
    Std.Array.from_slice a (Slice.set_opt (Std.Array.to_slice a) i (some x)) = a.set i x := by
  rw [Std.Array.eq_iff]
  rw [Std.Array.from_slice_val _ _ (by simp [Slice.set_opt, Std.Array.to_slice])]
  simp [Slice.set_opt, Std.Array.to_slice, set_opt_some]

/-- Writing a frame back through `to_slice_mut` and `get_mut`. -/
theorem frames_back (a : Std.Array keys.Frame 33#usize) (i : Usize) (x : keys.Frame) :
    Std.Array.from_slice a (Slice.set_opt (Std.Array.to_slice a) i (some x)) = a.set i x := by
  rw [Std.Array.eq_iff]
  rw [Std.Array.from_slice_val _ _ (by simp [Slice.set_opt, Std.Array.to_slice])]
  simp [Slice.set_opt, Std.Array.to_slice, set_opt_some]

theorem frames_get (a : Std.Array keys.Frame 33#usize) (i : Usize) (h : i.val < 33) :
    (Std.Array.to_slice a)[i]? = some (a.val[i.val]'(by rw [a.property]; simpa using h)) := by
  simp [Std.Array.to_slice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem]

@[simp] theorem to_slice_val' (a : Std.Array keys.Frame 33#usize) :
    (Std.Array.to_slice a).val = a.val := by simp [Std.Array.to_slice]

theorem frames_len (a : Std.Array keys.Frame 33#usize) : a.val.length = 33 := by
  rw [a.property]; rfl

theorem frames_get_none (a : Std.Array keys.Frame 33#usize) (i : Usize) (h : 33 ≤ i.val) :
    (Std.Array.to_slice a)[i]? = none := by
  simp [Std.Array.to_slice, Slice.getElem?_Usize_eq]
  have := a.property
  simp at this
  omega

/-! ## Kinds and tags -/

deriving instance DecidableEq for fictionet_proto_asn1.asn1.Class
deriving instance DecidableEq for fictionet_proto_asn1.asn1.Tag

/-- `Kind == b` for one kind `b`. -/
macro "kind_eq_proof" : tactic => `(tactic| (intro a; cases a <;>
  simp [keys.Kind.Insts.CoreCmpPartialEqKind.eq, keys.Kind.read_discriminant]))

theorem kind_eq_implicit : ∀ a : keys.Kind,
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .ImplicitBits = ok (decide (a = .ImplicitBits)) := by
  kind_eq_proof
theorem kind_eq_pki : ∀ a : keys.Kind,
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .PrivateKeyInfo = ok (decide (a = .PrivateKeyInfo)) := by
  kind_eq_proof
theorem kind_eq_ec : ∀ a : keys.Kind,
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .EcPrivateKey = ok (decide (a = .EcPrivateKey)) := by
  kind_eq_proof
theorem kind_eq_alg : ∀ a : keys.Kind,
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .AlgorithmIdentifier =
      ok (decide (a = .AlgorithmIdentifier)) := by
  kind_eq_proof
theorem kind_eq_params : ∀ a : keys.Kind,
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .Parameters = ok (decide (a = .Parameters)) := by
  kind_eq_proof

theorem class_eq (a b : fictionet_proto_asn1.asn1.Class) :
    fictionet_proto_asn1.asn1.Class.Insts.CoreCmpPartialEqClass.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [fictionet_proto_asn1.asn1.Class.Insts.CoreCmpPartialEqClass.eq,
    fictionet_proto_asn1.asn1.Class.read_discriminant]

theorem tag_eq (a b : fictionet_proto_asn1.asn1.Tag) :
    fictionet_proto_asn1.asn1.Tag.Insts.CoreCmpPartialEqTag.eq a b = ok (decide (a = b)) := by
  obtain ⟨ca, pa, na⟩ := a
  obtain ⟨cb, pb, nb⟩ := b
  simp only [fictionet_proto_asn1.asn1.Tag.Insts.CoreCmpPartialEqTag.eq, class_eq]
  by_cases hp : pa = pb <;> by_cases hn : na = nb <;> simp [hp, hn]

/-- A universal tag. -/
abbrev univ (n : U32) (constructed : Bool := false) : fictionet_proto_asn1.asn1.Tag :=
  { «class» := .Universal, constructed, number := n }

/-- A context-specific tag. -/
abbrev ctx (n : U32) (constructed : Bool) : fictionet_proto_asn1.asn1.Tag :=
  { «class» := .ContextSpecific, constructed, number := n }

theorem tag_octets : fictionet_proto_asn1.asn1.Tag.OCTET_STRING = ok (univ 4#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.OCTET_STRING; rfl
theorem tag_sequence : fictionet_proto_asn1.asn1.Tag.SEQUENCE = ok (univ 16#u32 true) := by
  unfold fictionet_proto_asn1.asn1.Tag.SEQUENCE
  simp [fictionet_proto_asn1.asn1.Tag.universal, fictionet_proto_asn1.asn1.Tag.as_constructed]
theorem tag_set : fictionet_proto_asn1.asn1.Tag.SET = ok (univ 17#u32 true) := by
  unfold fictionet_proto_asn1.asn1.Tag.SET
  simp [fictionet_proto_asn1.asn1.Tag.universal, fictionet_proto_asn1.asn1.Tag.as_constructed]
theorem tag_integer : fictionet_proto_asn1.asn1.Tag.INTEGER = ok (univ 2#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.INTEGER; rfl
theorem tag_oid : fictionet_proto_asn1.asn1.Tag.OID = ok (univ 6#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.OID; rfl
theorem tag_null : fictionet_proto_asn1.asn1.Tag.NULL = ok (univ 5#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.NULL; rfl
theorem tag_bits : fictionet_proto_asn1.asn1.Tag.BIT_STRING = ok (univ 3#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.BIT_STRING; rfl
theorem tag_context (n : U32) : fictionet_proto_asn1.asn1.Tag.context n = ok (ctx n false) := by
  simp [fictionet_proto_asn1.asn1.Tag.context, fictionet_proto_asn1.asn1.Tag.universal]
theorem tag_constructed (t : fictionet_proto_asn1.asn1.Tag) :
    fictionet_proto_asn1.asn1.Tag.as_constructed t = ok { t with constructed := true } := by
  simp [fictionet_proto_asn1.asn1.Tag.as_constructed]

/-- The tag each kind of value has, as `Kind::tag` gives it. -/
def kindTag : keys.Kind → Option fictionet_proto_asn1.asn1.Tag
  | .PrivateKeyInfo | .EcPrivateKey | .RsaPrivateKey | .OtherPrimeInfo
  | .AlgorithmIdentifier | .Attribute | .OtherPrimeInfos => some (univ 16#u32 true)
  | .Attributes | .Parameters => some (ctx 0#u32 true)
  | .PublicKey => some (ctx 1#u32 true)
  | .AttributeValues => some (univ 17#u32 true)
  | .Version | .Integer => some (univ 2#u32)
  | .Ed25519PrivateKey | .X25519PrivateKey | .X448PrivateKey | .Ed448PrivateKey | .Octets =>
    some (univ 4#u32)
  | .Oid => some (univ 6#u32)
  | .Null => some (univ 5#u32)
  | .Bits => some (univ 3#u32)
  | .ImplicitBits => some (ctx 1#u32 false)
  | .Raw => none

theorem kind_tag (k : keys.Kind) : keys.Kind.tag k = ok (kindTag k) := by
  cases k <;> simp [keys.Kind.tag, kindTag, tag_octets, tag_sequence, tag_set, tag_integer,
    tag_oid, tag_null, tag_bits, tag_context, tag_constructed]

/-! ## The parser's state -/

/-- A fresh frame, as `Frame::new` makes it. -/
def fresh (kind : keys.Kind) (slot : Usize) : keys.Frame :=
  { result := .Ok (), kind, fields := Std.Array.repeat 10#usize fictionet_codec.parse.Span.EMPTY,
    next := 0#usize, slot, version := 0#u8, first := 0#u8, second := 0#u8, nonzero := false,
    length := 0#usize, oid := some 0#u128, algorithm := 0#u8, curve_len := 0#usize,
    key_len := 0#usize }

theorem frame_new (kind : keys.Kind) (slot : Usize) : keys.Frame.new kind slot = ok (fresh kind slot) :=
  rfl

theorem get_new (root : keys.Kind) : ∃ g, keys.Get.new root = ok g ∧ g.root = root ∧
    g.frames = Std.Array.repeat 33#usize (fresh .Raw 0#usize) ∧ g.depth = 0#usize := by
  simp only [keys.Get.new, fictionet_proto_asn1.asn1.Value.new, Asn1HeaderSteps.parser_der,
    fictionet_proto_asn1.asn1.Open.EMPTY, tag_null, fictionet_proto_asn1.asn1.Check.new, frame_new,
    bind_ok, keys.RsaPublic.new]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## One event -/

abbrev Hdr := fictionet_proto_asn1.asn1.Header
abbrev Span := fictionet_codec.parse.Span

theorem ne_tag (a b : fictionet_proto_asn1.asn1.Tag) :
    keys.Get.event.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once b a =
      ok (decide (a ≠ b)) := by
  simp [keys.Get.event.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, tag_eq]

/-- The header of the root value. -/
theorem event_root (g : keys.Get) (h : Hdr) (sp : Span) (last : Bool) (hd : g.depth = 0#usize)
    (ht : kindTag g.root = some h.tag) (hk : g.root ≠ .ImplicitBits) :
    keys.Get.event g (if last then .Last (.Header h sp 0#usize) else .More (.Header h sp 0#usize))
        none =
      ok (.Ok (if last then .Last (.Header h sp 0#usize) else .More (.Header h sp 0#usize)),
        { g with frames := g.frames.set 0#usize (fresh g.root 0#usize), depth := 1#usize,
                 done := last }) := by
  have h1 : Usize.checked_add 0#usize 1#usize = some 1#usize := cadd1 _ _ (by simp)
  have hl : (0#usize).val < g.frames.val.length := by rw [frames_len]; simp
  cases last <;>
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub0, kind_tag, ht, core.option.Option.is_some_and, ne_tag, frame_new, kind_eq_implicit,
    hk, lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    h1, core.option.Option.ok_or, Library.result_branch_ok, frames_back]

/-- The header of a value inside another, other than a publicKey. -/
theorem event_child (g : keys.Get) (h : Hdr) (sp : Span) (p d d1 : Usize)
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
  have hne : p.val ≠ d.val := by omega
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub1 d p hp, hpar, hadv, Library.result_branch_ok, frame_new, kind_eq_implicit, hk,
    lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl2, frames_back, cadd1 d d1 hd1,
    core.option.Option.ok_or]

/-- The header of a OneAsymmetricKey publicKey: its frame records the
algorithm. -/
theorem event_public (g : keys.Get) (h : Hdr) (sp : Span) (p d d1 : Usize)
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
  have hne : p.val ≠ d.val := by omega
  have halg : keys.Get.parent_algorithm { g with frames := g.frames.set p parent', depth := d } d =
      ok parent'.algorithm := by
    simp [keys.Get.parent_algorithm, csub1 d p hp, lift, core.slice.Slice.get,
      core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl3]
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub1 d p hp, hpar, hadv, Library.result_branch_ok, frame_new, kind_eq_implicit,
    lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl2, frames_back, cadd1 d d1 hd1,
    core.option.Option.ok_or, halg]

/-- The piece `Get::contents` makes of one octet. -/
theorem piece_one (b : U8) : ∃ P : fictionet_core.piece.Piece (Std.Array U8 1#usize), fictionet_core.piece.Piece.new
    (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) (Std.Array.make 1#usize [b]) = ok P ∧
    P.bytes = Std.Array.make 1#usize [b] ∧ P.start = 0#usize ∧ P.end.val = 1 := by
  simp only [fictionet_core.piece.Piece.new, Std.Array.Insts.CoreConvertAsRefSlice,
    Std.Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  exact ⟨_, rfl, rfl, rfl, by simp [Slice.len]⟩

theorem piece_next_one (b : U8) (P : fictionet_core.piece.Piece (Std.Array U8 1#usize))
    (hb : P.bytes = Std.Array.make 1#usize [b]) (hs : P.start = 0#usize) (he : P.end.val = 1) :
    ∃ Q, fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
      (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) P = ok (some b, Q) ∧
      fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
        (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) Q = ok (none, Q) := by
  have h1 : Usize.checked_add 0#usize 1#usize = some 1#usize := cadd1 _ _ (by simp)
  have hlt : ¬ (P.end ≤ 0#usize) := by intro h; have : P.end.val ≤ 0 := h; omega
  refine ⟨{ P with start := 1#usize }, ?_, ?_⟩
  · simp [fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next,
      fictionet_core.piece.Piece.take_byte,
      fictionet_core.piece.Piece.is_empty, hs, hb, hlt, Std.Array.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, h1, lift]
  · have hge : P.end ≤ 1#usize := by
      show P.end.val ≤ (1#usize).val; simp [he]
    simp [fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next,
      fictionet_core.piece.Piece.take_byte,
      fictionet_core.piece.Piece.is_empty, hge]

/-- The step loop once the piece is empty, or after an error. -/
theorem loop_end (f : keys.Frame) (Q : fictionet_core.piece.Piece (Std.Array U8 1#usize))
    (hq : fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
        (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize) Q = ok (none, Q)) :
    keys.Frame.Insts.Fictionet_codecMachineSMU8.step_loop
        (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
          (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize)) f Q true =
      ok (f.result, f.kind, f.fields, f.next, f.slot, f.version, f.first, f.second, f.nonzero,
        f.length, f.oid, f.algorithm, f.curve_len, f.key_len, Q, true) := by
  rw [keys.Frame.Insts.Fictionet_codecMachineSMU8.step_loop]
  cases h : f.result <;> simp [core.result.Result.is_ok, h, hq]

theorem loop_one (f : keys.Frame) (b : U8) (hres : f.result = .Ok ())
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

/-- `Frame::step` on a one-octet piece: `advance_byte` once. -/
theorem frame_step_one (f : keys.Frame) (b : U8) (hres : f.result = .Ok ())
    (r : core.result.Result Unit keys.Error) (f1 : keys.Frame)
    (hb : keys.Frame.advance_byte f b = ok (r, f1))
    (P : fictionet_core.piece.Piece (Std.Array U8 1#usize))
    (hpb : P.bytes = Std.Array.make 1#usize [b]) (hps : P.start = 0#usize) (hpe : P.end.val = 1) :
    ∃ t q, keys.Frame.Insts.Fictionet_codecMachineSMU8.step
          (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
            (Std.Array.Insts.CoreConvertAsRefSlice U8 1#usize)) f 0#u64 P =
        ok (t, { f1 with result := r }, q) := by
  obtain ⟨Q, hq1, hq2⟩ := piece_next_one b P hpb hps hpe
  refine ⟨some 0#u64, Q, ?_⟩
  rw [keys.Frame.Insts.Fictionet_codecMachineSMU8.step, loop_one f b hres P Q hq1]
  simp [hb, loop_end _ Q hq2]

/-- One contents octet of a value other than an rsaEncryption publicKey. -/
theorem event_contents (g : keys.Get) (sp : Span) (b : U8) (p d : Usize)
    (hd : g.depth = d) (hp : d.val = p.val + 1) (hlt : d.val < 33)
    (f : keys.Frame) (hf : g.frames.val[p.val]? = some f) (hres : f.result = .Ok ())
    (f' : keys.Frame) (hadv : keys.Frame.advance_byte f b = ok (.Ok (), f'))
    (hk : f'.kind ≠ .ImplicitBits ∨ f'.algorithm ≠ 1#u8) :
    keys.Get.event g (.More (.Contents sp)) (some b) =
      ok (.Ok (.More (.Contents sp)),
        { g with frames := g.frames.set p { f' with result := .Ok () }, done := false }) := by
  obtain ⟨P, hP, hpb, hps, hpe⟩ := piece_one b
  obtain ⟨t, q, hst⟩ := frame_step_one f b hres _ f' hadv P hpb hps hpe
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hrsa : ¬ (f'.kind = .ImplicitBits ∧ f'.algorithm = keys.alg.RSA ∧ 1 < f'.length.val) := by
    rw [alg_RSA]; rintro ⟨h1, h2, -⟩
    rcases hk with hk | hk
    · exact hk h1
    · exact hk h2
  have hf' : g.frames.val[p.val]'hpl = f := by
    rw [List.getElem?_eq_getElem hpl] at hf; exact Option.some.inj hf
  simp [keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    keys.Get.contents, hd, csub1 d p hp, core.option.Option.ok_or, Library.result_branch_ok, lift,
    Std.Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hpl, hf', hP, hst, kind_eq_implicit,
    frames_back, hrsa]

/-! ## Runs of events -/

/-- A frame `f` is the frame `f0` after the contents octets `c`: what
`advance_byte` keeps changes, nothing else does. -/
structure ReadFrom (f0 : keys.Frame) (c : List U8) (f : keys.Frame) : Prop where
  result : f.result = .Ok ()
  kind : f.kind = f0.kind
  fields : f.fields = f0.fields
  next : f.next = f0.next
  slot : f.slot = f0.slot
  version : f.version = f0.version
  algorithm : f.algorithm = f0.algorithm
  curve_len : f.curve_len = f0.curve_len
  key_len : f.key_len = f0.key_len
  length : f.length.val = c.length
  first : f.first = c.headD 0#u8
  second : f.second = (c.drop 1).headD 0#u8
  nonzero : f.nonzero = (decide (f0.kind = .Integer) && c.any (· != 0#u8))
  oid : f.oid.map (·.val) = if f0.kind = .Oid then accList c else some 0

/-- A frame before its contents. -/
structure Empty (f0 : keys.Frame) : Prop where
  result : f0.result = .Ok ()
  length : f0.length = 0#usize
  first : f0.first = 0#u8
  second : f0.second = 0#u8
  nonzero : f0.nonzero = false
  oid : f0.oid = some 0#u128

theorem empty_fresh (kind : keys.Kind) (slot : Usize) (a : U8) :
    Empty { fresh kind slot with algorithm := a } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem empty_fresh' (kind : keys.Kind) (slot : Usize) : Empty (fresh kind slot) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem readFrom_nil (f0 : keys.Frame) (h : Empty f0) : ReadFrom f0 [] f0 := by
  obtain ⟨hr, hl, hf, hs, hn, ho⟩ := h
  exact ⟨hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hl], by simp [hf], by simp [hs],
    by simp [hn], by simp [ho, accList]⟩

theorem readFrom_snoc {f0 f : keys.Frame} {c : List U8} (h : ReadFrom f0 c f) (b : U8)
    (hl : c.length < Usize.max) :
    ∃ f', keys.Frame.advance_byte f b = ok (.Ok (), f') ∧ ReadFrom f0 (c ++ [b]) { f' with result := .Ok () } := by
  obtain ⟨n, o, hn, ho, hstep⟩ := advance_byte_spec f b (by rw [h.length]; exact hl)
  refine ⟨_, hstep, ?_⟩
  have hk : f.kind = f0.kind := h.kind
  have hlen := h.length
  constructor
  · rfl
  · exact h.kind
  · exact h.fields
  · exact h.next
  · exact h.slot
  · exact h.version
  · exact h.algorithm
  · exact h.curve_len
  · exact h.key_len
  · show n.val = (c ++ [b]).length
    simp [hn, hlen]
  · show (if f.length = 0#usize then b else f.first) = (c ++ [b]).headD 0#u8
    rw [h.first]
    by_cases hp : c = []
    · subst hp
      have : f.length = 0#usize := by apply UScalar.eq_of_val_eq; simpa using hlen
      simp [this]
    · have : f.length ≠ 0#usize := by
        intro he; have := congrArg UScalar.val he; simp [hlen] at this; exact hp this
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
      simp [this]
  · show (if f.length = 1#usize then b else f.second) = ((c ++ [b]).drop 1).headD 0#u8
    rw [h.second]
    match c, hlen with
    | [], hlen =>
      have : f.length ≠ 1#usize := by
        intro he; have := congrArg UScalar.val he; simp [hlen] at this
      simp [this]
    | [x], hlen =>
      have : f.length = 1#usize := by apply UScalar.eq_of_val_eq; simpa using hlen
      simp [this]
    | x :: y :: ys, hlen =>
      have : f.length ≠ 1#usize := by
        intro he; have := congrArg UScalar.val he; simp [hlen] at this
      simp [this]
  · show (if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero) =
      (decide (f0.kind = .Integer) && (c ++ [b]).any (· != 0#u8))
    rw [h.nonzero, hk]
    by_cases hki : f0.kind = .Integer <;> simp [hki, List.any_append]
  · show o.map (·.val) = if f0.kind = .Oid then accList (c ++ [b]) else some 0
    rw [ho, hk]
    by_cases hko : f0.kind = .Oid
    · simp only [hko, ite_true]
      rw [h.oid]
      simp [hko, accList, List.foldl_append]
    · simp only [hko, ite_false]
      rw [h.oid]
      simp [hko]

/-- The contents events of a value. -/
def contentsEvents (sp : Span) (c : List U8) : List Ev :=
  c.map (fun b => (.More (.Contents sp), some b))

/-- The contents octets `c` of the innermost value, at frame `p`. -/
theorem run_contents (sp : Span) (p d : Usize) (hp : d.val = p.val + 1) (hlt : d.val < 33)
    (f0 : keys.Frame) (h0 : Empty f0) (hk : f0.kind ≠ .ImplicitBits ∨ f0.algorithm ≠ 1#u8) :
    ∀ (c pre : List U8) (g : keys.Get) (f : keys.Frame), g.depth = d → g.done = false →
      g.frames.val[p.val]? = some f → ReadFrom f0 pre f → pre.length + c.length ≤ Usize.max →
      ∃ f', ReadFrom f0 (pre ++ c) f' ∧
        (contentsEvents sp c).foldlM step (.Ok (), g) = ok (.Ok (), { g with frames := g.frames.set p f' })
  | [], pre, g, f, _, _, hf, hr, _ => by
    refine ⟨f, by simpa using hr, ?_⟩
    have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
    have : g.frames.set p f = g.frames := by
      rw [Std.Array.eq_iff, Std.Array.set_val_eq]
      rw [List.getElem?_eq_getElem hpl] at hf
      rw [← Option.some.inj hf, List.set_getElem_self]
    simp [contentsEvents, this]
    rfl
  | b :: c, pre, g, f, hd, hdone, hf, hr, hl => by
    obtain ⟨f', hadv, hr'⟩ := readFrom_snoc hr b (by simp at hl; omega)
    have hk' : f'.kind ≠ .ImplicitBits ∨ f'.algorithm ≠ 1#u8 := by
      have h1 : f'.kind = f0.kind := hr'.kind
      have h2 : f'.algorithm = f0.algorithm := hr'.algorithm
      rw [h1, h2]; exact hk
    have hres : f.result = .Ok () := hr.result
    have he := event_contents g sp b p d hd hp hlt f hf hres f' hadv hk'
    have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
    obtain ⟨f2, hr2, hrun⟩ := run_contents sp p d hp hlt f0 h0 hk c (pre ++ [b])
      { g with frames := g.frames.set p { f' with result := .Ok () } } { f' with result := .Ok () }
      hd hdone (by simp [Std.Array.set_val_eq, List.getElem?_set, hpl]; omega) hr'
      (by simp at hl ⊢; omega)
    refine ⟨f2, by simpa using hr2, ?_⟩
    have hg : { g with frames := g.frames.set p { f' with result := .Ok () }, done := false } =
        { g with frames := g.frames.set p { f' with result := .Ok () } } := by rw [← hdone]
    have hs1 : step (.Ok (), g) (.More (.Contents sp), some b) =
        ok (.Ok (), { g with frames := g.frames.set p { f' with result := .Ok () } }) := by
      simp [step, he, hg]
    have hc : contentsEvents sp (b :: c) = (.More (.Contents sp), some b) :: contentsEvents sp c := rfl
    rw [hc, List.foldlM_cons, hs1, bind_tc_ok, hrun]
    congr 3
    rw [Std.Array.eq_iff]
    simp [Std.Array.set_val_eq]

/-- The end of the root value: the parser's answer is `Frame::finish`'s. -/
theorem step_end_root (g : keys.Get) (t : fictionet_proto_asn1.asn1.Tag) (sp : Span)
    (hd : g.depth = 1#usize) (fr : keys.Frame) (hfr : g.frames.val[0]? = some fr)
    (r : core.result.Result Unit keys.Error) (hfin : keys.Frame.finish fr = ok r) :
    ∃ g', step (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') := by
  have h10 : Usize.checked_sub 1#usize 1#usize = some 0#usize := csub1 _ _ (by simp)
  have hl : 0 < g.frames.val.length := by rw [frames_len]; simp
  have hfr' : g.frames.val[0]'hl = fr := by
    rw [List.getElem?_eq_getElem hl] at hfr; exact Option.some.inj hfr
  cases r with
  | Err e =>
    simp [step, keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
      keys.Get.close, hd, h10, lift, core.option.Option.ok_or, Library.result_branch_ok,
      Std.Array.to_slice, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin,
      Library.result_branch_err, Library.result_residual_same]
  | Ok u =>
    simp [step, keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
      keys.Get.close, hd, h10, lift, core.option.Option.ok_or, Library.result_branch_ok,
      core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin,
      keys.Get.finish_close, csub0, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
      kind_curve_key_length]
    split <;> simp [Library.result_branch_ok]

/-! ## RFC 8410 Section 7: CurvePrivateKey -/

theorem step_eq : (fun (acc : core.result.Result Unit keys.Error × keys.Get)
    (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
      match acc.1 with
      | .Err _ => ok acc
      | .Ok () => do
        let (r, g) ← keys.Get.event acc.2 e.1 e.2
        ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g)) = step := by
  funext acc e
  rcases acc with ⟨r, g⟩
  cases r <;> rfl

/-- The kind of the CurvePrivateKey of each curve algorithm. -/
def curveKind : Keys.CurveAlg → keys.Kind
  | .ed25519 => .Ed25519PrivateKey
  | .x25519 => .X25519PrivateKey
  | .x448 => .X448PrivateKey
  | .ed448 => .Ed448PrivateKey

theorem usize_bne (x y : Usize) : (x != y) = !(decide (x.val = y.val)) := by
  by_cases h : x.val = y.val
  · have : x = y := UScalar.eq_of_val_eq h
    simp [this]
  · have : x ≠ y := fun he => h (by rw [he])
    simp [this, h]

theorem finish_curve (a : Keys.CurveAlg) (f : keys.Frame) (hk : f.kind = curveKind a) :
    keys.Frame.finish f =
      ok (if f.length.val = a.keyLength then .Ok () else .Err .Length) := by
  cases a <;> simp only [keys.Frame.finish, hk, curveKind, kind_curve_key_length, bind_ok,
    Keys.CurveAlg.keyLength]
  · by_cases h : f.length.val = 32 <;> simp [usize_bne, h]
  · by_cases h : f.length.val = 56 <;> simp [usize_bne, h]
  · by_cases h : f.length.val = 32 <;> simp [usize_bne, h]
  · by_cases h : f.length.val = 57 <;> simp [usize_bne, h]

/-- `curve_private_key_rfc` for the kind of one algorithm. -/
theorem curve_private_key_aux (a : Keys.CurveAlg) (kind : keys.Kind) (hkd : kind = curveKind a) (c : Asn1Spec.Bytes) (h : fictionet_proto_asn1.asn1.Header)
    (sh sc se : fictionet_codec.parse.Span) (t : fictionet_proto_asn1.asn1.Tag)
    (htag : h.tag = { «class» := .Universal, constructed := false, number := 4#u32 })
    (hl : c.length ≤ Usize.max) (g0 : keys.Get) (hg0 : keys.Get.new kind = ok g0) :
    ∃ r g, (List.foldlM
          (fun (acc : core.result.Result Unit keys.Error × keys.Get)
              (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
            match acc.1 with
            | .Err _ => ok acc
            | .Ok () => do
              let (r, g) ← keys.Get.event acc.2 e.1 e.2
              ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
          (.Ok (), g0)
          ((.More (.Header h sh 0#usize), none) ::
            c.map (fun b => (.More (.Contents sc), some ⟨b.toBitVec⟩)) ++
            [(.Last (.End t se 0#usize), none)])) = ok (r, g) ∧
      (r = .Ok () ↔ ∀ e, ¬ Keys.CurveKeyMust a c e) := by
  rw [step_eq]
  subst hkd
  obtain ⟨g0', hg0', hroot, hframes, hdepth⟩ := get_new (curveKind a)
  have hge : g0 = g0' := by rw [hg0'] at hg0; simpa using hg0.symm
  subst hge
  -- the header
  have ht : kindTag g0.root = some h.tag := by rw [hroot, htag]; cases a <;> rfl
  have hk : g0.root ≠ .ImplicitBits := by rw [hroot]; cases a <;> simp [curveKind]
  have he1 := event_root g0 h sh false hdepth ht hk
  simp only [Bool.false_eq_true, ite_false] at he1
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g0 with frames := Std.Array.set g0.frames 0#usize (fresh g0.root 0#usize),
                     depth := 1#usize, done := false } := ⟨_, rfl⟩
  have hs1 : step (.Ok (), g0) (.More (.Header h sh 0#usize), none) = ok (.Ok (), g1) := by
    simp [step, he1, hg1]
  -- the contents
  have hf1 : g1.frames.val[(0#usize).val]? = some (fresh (curveKind a) 0#usize) := by
    simp [hg1, Std.Array.set_val_eq, hroot, List.getElem?_set, frames_len]
  obtain ⟨f, hrf, hrun⟩ := run_contents sc 0#usize 1#usize (by simp) (by simp)
    (fresh (curveKind a) 0#usize) (empty_fresh' _ _) (Or.inl (by cases a <;> simp [fresh, curveKind]))
    (c.map octet) [] g1 (fresh (curveKind a) 0#usize) (by rw [hg1]) (by rw [hg1]) hf1
    (readFrom_nil _ (empty_fresh' _ _))
    (by simpa using hl)
  have hcs : c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sc)),
      some (⟨b.toBitVec⟩ : U8))) = contentsEvents sc (c.map octet) := by
    simp [contentsEvents, List.map_map]
  -- the end
  have hk2 : f.kind = curveKind a := by rw [hrf.kind]; rfl
  have hfin := finish_curve a f hk2
  obtain ⟨g2, hg2⟩ : ∃ g2 : keys.Get,
      g2 = { g1 with frames := Std.Array.set g1.frames 0#usize f } := ⟨_, rfl⟩
  have hf2 : g2.frames.val[0]? = some f := by
    simp [hg2, Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨g3, hs3⟩ := step_end_root g2 t se (by simp [hg2, hg1]) f hf2 _ hfin
  refine ⟨if f.length.val = a.keyLength then .Ok () else .Err .Length, g3, ?_, ?_⟩
  · rw [List.foldlM_append, List.foldlM_cons, hs1, bind_tc_ok, hcs, hrun, bind_tc_ok]
    simp only [List.foldlM_cons, List.foldlM_nil]
    rw [← hg2, hs3]
    simp
  · have hlen : f.length.val = c.length := by rw [hrf.length]; simp
    rw [hlen]
    constructor
    · intro hr e he
      cases e <;> simp [Keys.CurveKeyMust] at he
      simp [he] at hr
    · intro hall
      have : c.length = a.keyLength := by
        by_contra hne
        exact hall .privateKeyLength hne
      simp [this]

/-- The events of the CurvePrivateKey of an RFC 8410 key with contents `c`. -/
theorem curve_private_key_rfc (a : Keys.CurveAlg) (c : Asn1Spec.Bytes) (h : fictionet_proto_asn1.asn1.Header)
    (sh sc se : fictionet_codec.parse.Span) (t : fictionet_proto_asn1.asn1.Tag)
    (htag : h.tag = { «class» := .Universal, constructed := false, number := 4#u32 })
    (hl : c.length ≤ Usize.max) (g0 : keys.Get)
    (hg0 : keys.Get.new (match a with
      | .ed25519 => .Ed25519PrivateKey | .x25519 => .X25519PrivateKey
      | .x448 => .X448PrivateKey | .ed448 => .Ed448PrivateKey) = ok g0) :
    ∃ r g, (List.foldlM
          (fun (acc : core.result.Result Unit keys.Error × keys.Get)
              (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
            match acc.1 with
            | .Err _ => ok acc
            | .Ok () => do
              let (r, g) ← keys.Get.event acc.2 e.1 e.2
              ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
          (.Ok (), g0)
          ((.More (.Header h sh 0#usize), none) ::
            c.map (fun b => (.More (.Contents sc), some ⟨b.toBitVec⟩)) ++
            [(.Last (.End t se 0#usize), none)])) = ok (r, g) ∧
      (r = .Ok () ↔ ∀ e, ¬ Keys.CurveKeyMust a c e) := by
  exact curve_private_key_aux a _ (by cases a <;> rfl) c h sh sc se t htag hl g0 hg0

/-! ## Identifiers -/

/-- A fresh frame after contents `c` is what `KeysChecks.Read` describes. -/
theorem read_of (kind : keys.Kind) (slot : Usize) (c : List U8) (f : keys.Frame)
    (h : ReadFrom (fresh kind slot) c f) : Read kind slot c f :=
  ⟨h.kind, h.slot, h.result, h.fields, h.next, h.version, h.algorithm, h.curve_len, h.key_len,
    h.length, h.first, h.second, h.nonzero, h.oid⟩

abbrev kRsa : List UInt8 := [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]
abbrev kPss : List UInt8 := [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a]
abbrev kEc : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
abbrev kEcDh : List UInt8 := [0x2b, 0x81, 0x04, 0x01, 0x0c]
abbrev kEcMqv : List UInt8 := [0x2b, 0x81, 0x04, 0x01, 0x0d]
abbrev kEd25519 : List UInt8 := [0x2b, 0x65, 0x70]
abbrev kX25519 : List UInt8 := [0x2b, 0x65, 0x6e]
abbrev kX448 : List UInt8 := [0x2b, 0x65, 0x6f]
abbrev kEd448 : List UInt8 := [0x2b, 0x65, 0x71]
abbrev kP256 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]
abbrev kP384 : List UInt8 := [0x2b, 0x81, 0x04, 0x00, 0x22]
abbrev kP521 : List UInt8 := [0x2b, 0x81, 0x04, 0x00, 0x23]

/-- `Frame::algorithm_code` after the contents `c` of an identifier. -/
theorem algorithm_code_read {slot : Usize} {c : List UInt8} {f : keys.Frame}
    (hr : Read .Oid slot (c.map octet) f) :
    keys.Frame.algorithm_code f = ok (
      if c = kRsa then .Ok 1#u8 else if c = kEc then .Ok 2#u8 else if c = kEcDh then .Ok 2#u8
      else if c = kEcMqv then .Ok 2#u8 else if c = kEd25519 then .Ok 3#u8
      else if c = kX25519 then .Ok 4#u8 else if c = kX448 then .Ok 5#u8
      else if c = kEd448 then .Ok 6#u8 else .Err .Algorithm) := by
  simp only [keys.Frame.algorithm_code,
    is_oid_read hr fictionet_proto_x509.x509.oid.RSA_ENCRYPTION kRsa (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY kEc (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr keys.ids.EC_DH kEcDh (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr keys.ids.EC_MQV kEcMqv (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr fictionet_proto_x509.x509.oid.ED25519 kEd25519 (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr keys.ids.X25519 kX25519 (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr keys.ids.X448 kX448 (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr keys.ids.ED448 kEd448 (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    alg_RSA, alg_EC, alg_ED25519, alg_X25519, alg_X448, alg_ED448, bind_ok, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `Frame::curve_width` after the contents `c` of an identifier. -/
theorem curve_width_read {slot : Usize} {c : List UInt8} {f : keys.Frame}
    (hr : Read .Oid slot (c.map octet) f) :
    keys.Frame.curve_width f = ok (
      if c = kP256 then .Ok 32#usize else if c = kP384 then .Ok 48#usize
      else if c = kP521 then .Ok 66#usize else .Err .Algorithm) := by
  simp only [keys.Frame.curve_width,
    is_oid_read hr fictionet_proto_x509.x509.oid.PRIME256V1 kP256 (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr fictionet_proto_x509.x509.oid.SECP384R1 kP384 (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide),
    is_oid_read hr keys.ids.SECP521R1 kP521 (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES, keys.ids.EC_DH, keys.ids.EC_MQV, keys.ids.X25519, keys.ids.X448, keys.ids.ED448, keys.ids.SECP521R1]; decide) (by decide), bind_ok, decide_eq_true_eq]
  split_ifs <;> rfl

/-- The code `Frame::algorithm_code` gives, by the algorithm's class. -/
def algCode : Keys.AlgClass → core.result.Result U8 keys.Error
  | .rsa => .Ok 1#u8
  | .ec _ => .Ok 2#u8
  | .curve .ed25519 => .Ok 3#u8
  | .curve .x25519 => .Ok 4#u8
  | .curve .x448 => .Ok 5#u8
  | .curve .ed448 => .Ok 6#u8
  | _ => .Err .Algorithm

theorem content_iff {c : List UInt8} {o : Asn1Spec.Oid}
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) c) o) (o' : Asn1Spec.Oid) (k : List UInt8)
    (hv : o'.valid) (hk : o'.content = k) : c = k ↔ o = o' := by
  rw [← hk]; exact oid_of_content ho o' hv

theorem algorithm_class {c : List UInt8} {o : Asn1Spec.Oid}
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) c) o) :
    (if c = kRsa then .Ok 1#u8 else if c = kEc then .Ok 2#u8 else if c = kEcDh then .Ok 2#u8
      else if c = kEcMqv then .Ok 2#u8 else if c = kEd25519 then .Ok 3#u8
      else if c = kX25519 then .Ok 4#u8 else if c = kX448 then .Ok 5#u8
      else if c = kEd448 then .Ok 6#u8 else (.Err .Algorithm : core.result.Result U8 keys.Error)) =
      algCode (Keys.classify o) := by
  have e1 := content_iff ho Keys.oidRsaEncryption kRsa (by simp [Keys.oidRsaEncryption, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e2 := content_iff ho Keys.oidEcPublicKey kEc (by simp [Keys.oidEcPublicKey, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e3 := content_iff ho Keys.oidEcDH kEcDh (by simp [Keys.oidEcDH, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e4 := content_iff ho Keys.oidEcMQV kEcMqv (by simp [Keys.oidEcMQV, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e5 := content_iff ho Keys.oidEd25519 kEd25519 (by simp [Keys.oidEd25519, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e6 := content_iff ho Keys.oidX25519 kX25519 (by simp [Keys.oidX25519, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e7 := content_iff ho Keys.oidX448 kX448 (by simp [Keys.oidX448, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e8 := content_iff ho Keys.oidEd448 kEd448 (by simp [Keys.oidEd448, Asn1Spec.Oid.valid]) (by decide +kernel)
  have e9 := content_iff ho Keys.oidRsassaPss kPss (by simp [Keys.oidRsassaPss, Asn1Spec.Oid.valid]) (by decide +kernel)
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr e3 rfl rfl, if_congr e4 rfl rfl,
    if_congr e5 rfl rfl, if_congr e6 rfl rfl, if_congr e7 rfl rfl, if_congr e8 rfl rfl]
  by_cases h1 : o = Keys.oidRsaEncryption
  · subst h1; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h9 : o = Keys.oidRsassaPss
  · subst h9; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h2 : o = Keys.oidEcPublicKey
  · subst h2; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h3 : o = Keys.oidEcDH
  · subst h3; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h4 : o = Keys.oidEcMQV
  · subst h4; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h5 : o = Keys.oidEd25519
  · subst h5; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h6 : o = Keys.oidX25519
  · subst h6; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h7 : o = Keys.oidX448
  · subst h7; simp (config := {decide := true}) [Keys.classify, algCode]
  by_cases h8 : o = Keys.oidEd448
  · subst h8; simp (config := {decide := true}) [Keys.classify, algCode]
  simp [Keys.classify, h1, h2, h3, h4, h5, h6, h7, h8, h9, algCode]

/-- The width `Frame::curve_width` gives, by the named curve. -/
def curveWidth : Option Keys.Curve → core.result.Result Usize keys.Error
  | some .p256 => .Ok 32#usize
  | some .p384 => .Ok 48#usize
  | some .p521 => .Ok 66#usize
  | none => .Err .Algorithm

theorem curve_class (c : List UInt8) :
    (if c = kP256 then .Ok 32#usize else if c = kP384 then .Ok 48#usize
      else if c = kP521 then .Ok 66#usize else (.Err .Algorithm : core.result.Result Usize keys.Error)) =
      curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c))) := by
  have h1 : Keys.Curve.p256.oid.content = kP256 := by decide +kernel
  have h2 : Keys.Curve.p384.oid.content = kP384 := by decide +kernel
  have h3 : Keys.Curve.p521.oid.content = kP521 := by decide +kernel
  simp only [Keys.curveOfParams, Keys.allCurves, List.find?, h1, h2, h3]
  by_cases a : c = kP256
  · subst a; simp [curveWidth]
  by_cases b : c = kP384
  · subst b; have : (kP256 == kP384) = false := by decide
    simp [curveWidth, this]
  by_cases d : c = kP521
  · subst d; have : (kP256 == kP521) = false := by decide
    have : (kP384 == kP521) = false := by decide
    simp [curveWidth, *]
  have a' : (kP256 == c) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => a h.symm
  have b' : (kP384 == c) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => b h.symm
  have d' : (kP521 == c) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => d h.symm
  simp [a, b, d, a', b', d', curveWidth]

/-! ## The end of a value inside another -/

/-- The end of a value at depth `d > 0`: `Frame::finish`, then
`Get::finish_close`. -/
theorem step_end_child (g : keys.Get) (t : fictionet_proto_asn1.asn1.Tag) (sp : Span)
    (d d1 : Usize) (hd : g.depth = d1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd0 : d.val ≠ 0) (fr : keys.Frame) (hfr : g.frames.val[d.val]? = some fr)
    (r : core.result.Result Unit keys.Error) (hfin : keys.Frame.finish fr = ok r)
    (r2 : core.result.Result keys.Frame keys.Error) (g2 : keys.Get)
    (hfc : r = .Ok () → keys.Get.finish_close { g with depth := d } sp d fr = ok (r2, g2)) :
    step (.Ok (), g) (.More (.End t sp d), none) =
      ok (match r with
        | .Err e => (.Err e, { g with depth := d })
        | .Ok () => match r2 with
          | .Ok v => (.Ok (), { g2 with frames := g2.frames.set d v, done := false })
          | .Err e => (.Err e, g2)) := by
  have hl : d.val < g.frames.val.length := by rw [frames_len]; omega
  have hfr' : g.frames.val[d.val]'hl = fr := by
    rw [List.getElem?_eq_getElem hl] at hfr; exact Option.some.inj hfr
  have hd0' : d ≠ 0#usize := fun h => hd0 (by rw [h]; rfl)
  cases r with
  | Err e =>
    simp [step, keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
      keys.Get.close, hd, csub1 d1 d hd1, lift, core.option.Option.ok_or, Library.result_branch_ok,
      core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin,
      Library.result_branch_err, Library.result_residual_same]
  | Ok u =>
    have hfc' := hfc rfl
    have hl2 : ∀ (g' : keys.Get), g'.frames.val.length = 33 := fun g' => frames_len _
    cases r2 with
    | Ok v =>
      simp [step, keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
        keys.Get.close, hd, csub1 d1 d hd1, lift, core.option.Option.ok_or, Library.result_branch_ok,
        core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin, hd0', hfc',
        Std.Array.to_slice_mut, core.slice.Slice.get_mut, hl2, frames_back,
        List.getElem?_eq_getElem (show d.val < g2.frames.val.length by rw [hl2]; omega)]
    | Err e =>
      simp [step, keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
        keys.Get.close, hd, csub1 d1 d hd1, lift, core.option.Option.ok_or, Library.result_branch_ok,
        core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl, hfr', hfin, hd0', hfc',
        Library.result_branch_err, Library.result_residual_same]

theorem rsa_read (x : keys.RsaPublic) : ∃ b, keys.RsaPublic.read x = ok b := by
  unfold keys.RsaPublic.read; split <;> simp

/-- The common part of `Get::finish_close` for a value inside another:
the parent frame and the slot of its fields. -/
theorem fc_plain (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10)
    (hk : fr.kind = .Null ∨ fr.kind = .Integer ∨ (fr.kind = .Octets ∧ parent.kind ≠ .EcPrivateKey) ∨
      fr.kind = .OtherPrimeInfo ∨ fr.kind = .OtherPrimeInfos) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  rcases hk with h | h | ⟨h, hne⟩ | h | h
  all_goals first
    | (simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
        core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, h, frames_back,
        array_back, kind_eq_ec, hne]; done)
    | (simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
        core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, h, frames_back,
        array_back]; done)

/-- The end of a version: the parent records it. -/
theorem fc_version (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Version) (hpk : parent.kind ≠ .EcPrivateKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, version := fr.first } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk]

/-- The end of an AlgorithmIdentifier's algorithm: the parent records its code. -/
theorem fc_alg_oid (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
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
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, hs, hx]

/-- The end of an AlgorithmIdentifier's parameters that are an identifier:
the parent records the curve's width. -/
theorem fc_param_oid (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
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
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  have h10 : (1#usize : Usize) ≠ 0#usize := by decide
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, hs, hx, h10]

/-- The end of a OneAsymmetricKey's AlgorithmIdentifier: the key records
the algorithm and the curve's width. -/
theorem fc_algid (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .AlgorithmIdentifier) (hpk : parent.kind = .PrivateKeyInfo) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, algorithm := fr.algorithm, curve_len := fr.curve_len } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk]

/-- The end of a OneAsymmetricKey's publicKey, for an algorithm other than
rsaEncryption: `public_key_check`. -/
theorem fc_public (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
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
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  have hrsa' : parent.algorithm ≠ keys.alg.RSA := by rw [alg_RSA]; exact hrsa
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, hx, hrsa'] <;>
    split <;> simp

/-! ## Headers and whole primitive values -/

theorem ne_tag' (a b : fictionet_proto_asn1.asn1.Tag) :
    keys.Frame.finish_tag.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once b a =
      ok (decide (a ≠ b)) := by
  simp [keys.Frame.finish_tag.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, tag_eq]

/-- `Frame::finish_tag`: the tag must be the kind's, then the next slot. -/
theorem finish_tag_eq (f : keys.Frame) (tag : fictionet_proto_asn1.asn1.Tag) (kind : keys.Kind)
    (slot slot1 : Usize) (hs : slot1.val = slot.val + 1) :
    keys.Frame.finish_tag f tag kind slot =
      ok (if kindTag kind = some tag ∨ kindTag kind = none then (.Ok (kind, slot), { f with next := slot1 })
        else (.Err .Shape, f)) := by
  cases hk : kindTag kind with
  | none =>
    simp [keys.Frame.finish_tag, kind_tag, hk, core.option.Option.is_some_and, lift,
      cadd1 slot slot1 hs, core.option.Option.ok_or, Library.result_branch_ok]
  | some t =>
    by_cases ht : t = tag
    · subst ht
      simp [keys.Frame.finish_tag, kind_tag, hk, core.option.Option.is_some_and, ne_tag', lift,
        cadd1 slot slot1 hs, core.option.Option.ok_or, Library.result_branch_ok]
    · simp [keys.Frame.finish_tag, kind_tag, hk, core.option.Option.is_some_and, ne_tag', ht,
        Ne.symm ht]

/-- A whole primitive value at depth `d`, before its end: the header, then
its contents `c`. -/
theorem run_prim_open (g : keys.Get) (h : Hdr) (sp : Span) (c : List U8) (p d d1 : Usize)
    (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (parent : keys.Frame)
    (hpar : g.frames.val[p.val]? = some parent) (kind : keys.Kind) (slot : Usize)
    (parent' : keys.Frame) (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (kind, slot), parent'))
    (hk : kind ≠ .ImplicitBits) (hl : c.length ≤ Usize.max) :
    ∃ f, ReadFrom (fresh kind slot) c f ∧
      ((.More (.Header h sp d), none) :: contentsEvents sp c).foldlM step (.Ok (), g) =
        ok (.Ok (), { g with frames := (g.frames.set p parent').set d f, depth := d1 }) := by
  have he := event_child g h sp p d d1 hd hp hd1 (by omega) parent hpar kind slot parent' hadv hk
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set p parent').set d (fresh kind slot), depth := d1, done := false } :=
    ⟨_, rfl⟩
  have hs1 : step (.Ok (), g) (.More (.Header h sp d), none) = ok (.Ok (), g1) := by
    simp [step, he, hg1]
  have hf1 : g1.frames.val[d.val]? = some (fresh kind slot) := by
    simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]; omega
  obtain ⟨f, hrf, hrun⟩ := run_contents sp d d1 hd1 hlt (fresh kind slot) (empty_fresh' _ _)
    (Or.inl (by simpa [fresh] using hk)) c [] g1 (fresh kind slot) (by rw [hg1]) (by rw [hg1]) hf1
    (readFrom_nil _ (empty_fresh' _ _)) (by simpa using hl)
  refine ⟨f, by simpa using hrf, ?_⟩
  rw [List.foldlM_cons, hs1, bind_tc_ok, hrun, hg1]
  congr 3
  · rw [Std.Array.eq_iff]; simp [Std.Array.set_val_eq]
  · rw [hdone]

/-- A OneAsymmetricKey publicKey before its end. -/
theorem run_public_open (g : keys.Get) (h : Hdr) (sp : Span) (c : List U8) (p d d1 : Usize)
    (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (parent : keys.Frame)
    (hpar : g.frames.val[p.val]? = some parent) (slot : Usize)
    (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (.ImplicitBits, slot), parent'))
    (halg : parent'.algorithm ≠ 1#u8) (hl : c.length ≤ Usize.max) :
    ∃ f, ReadFrom { fresh .ImplicitBits slot with algorithm := parent'.algorithm } c f ∧
      ((.More (.Header h sp d), none) :: contentsEvents sp c).foldlM step (.Ok (), g) =
        ok (.Ok (), { g with frames := (g.frames.set p parent').set d f, depth := d1 }) := by
  have he := event_public g h sp p d d1 hd hp hd1 (by omega) parent hpar slot parent' hadv
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set p parent').set d { fresh .ImplicitBits slot with algorithm := parent'.algorithm }, depth := d1, done := false } :=
    ⟨_, rfl⟩
  have hs1 : step (.Ok (), g) (.More (.Header h sp d), none) = ok (.Ok (), g1) := by
    simp [step, he, hg1]
  have hf1 : g1.frames.val[d.val]? = some { fresh .ImplicitBits slot with algorithm := parent'.algorithm } := by
    simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]; omega
  obtain ⟨f, hrf, hrun⟩ := run_contents sp d d1 hd1 hlt _ (empty_fresh _ _ _)
    (Or.inr halg) c [] g1 _ (by rw [hg1]) (by rw [hg1]) hf1
    (readFrom_nil _ (empty_fresh _ _ _)) (by simpa using hl)
  refine ⟨f, by simpa using hrf, ?_⟩
  rw [List.foldlM_cons, hs1, bind_tc_ok, hrun, hg1]
  congr 3
  · rw [Std.Array.eq_iff]; simp [Std.Array.set_val_eq]
  · rw [hdone]

/-- A whole primitive value at depth `d > 0`: header, contents, end. -/
theorem run_prim (g : keys.Get) (h : Hdr) (sp : Span) (c : List U8) (p d d1 : Usize)
    (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (parent : keys.Frame)
    (hpar : g.frames.val[p.val]? = some parent) (kind : keys.Kind) (slot : Usize)
    (parent' : keys.Frame) (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (kind, slot), parent'))
    (hk : kind ≠ .ImplicitBits) (hl : c.length ≤ Usize.max) :
    ∃ f, ReadFrom (fresh kind slot) c f ∧ ∀ (r : core.result.Result Unit keys.Error)
      (r2 : core.result.Result keys.Frame keys.Error) (g2 : keys.Get),
      keys.Frame.finish f = ok r →
      (r = .Ok () → keys.Get.finish_close
        { g with frames := (g.frames.set p parent').set d f, depth := d } sp d f = ok (r2, g2)) →
      ((((.More (.Header h sp d), none) :: contentsEvents sp c : List Ev)) ++ [((.More (.End h.tag sp d), none) : Ev)]).foldlM
          step (.Ok (), g) =
        ok (match r with
          | .Err e => (.Err e, { g with frames := (g.frames.set p parent').set d f, depth := d })
          | .Ok () => match r2 with
            | .Ok v => (.Ok (), { g2 with frames := g2.frames.set d v, done := false })
            | .Err e => (.Err e, g2)) := by
  obtain ⟨f, hrf, hrun⟩ := run_prim_open g h sp c p d d1 hp hd1 hlt hd hdone parent hpar kind slot
    parent' hadv hk hl
  refine ⟨f, hrf, fun r r2 g2 hfin hfc => ?_⟩
  have hf : ({ g with frames := (g.frames.set p parent').set d f, depth := d1 } : keys.Get).frames.val[d.val]? =
      some f := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]; omega
  have he := step_end_child { g with frames := (g.frames.set p parent').set d f, depth := d1 } h.tag sp
    d d1 rfl hd1 hlt (by omega) f hf r hfin r2 g2 hfc
  rw [List.foldlM_append, hrun, bind_tc_ok]
  simp only [List.foldlM_cons, List.foldlM_nil]
  rw [he]
  rcases r with _ | e <;> rcases r2 with v | e2 <;> simp only [bind_tc_ok, pure_tc_eq] <;> rfl

/-- A whole OneAsymmetricKey publicKey: header, contents, end. -/
theorem run_public (g : keys.Get) (h : Hdr) (sp : Span) (c : List U8) (p d d1 : Usize)
    (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (parent : keys.Frame)
    (hpar : g.frames.val[p.val]? = some parent) (slot : Usize)
    (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (.ImplicitBits, slot), parent'))
    (halg : parent'.algorithm ≠ 1#u8) (hl : c.length ≤ Usize.max) :
    ∃ f, ReadFrom { fresh .ImplicitBits slot with algorithm := parent'.algorithm } c f ∧
      ∀ (r : core.result.Result Unit keys.Error)
      (r2 : core.result.Result keys.Frame keys.Error) (g2 : keys.Get),
      keys.Frame.finish f = ok r →
      (r = .Ok () → keys.Get.finish_close
        { g with frames := (g.frames.set p parent').set d f, depth := d } sp d f = ok (r2, g2)) →
      ((((.More (.Header h sp d), none) :: contentsEvents sp c : List Ev)) ++ [((.More (.End h.tag sp d), none) : Ev)]).foldlM
          step (.Ok (), g) =
        ok (match r with
          | .Err e => (.Err e, { g with frames := (g.frames.set p parent').set d f, depth := d })
          | .Ok () => match r2 with
            | .Ok v => (.Ok (), { g2 with frames := g2.frames.set d v, done := false })
            | .Err e => (.Err e, g2)) := by
  obtain ⟨f, hrf, hrun⟩ := run_public_open g h sp c p d d1 hp hd1 hlt hd hdone parent hpar slot
    parent' hadv halg hl
  refine ⟨f, hrf, fun r r2 g2 hfin hfc => ?_⟩
  have hf : ({ g with frames := (g.frames.set p parent').set d f, depth := d1 } : keys.Get).frames.val[d.val]? =
      some f := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]; omega
  have he := step_end_child { g with frames := (g.frames.set p parent').set d f, depth := d1 } h.tag sp
    d d1 rfl hd1 hlt (by omega) f hf r hfin r2 g2 hfc
  rw [List.foldlM_append, hrun, bind_tc_ok]
  simp only [List.foldlM_cons, List.foldlM_nil]
  rw [he]
  rcases r with _ | e <;> rcases r2 with v | e2 <;> simp only [bind_tc_ok, pure_tc_eq] <;> rfl

/-! ## `Frame::advance_tag` in a OneAsymmetricKey -/

theorem adv_pki0 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .PrivateKeyInfo)
    (hn : f.next = 0#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Version 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pki1 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .PrivateKeyInfo)
    (hn : f.next = 1#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .AlgorithmIdentifier 1#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pki2 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .PrivateKeyInfo)
    (hn : f.next = 2#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Octets 2#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pki3 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .PrivateKeyInfo)
    (hn : f.next = 3#usize) (ht : t ≠ ctx 0#u32 true) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .ImplicitBits 4#usize := by
  simp [keys.Frame.advance_tag, hk, hn, tag_context, tag_constructed, tag_eq, ht]

theorem adv_alg0 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .AlgorithmIdentifier) (hn : f.next = 0#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Oid 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_alg1 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .AlgorithmIdentifier) (hn : f.next = 1#usize) :
    keys.Frame.advance_tag f t =
      keys.Frame.finish_tag f t (if f.algorithm = 1#u8 then .Null else .Oid) 1#usize := by
  by_cases ha : f.algorithm = 1#u8 <;> simp [keys.Frame.advance_tag, hk, hn, alg_RSA, ha]

/-! ## `Frame::finish` on the values of a OneAsymmetricKey -/

theorem finish_version (f : keys.Frame) (hk : f.kind = .Version) :
    keys.Frame.finish f =
      ok (if f.length.val = 1 ∧ f.first.val ≤ 1 then .Ok () else .Err .Version) := by
  by_cases h1 : f.length.val = 1
  · have : f.length = 1#usize := UScalar.eq_of_val_eq (by simpa using h1)
    by_cases h2 : f.first.val ≤ 1
    · have : ¬ (f.first > 1#u8) := by intro h; have : f.first.val > 1 := h; omega
      simp [keys.Frame.finish, hk, usize_bne, h1, h2, this]
    · have : f.first > 1#u8 := by show f.first.val > 1; omega
      simp [keys.Frame.finish, hk, usize_bne, h1, h2, this]
  · simp [keys.Frame.finish, hk, usize_bne, h1]

theorem finish_simple (f : keys.Frame) (hk : f.kind = .Octets ∨ f.kind = .Oid ∨ f.kind = .Null) :
    keys.Frame.finish f = ok (.Ok ()) := by
  rcases hk with h | h | h <;> simp [keys.Frame.finish, h]

theorem finish_algid (f : keys.Frame) (hk : f.kind = .AlgorithmIdentifier) :
    keys.Frame.finish f = ok (if f.algorithm.val ≠ 0 ∧ f.next.val =
        (if f.algorithm.val = 1 ∨ f.algorithm.val = 2 then 2 else 1) then .Ok () else .Err .Algorithm) := by
  have hc : ∀ a : U8, keys.algorithm_components a =
      ok (if a.val = 1 ∨ a.val = 2 then 2#usize else 1#usize) := by
    intro a
    by_cases h1 : a = 1#u8
    · subst h1; unfold keys.algorithm_components; match_lit
    by_cases h2 : a = 2#u8
    · subst h2; unfold keys.algorithm_components; match_lit
    have h1' : a.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
    have h2' : a.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq (by simpa using h))
    unfold keys.algorithm_components
    split
    · exact absurd rfl h1
    · exact absurd rfl h2
    · simp [h1', h2']
  have h0 : (f.algorithm = 0#u8) ↔ f.algorithm.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  by_cases ha : f.algorithm.val = 0
  · simp [keys.Frame.finish, hk, h0.mpr ha, ha]
  · have : f.algorithm ≠ 0#u8 := fun h => ha (h0.mp h)
    by_cases hb : f.algorithm.val = 1 ∨ f.algorithm.val = 2
    · simp [keys.Frame.finish, hk, this, ha, hc, hb, usize_bne]; split <;> rfl
    · simp [keys.Frame.finish, hk, this, ha, hc, hb, usize_bne]; split <;> rfl

theorem finish_pki (f : keys.Frame) (hk : f.kind = .PrivateKeyInfo) :
    keys.Frame.finish f = ok (if f.next.val < 3 then .Err .Shape
      else if f.version.val = 0 ∧ f.next.val = 5 then .Err .Version else .Ok ()) := by
  by_cases h3 : f.next.val < 3
  · have : f.next < 3#usize := by show f.next.val < (3#usize).val; simpa using h3
    simp [keys.Frame.finish, hk, this, h3]
  · have : ¬ f.next < 3#usize := by intro h; have : f.next.val < 3 := h; omega
    have hv : (f.version = 0#u8) ↔ f.version.val = 0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
    have hn : (f.next = 5#usize) ↔ f.next.val = 5 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
    simp [keys.Frame.finish, hk, this, h3, hv, hn]; split <;> rfl

theorem finish_implicit (f : keys.Frame) (hk : f.kind = .ImplicitBits) :
    keys.Frame.finish f = ok (if f.length.val < 2 ∨ f.first.val ≠ 0 then .Err .Bits else .Ok ()) := by
  by_cases h2 : f.length.val < 2
  · have : f.length < 2#usize := by show f.length.val < (2#usize).val; simpa using h2
    simp [keys.Frame.finish, hk, this, h2]
  · have : ¬ f.length < 2#usize := by intro h; have : f.length.val < 2 := h; omega
    have h0 : (f.first = 0#u8) ↔ f.first.val = 0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
    by_cases hf : f.first.val = 0
    · simp [keys.Frame.finish, hk, this, h2, h0.mpr hf, hf]
    · have : f.first ≠ 0#u8 := fun h => hf (h0.mp h)
      simp [keys.Frame.finish, hk, this, h2, hf]

/-! ## The components of a OneAsymmetricKey -/

/-- The parser between the components of a OneAsymmetricKey whose frame is `parent`. -/
structure At (g : keys.Get) (parent : keys.Frame) : Prop where
  depth : g.depth = 1#usize
  done : g.done = false
  frame : g.frames.val[0]? = some parent

/-- The events of a primitive value at depth `d` with contents `c`. -/
def primEvents (h : Hdr) (sp : Span) (d : Usize) (c : List UInt8) : List Ev :=
  (((.More (.Header h sp d), none) :: contentsEvents sp (c.map octet) : List Ev)) ++
    [((.More (.End h.tag sp d), none) : Ev)]

theorem at_after (g : keys.Get) (parent parent' f f' : keys.Frame)
    (_hat : At g parent) (upd : keys.Frame → keys.Frame) :
    At { { { g with frames := (g.frames.set 0#usize parent').set 1#usize f, depth := 1#usize } with
            frames := ((g.frames.set 0#usize parent').set 1#usize f).set 0#usize (upd parent') } with
          frames := (((g.frames.set 0#usize parent').set 1#usize f).set 0#usize (upd parent')).set 1#usize f',
          done := false } (upd parent') :=
  ⟨rfl, rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩

theorem uint_contents {vc : List UInt8} {v : Int} (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v) :
    Asn1Spec.IntegerContentOk vc ∧ Asn1Spec.twosComplement vc = v := by
  obtain ⟨b, he, hok, htw⟩ := hv
  cases he
  exact ⟨hok, htw⟩

/-- RFC 5958 Section 2: the version of a OneAsymmetricKey, `INTEGER { v1(0), v2(1) }`. -/
theorem run_version (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 0#usize) (h : Hdr) (ht : h.tag = univ 2#u32)
    (sp : Span) (vc : List UInt8) (v : Int) (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (hl : vc.length ≤ Usize.max) :
    ∃ r g', (primEvents h sp 1#usize vc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ (v = 0 ∨ v = 1)) ∧
      (r = .Ok () → ∃ fs ver, (ver.val : Int) = v ∧
        At g' { parent with next := 1#usize, version := ver, fields := fs }) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Version, 0#usize), { parent with next := 1#usize }) := by
    rw [adv_pki0 _ _ hk hn, finish_tag_eq _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (vc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Version 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Version := hrf.kind
  have hlen : f.length.val = vc.length := by rw [hrf.length]; simp
  have hfirst : f.first = (vc.map octet).headD 0#u8 := hrf.first
  have hfin := finish_version f hfk
  have hcond : (f.length.val = 1 ∧ f.first.val ≤ 1) ↔ (v = 0 ∨ v = 1) := by
    rw [← htw, version_contents hok, hlen]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [hfirst] at h2
      simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val] at h2
      exact ⟨a, rfl, h2⟩
    · rintro ⟨a, rfl, ha⟩
      refine ⟨rfl, ?_⟩
      rw [hfirst]
      simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val]
      exact ha
  by_cases hc : f.length.val = 1 ∧ f.first.val ≤ 1
  · rw [if_pos hc] at hfin
    have hpar : ({ g with frames := (g.frames.set 0#usize { parent with next := 1#usize }).set 1#usize f, depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 1#usize } := by
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs, hfc⟩ := fc_version _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
      (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    refine ⟨.Ok (), _, hrun', ⟨fun _ => hcond.mp hc, fun _ => rfl⟩, fun _ => ⟨fs, f.first, ?_, ?_⟩⟩
    · obtain ⟨a, he, ha⟩ := (version_contents hok).mp (by rw [htw]; exact hcond.mp hc)
      subst he
      rw [← htw, hfirst]
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton]
      rw [octet_val]
      split <;> omega
    · exact at_after g parent _ f f hat (fun q => { q with fields := fs, version := f.first })
  · rw [if_neg hc] at hfin
    have hrun' := hrun (.Err .Version) (.Ok f) g hfin (fun h => absurd h (by simp))
    refine ⟨.Err .Version, _, hrun', ⟨fun h => absurd h (by simp), fun h => absurd (hcond.mpr h) hc⟩,
      fun h => absurd h (by simp)⟩

/-- The privateKey OCTET STRING of a OneAsymmetricKey: read, not decoded. -/
theorem run_privkey (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 2#usize) (h : Hdr) (ht : h.tag = univ 4#u32)
    (sp : Span) (pk : List UInt8) (hl : pk.length ≤ Usize.max) :
    ∃ g' fs, (primEvents h sp 1#usize pk).foldlM step (.Ok (), g) = ok (.Ok (), g') ∧
      At g' { parent with next := 3#usize, fields := fs } := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Octets, 2#usize), { parent with next := 3#usize }) := by
    rw [adv_pki2 _ _ hk hn, finish_tag_eq _ _ _ _ 3#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pk.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Octets 2#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Octets := hrf.kind
  have hpar : ({ g with frames := (g.frames.set 0#usize { parent with next := 3#usize }).set 1#usize f, depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 3#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_plain _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) (Or.inr (Or.inr (Or.inl ⟨hfk, by simp [hk]⟩)))
  have hrun' := hrun (.Ok ()) _ _ (finish_simple f (Or.inl hfk)) (fun _ => hfc)
  exact ⟨_, fs, hrun', at_after g parent _ f f hat (fun q => { q with fields := fs })⟩


theorem curve_key_length_le (a : U8) : ∃ kl : Usize, keys.curve_key_length a = ok kl ∧ kl.val ≤ 57 := by
  by_cases h3 : a = 3#u8
  · subst h3; exact ⟨_, curve_key_length_3, by simp⟩
  by_cases h4 : a = 4#u8
  · subst h4; exact ⟨_, curve_key_length_4, by simp⟩
  by_cases h5 : a = 5#u8
  · subst h5; exact ⟨_, curve_key_length_5, by simp⟩
  by_cases h6 : a = 6#u8
  · subst h6; exact ⟨_, curve_key_length_6, by simp⟩
  refine ⟨0#usize, ?_, by simp⟩
  unfold keys.curve_key_length
  split
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl h6
  · rfl

theorem public_key_check_ok (a : U8) (w len : Usize) (x : U8) (hw : w.val ≤ 1000) :
    ∃ y, keys.public_key_check a w len x = ok y := by
  unfold keys.public_key_check
  split
  · obtain ⟨r, hr, -⟩ := point_length_spec w x hw
    rw [hr]
    cases r <;> simp
    split <;> simp
  · obtain ⟨kl, hkl, hle⟩ := curve_key_length_le a
    obtain ⟨z, hz, -⟩ := Library.ok_of_spec
      (Usize.add_spec (x := kl) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
    rw [hkl]
    simp only [bind_ok]
    split
    · simp
    · rw [hz]; simp only [bind_ok]; split <;> simp

/-- The publicKey `[1] IMPLICIT BIT STRING` of a OneAsymmetricKey whose
algorithm is not rsaEncryption: the BIT STRING check, then `public_key_check`. -/
theorem run_public_pki (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 3#usize) (halg : parent.algorithm ≠ 1#u8)
    (hw : parent.curve_len.val ≤ 1000) (h : Hdr) (ht : h.tag = ctx 1#u32 false) (sp : Span) (bc : List UInt8) (hl : bc.length ≤ Usize.max) :
    ∃ f r g', ReadFrom { fresh .ImplicitBits 4#usize with algorithm := parent.algorithm } (bc.map octet) f ∧
      (primEvents h sp 1#usize bc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ (keys.Frame.finish f = ok (.Ok ()) ∧
        keys.public_key_check parent.algorithm parent.curve_len f.length f.second = ok (.Ok ()))) ∧
      (r = .Ok () → ∃ fs, At g' { parent with next := 5#usize, fields := fs }) := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.ImplicitBits, 4#usize), { parent with next := 5#usize }) := by
    rw [adv_pki3 _ _ hk hn (by rw [ht]; decide), finish_tag_eq _ _ _ _ 5#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_public g h sp (bc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame 4#usize _ hadv halg (by simpa using hl)
  have hfk : f.kind = .ImplicitBits := hrf.kind
  have hpar : ({ g with frames := (g.frames.set 0#usize { parent with next := 5#usize }).set 1#usize f, depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 5#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  have hfin := finish_implicit f hfk
  obtain ⟨x, hx⟩ := public_key_check_ok parent.algorithm parent.curve_len f.length f.second hw
  have hpar5 : ({ parent with next := 5#usize } : keys.Frame).algorithm ≠ 1#u8 := halg
  obtain ⟨fs, hfc⟩ := fc_public _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk]) hpar5 x hx
  by_cases hb : f.length.val < 2 ∨ f.first.val ≠ 0
  · rw [if_pos hb] at hfin
    have hrun' := hrun (.Err .Bits) (.Ok f) g hfin (fun h => absurd h (by simp))
    exact ⟨f, _, _, hrf, hrun', ⟨fun h => absurd h (by simp), fun ⟨h, _⟩ => by rw [hfin] at h; simp at h⟩,
      fun h => absurd h (by simp)⟩
  · rw [if_neg hb] at hfin
    cases x with
    | Ok u =>
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨f, _, _, hrf, hrun', ⟨fun _ => ⟨hfin, hx⟩, fun _ => rfl⟩,
        fun _ => ⟨fs, at_after g parent _ f f hat (fun q => { q with fields := fs })⟩⟩
    | Err e =>
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨f, _, _, hrf, hrun', ⟨fun h => absurd h (by simp), fun ⟨_, h⟩ => by rw [hx] at h; simp at h⟩,
        fun h => absurd h (by simp)⟩

/-! ## Public keys against RFC 5480 Section 2.2 and RFC 8410 Section 7 -/

/-- The frame of a publicKey with its algorithm cleared is a fresh frame's. -/
theorem read_public {A : U8} {c : List U8} {f : keys.Frame}
    (h : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := A } c f) :
    Read .ImplicitBits 4#usize c { f with algorithm := 0#u8 } :=
  ⟨h.kind, h.slot, h.result, h.fields, h.next, h.version, rfl, h.curve_len, h.key_len,
    h.length, h.first, h.second, h.nonzero, h.oid⟩

theorem finish_clear (f : keys.Frame) (hk : f.kind = .ImplicitBits) :
    keys.Frame.finish { f with algorithm := 0#u8 } = keys.Frame.finish f := by
  rw [finish_implicit f hk, finish_implicit { f with algorithm := 0#u8 } hk]

/-- RFC 5480 Section 2.2: an id-ecPublicKey publicKey on a named curve. -/
theorem public_ec (A : U8) (bc : List UInt8) (bits : List Bool) (f : keys.Frame)
    (hrf : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := A } (bc.map octet) f)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits)
    (c : Keys.Curve) (w : Usize) (hw : w.val = c.fieldBytes) :
    (keys.Frame.finish f = ok (.Ok ()) ∧ keys.public_key_check 2#u8 w f.length f.second = ok (.Ok ())) ↔
      ∀ e, ¬ Keys.EcPublicMust (some c) bits e := by
  have hfb : c.fieldBytes ≤ 66 := by cases c <;> decide
  have hr := read_public hrf
  rw [public_key_check_ec _ _ _ (by omega), ← finish_clear f hrf.kind]
  cases hb with
  | prim hc => exact point_core (Or.inr rfl) hr hc c w hw

/-- The algorithm code of each RFC 8410 algorithm. -/
def curveCode : Keys.CurveAlg → U8
  | .ed25519 => 3#u8
  | .x25519 => 4#u8
  | .x448 => 5#u8
  | .ed448 => 6#u8

theorem public_key_check_curve (a : Keys.CurveAlg) (w len : Usize) (x : U8) :
    keys.public_key_check (curveCode a) w len x = ok (.Ok ()) ↔ len.val = a.publicKeyLength + 1 := by
  obtain ⟨kl, hkl, hkv⟩ : ∃ kl : Usize, keys.curve_key_length (curveCode a) = ok kl ∧
      kl.val = a.publicKeyLength := by
    cases a
    · exact ⟨_, curve_key_length_4, rfl⟩
    · exact ⟨_, curve_key_length_5, rfl⟩
    · exact ⟨_, curve_key_length_3, rfl⟩
    · exact ⟨_, curve_key_length_6, rfl⟩
  have hpl : a.publicKeyLength ≤ 57 := by cases a <;> decide
  have hne : curveCode a ≠ keys.alg.EC := by rw [alg_EC]; cases a <;> decide
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := kl) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
  have hzv' : z.val = a.publicKeyLength + 1 := by scalar_tac
  have hk0 : kl ≠ 0#usize := by
    intro h; have := congrArg UScalar.val h; simp at this; cases a <;> simp [Keys.CurveAlg.publicKeyLength] at hkv <;> omega
  simp only [keys.public_key_check, hne, ↓reduceIte, hkl, bind_ok, hk0, hz]
  by_cases h : len.val = a.publicKeyLength + 1
  · have : len = z := UScalar.eq_of_val_eq (by omega)
    simp [this, hzv']
  · have : len ≠ z := fun he => h (by rw [he]; exact hzv')
    simp [this, h]

/-- RFC 8410 Section 7: the publicKey of an X25519, X448, Ed25519 or Ed448 key. -/
theorem public_curve (a : Keys.CurveAlg) (bc : List UInt8) (bits : List Bool) (f : keys.Frame) (w : Usize)
    (hrf : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := curveCode a } (bc.map octet) f)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits) :
    (keys.Frame.finish f = ok (.Ok ()) ∧ keys.public_key_check (curveCode a) w f.length f.second = ok (.Ok ())) ↔
      ∀ e, ¬ Keys.CurvePublicMust a bits e := by
  have hr := read_public hrf
  rw [public_key_check_curve, ← finish_clear f hrf.kind]
  have hmust : (∀ e, ¬ Keys.CurvePublicMust a bits e) ↔ bits.length = 8 * a.publicKeyLength := by
    constructor
    · intro h
      have := h .publicKeyFormat
      simp only [Keys.CurvePublicMust, ne_eq, not_not] at this
      exact this
    · intro h e
      cases e <;> simp [Keys.CurvePublicMust, h]
  rw [hmust]
  have hlenf : f.length = ({ f with algorithm := 0#u8 } : keys.Frame).length := rfl
  rw [hlenf]
  generalize ({ f with algorithm := 0#u8 } : keys.Frame) = f0 at hr ⊢
  cases hb with
  | prim hc =>
  obtain ⟨u, rest, rfl, hu7, hu0, -, hbits, -⟩ := hc
  have hlen : f0.length.val = rest.length + 1 := by simpa using hr.length
  rw [bits_fin (Or.inr rfl) hr, hlen, hbits, List.length_take, octetBits_length]
  have := u.toNat_lt
  have hpl : 0 < a.publicKeyLength := by cases a <;> decide
  by_cases hr0 : rest = []
  · subst hr0
    simp
    omega
  · have hrl : rest.length ≥ 1 := by
      cases rest with
      | nil => exact absurd rfl hr0
      | cons _ _ => simp
    by_cases hu : u.toNat = 0
    · simp only [hr0, hu, ne_eq, not_true_eq_false, or_self, ↓reduceIte, true_and]
      omega
    · simp only [hr0, hu, ne_eq, not_false_eq_true, or_true, ↓reduceIte, Result.ok.injEq,
        reduceCtorEq, false_and, false_iff]
      generalize rest.length = R at hrl ⊢
      generalize u.toNat = U at hu hu7 ⊢
      rw [Nat.min_def]
      split <;> omega

/-! ## The AlgorithmIdentifier of a OneAsymmetricKey -/

/-- A header that `Frame::advance_tag` refuses ends the parse. -/
theorem step_child_err (g : keys.Get) (h : Hdr) (sp : Span) (p d : Usize)
    (hd : g.depth = d) (hp : d.val = p.val + 1) (hlt : d.val < 33)
    (parent : keys.Frame) (hpar : g.frames.val[p.val]? = some parent) (e : keys.Error) (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Err e, parent')) :
    ∃ g', step (.Ok (), g) (.More (.Header h sp d), none) = ok (.Err e, g') := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  simp [step, keys.Get.event, fictionet_codec.parse.Fed.is_last, fictionet_codec.parse.Fed.found,
    hd, csub1 d p hp, hpar, hadv, lift, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hpl,
    Library.result_branch_err, Library.result_residual_same]

/-- The parser inside the AlgorithmIdentifier of a OneAsymmetricKey: the
key's frame `P`, the AlgorithmIdentifier's frame `A`. -/
structure AtAlg (g : keys.Get) (P A : keys.Frame) : Prop where
  depth : g.depth = 2#usize
  done : g.done = false
  key : g.frames.val[0]? = some P
  alg : g.frames.val[1]? = some A

theorem run_alg_header (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 1#usize) (h : Hdr)
    (ht : h.tag = univ 16#u32 true) (sp : Span) :
    ∃ g', step (.Ok (), g) (.More (.Header h sp 1#usize), none) = ok (.Ok (), g') ∧
      AtAlg g' { parent with next := 2#usize } (fresh .AlgorithmIdentifier 1#usize) := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.AlgorithmIdentifier, 1#usize), { parent with next := 2#usize }) := by
    rw [adv_pki1 _ _ hk hn, finish_tag_eq _ _ _ _ 2#usize (by simp)]
    simp [kindTag, ht]
  have he := event_child g h sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) parent
    hat.frame _ _ _ hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g with frames := (g.frames.set 0#usize { parent with next := 2#usize }).set 1#usize (fresh .AlgorithmIdentifier 1#usize), depth := 2#usize, done := false } := ⟨_, rfl⟩
  refine ⟨g1, by simp [step, he, hg1], ⟨by rw [hg1], by rw [hg1], ?_, ?_⟩⟩ <;>
    simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]

theorem at_alg_after (g : keys.Get) (P A A' f f' : keys.Frame) (hat : AtAlg g P A)
    (upd : keys.Frame → keys.Frame) :
    AtAlg { { { g with frames := (g.frames.set 1#usize A').set 2#usize f, depth := 2#usize } with
            frames := ((g.frames.set 1#usize A').set 2#usize f).set 1#usize (upd A') } with
          frames := (((g.frames.set 1#usize A').set 2#usize f).set 1#usize (upd A')).set 2#usize f',
          done := false } P (upd A') :=
  ⟨rfl, rfl, by
    have hk := hat.key
    rw [List.getElem?_eq_getElem (by rw [frames_len]; omega)] at hk
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    exact Option.some.inj hk, by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩

/-- The algorithm OBJECT IDENTIFIER: `Frame::algorithm_code`. -/
theorem run_alg_oid (g : keys.Get) (P A : keys.Frame) (hat : AtAlg g P A)
    (hk : A.kind = .AlgorithmIdentifier) (hn : A.next = 0#usize) (h : Hdr) (ht : h.tag = univ 6#u32)
    (sp : Span) (oc : List UInt8) (o : Asn1Spec.Oid)
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o) (hl : oc.length ≤ Usize.max) :
    ∃ r g', (primEvents h sp 2#usize oc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (match algCode (Keys.classify o) with
        | .Ok code => r = .Ok () ∧ ∃ fs, AtAlg g' P { A with next := 1#usize, algorithm := code, fields := fs }
        | .Err _ => r ≠ .Ok ()) := by
  have hadv : keys.Frame.advance_tag A h.tag = ok (.Ok (.Oid, 0#usize), { A with next := 1#usize }) := by
    rw [adv_alg0 _ _ hk hn, finish_tag_eq _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (oc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
    (by simp) hat.depth hat.done A hat.alg .Oid 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Oid := hrf.kind
  have hcode : keys.Frame.algorithm_code f = ok (algCode (Keys.classify o)) := by
    rw [algorithm_code_read (read_of _ _ _ _ hrf), algorithm_class ho]
  have hpar : ({ g with frames := (g.frames.set 1#usize { A with next := 1#usize }).set 2#usize f, depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { A with next := 1#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_alg_oid _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk]) (by rw [hrf.slot]; rfl) _ hcode
  have hrun' := hrun (.Ok ()) _ _ (finish_simple f (Or.inr (Or.inl hfk))) (fun _ => hfc)
  cases hc : algCode (Keys.classify o) with
  | Ok code =>
    rw [hc] at hrun'
    exact ⟨_, _, hrun', rfl, fs, at_alg_after g P A _ f f hat (fun q => { q with fields := fs, algorithm := code })⟩
  | Err e =>
    rw [hc] at hrun'
    exact ⟨_, _, hrun', by simp⟩

/-- A primitive value whose header is refused: nothing after it counts. -/
theorem prim_err (g : keys.Get) (h : Hdr) (sp : Span) (d : Usize) (c : List UInt8) (e : keys.Error)
    (g' : keys.Get) (hs : step (.Ok (), g) (.More (.Header h sp d), none) = ok (.Err e, g')) :
    (primEvents h sp d c).foldlM step (.Ok (), g) = ok (.Err e, g') := by
  simp only [primEvents, List.cons_append, List.foldlM_cons, hs, bind_tc_ok, foldlM_err]

/-- The parameters of an AlgorithmIdentifier: NULL for rsaEncryption, a
named curve's identifier for the others, as `Frame::advance_tag` and
`Frame::curve_width` read them. -/
theorem run_alg_param (g : keys.Get) (P A : keys.Frame) (hat : AtAlg g P A)
    (hk : A.kind = .AlgorithmIdentifier) (hn : A.next = 1#usize) (h : Hdr) (sp : Span)
    (pc : List UInt8) (hl : pc.length ≤ Usize.max) :
    ∃ r g', (primEvents h sp 2#usize pc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (if A.algorithm = 1#u8 then
        (if h.tag = univ 5#u32 then r = .Ok () ∧ ∃ fs, AtAlg g' P { A with next := 2#usize, fields := fs }
         else r ≠ .Ok ())
      else
        (if h.tag = univ 6#u32 then
          (match curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
            | .Ok w => r = .Ok () ∧ ∃ fs, AtAlg g' P { A with next := 2#usize, curve_len := w, fields := fs }
            | .Err _ => r ≠ .Ok ())
         else r ≠ .Ok ())) := by
  have hadv := adv_alg1 A h.tag hk hn
  rw [finish_tag_eq _ _ _ _ 2#usize (by simp)] at hadv
  by_cases ha : A.algorithm = 1#u8
  · rw [if_pos ha] at hadv
    simp only [if_pos ha]
    by_cases ht : h.tag = univ 5#u32
    · simp only [if_pos ht]
      rw [if_pos (Or.inl (by rw [ht]; rfl))] at hadv
      obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
        (by simp) hat.depth hat.done A hat.alg .Null 1#usize _ hadv (by decide)
        (by simpa using hl)
      have hfk : f.kind = .Null := hrf.kind
      have hpar : ({ g with frames := (g.frames.set 1#usize { A with next := 2#usize }).set 2#usize f, depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { A with next := 2#usize } := by
        simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
      obtain ⟨fs, hfc⟩ := fc_plain _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
        (by rw [hrf.slot]; simp [fresh]) (Or.inl hfk)
      have hrun' := hrun (.Ok ()) _ _ (finish_simple f (Or.inr (Or.inr hfk))) (fun _ => hfc)
      exact ⟨_, _, hrun', rfl, fs, at_alg_after g P A _ f f hat (fun q => { q with fields := fs })⟩
    · simp only [if_neg ht]
      have hne : ¬ (kindTag .Null = some h.tag ∨ kindTag .Null = none) := by
        simp only [kindTag]; simp; exact fun h' => ht h'.symm
      rw [if_neg hne] at hadv
      obtain ⟨g', hs⟩ := step_child_err g h sp 1#usize 2#usize hat.depth (by simp) (by simp) A hat.alg
        _ _ hadv
      exact ⟨_, _, prim_err g h sp 2#usize pc _ g' hs, by simp⟩
  · rw [if_neg ha] at hadv
    simp only [if_neg ha]
    by_cases ht : h.tag = univ 6#u32
    · simp only [if_pos ht]
      rw [if_pos (Or.inl (by rw [ht]; rfl))] at hadv
      obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
        (by simp) hat.depth hat.done A hat.alg .Oid 1#usize _ hadv (by decide)
        (by simpa using hl)
      have hfk : f.kind = .Oid := hrf.kind
      have hpar : ({ g with frames := (g.frames.set 1#usize { A with next := 2#usize }).set 2#usize f, depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { A with next := 2#usize } := by
        simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
      have hw : keys.Frame.curve_width f = ok (curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)))) := by
        rw [curve_width_read (read_of _ _ _ _ hrf), curve_class]
      obtain ⟨fs, hfc⟩ := fc_param_oid _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
        (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk]) (by rw [hrf.slot]; rfl) _ hw
      have hrun' := hrun (.Ok ()) _ _ (finish_simple f (Or.inr (Or.inl hfk))) (fun _ => hfc)
      cases hc : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
      | Ok w =>
        rw [hc] at hrun'
        exact ⟨_, _, hrun', rfl, fs, at_alg_after g P A _ f f hat (fun q => { q with fields := fs, curve_len := w })⟩
      | Err e =>
        rw [hc] at hrun'
        exact ⟨_, _, hrun', by simp⟩
    · simp only [if_neg ht]
      have hne : ¬ (kindTag .Oid = some h.tag ∨ kindTag .Oid = none) := by
        simp only [kindTag]; simp; exact fun h' => ht h'.symm
      rw [if_neg hne] at hadv
      obtain ⟨g', hs⟩ := step_child_err g h sp 1#usize 2#usize hat.depth (by simp) (by simp) A hat.alg
        _ _ hadv
      exact ⟨_, _, prim_err g h sp 2#usize pc _ g' hs, by simp⟩

/-- The end of the AlgorithmIdentifier: `Frame::finish`, then the key
records the algorithm and the curve. -/
theorem run_alg_end (g : keys.Get) (P A : keys.Frame) (hat : AtAlg g P A)
    (hk : A.kind = .AlgorithmIdentifier) (hP : P.kind = .PrivateKeyInfo) (hslot : A.slot = 1#usize)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    ∃ r g', step (.Ok (), g) (.More (.End t sp 1#usize), none) = ok (r, g') ∧
      (r = .Ok () ↔ (A.algorithm.val ≠ 0 ∧ A.next.val =
        (if A.algorithm.val = 1 ∨ A.algorithm.val = 2 then 2 else 1))) ∧
      (r = .Ok () → ∃ fs, At g' { P with algorithm := A.algorithm, curve_len := A.curve_len, fields := fs }) := by
  have hfin := finish_algid A hk
  obtain ⟨fs, hfc⟩ := fc_algid { g with depth := 1#usize } sp 0#usize 1#usize (by simp) (by simp) P A
    hat.key (by rw [hslot]; simp) hk hP
  by_cases hc : A.algorithm.val ≠ 0 ∧ A.next.val = (if A.algorithm.val = 1 ∨ A.algorithm.val = 2 then 2 else 1)
  · rw [if_pos hc] at hfin
    have he := step_end_child g t sp 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) A hat.alg _ hfin
      _ _ (fun _ => hfc)
    refine ⟨_, _, he, ⟨fun _ => hc, fun _ => rfl⟩, fun _ => ⟨fs, rfl, rfl, ?_⟩⟩
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  · rw [if_neg hc] at hfin
    have he := step_end_child g t sp 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) A hat.alg _ hfin
      (.Ok A) g (fun h => absurd h (by simp))
    exact ⟨_, _, he, ⟨fun h => absurd h (by simp), fun h => absurd h hc⟩, fun h => absurd h (by simp)⟩

/-- What RFC 8017 A.1, RFC 5480 Section 2.1.1 and RFC 8410 Section 3 allow
for the parameters of each algorithm, and what a decoder may refuse
(`Keys.AlgMust`, `Keys.AlgMay`), outside RSASSA-PSS. -/
theorem alg_rules (o : Asn1Spec.Oid) (hpss : Keys.classify o ≠ .rsaPss) (params : Option Asn1Spec.Node) :
    ((∀ e, ¬ Keys.AlgMust .der ⟨o, params⟩ e) ∧ (∀ e, ¬ Keys.AlgMay .der ⟨o, params⟩ e)) ↔
      (match Keys.classify o with
        | .rsa => ∃ p, params = some p ∧ Asn1Spec.NullNode p
        | .ec _ => ∃ c, Keys.curveOfParams params = some c
        | .curve _ => params = none
        | _ => False) := by
  have must : ∀ e, Keys.AlgMust .der ⟨o, params⟩ e → e = .algorithmParameters := by
    intro e h; cases e <;> simp_all [Keys.AlgMust]
  cases hc : Keys.classify o with
  | rsa =>
    constructor
    · rintro ⟨h1, -⟩
      have := h1 .algorithmParameters
      simpa [Keys.AlgMust, hc] using this
    · intro hp
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := must e he; subst this; simp only [Keys.AlgMust, hc] at he; exact he hp
      · cases e <;> simp [Keys.AlgMay, hc] at he
  | rsaPss => exact absurd hc hpss
  | ec x =>
    constructor
    · rintro ⟨h1, h2⟩
      have m := h1 .algorithmParameters
      have y := h2 .unsupportedCurve
      simp only [Keys.AlgMust, hc, not_or, not_exists, not_and, not_not] at m
      simp only [Keys.AlgMay, hc, exists_const, true_and] at y
      obtain ⟨hne, hoid⟩ := m
      obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨o', ho'⟩ : ∃ o', Asn1Spec.OidNode p o' := by
        by_contra hh
        exact hoid p rfl (fun x hx => hh ⟨x, hx⟩)
      by_contra hno
      apply y
      refine ⟨⟨x, rfl⟩, p, o', rfl, ho', fun c hcc => hno ⟨c, ?_⟩⟩
      subst hcc
      exact Keys.curveOfParams_of_oid ho'
    · rintro ⟨c, hcc⟩
      obtain ⟨p, rfl, hp⟩ := Keys.curveOfParams_some hcc
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := must e he; subst this
        simp only [Keys.AlgMust, hc] at he
        rcases he with he | ⟨q, hq, hno⟩
        · simp at he
        · cases hq; exact hno ⟨_, hp⟩
      · cases e <;> simp [Keys.AlgMay, hc] at he
        exact absurd (Keys.otherNamedCurve_none he) (by rw [hcc]; simp)
  | curve a =>
    constructor
    · rintro ⟨h1, -⟩
      have := h1 .algorithmParameters
      simpa [Keys.AlgMust, hc] using this
    · intro hp
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := must e he; subst this; simp only [Keys.AlgMust, hc] at he; exact he hp
      · cases e <;> simp [Keys.AlgMay, hc] at he
  | unknown =>
    simp only [iff_false, not_and, not_forall, not_not]
    intro _
    exact ⟨.unsupportedAlgorithm, by simp [Keys.AlgMay, hc]⟩

/-- The tag of `rfc/asn1` that a translated tag stands for. -/
def specTag (t : fictionet_proto_asn1.asn1.Tag) : Asn1Spec.Tag :=
  ⟨match t.class with
    | .Universal => .universal | .Application => .application
    | .ContextSpecific => .contextSpecific | .Private => .private, t.number.val⟩

theorem spec_tag_univ (t : fictionet_proto_asn1.asn1.Tag) (hc : t.constructed = false) (n : U32) :
    specTag t = Asn1Spec.Tag.univ n.val ↔ t = univ n := by
  obtain ⟨cl, con, num⟩ := t
  simp only at hc
  subst hc
  constructor
  · intro h
    simp only [specTag, Asn1Spec.Tag.univ, Asn1Spec.Tag.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : num = n := UScalar.eq_of_val_eq h2
    subst this
    cases cl <;> simp_all
  · intro h
    cases h
    rfl

theorem alg_code_facts {c : Keys.AlgClass} {code : U8} (h : algCode c = .Ok code) :
    code.val ≠ 0 ∧ (code = 1#u8 ↔ c = .rsa) ∧ ((code.val = 1 ∨ code.val = 2) ↔ (c = .rsa ∨ ∃ x, c = .ec x)) ∧
      (code.val = 2 ↔ ∃ x, c = .ec x) := by
  rcases c with _ | _ | x | a | _ <;> simp [algCode] at h
  · subst h; refine ⟨by decide, by simp, by simp, by simp⟩
  · subst h; refine ⟨by decide, by simp, by simp, by simp⟩
  · rcases a <;> simp at h <;> subst h <;> refine ⟨by decide, by simp, by simp, by simp⟩

/-- The events of the AlgorithmIdentifier of a OneAsymmetricKey: the
algorithm, then parameters that are one primitive value, if any. -/
def algEvents (h2 h3 : Hdr) (sp : Span) (oc : List UInt8) (param : Option (Hdr × List UInt8)) : List Ev :=
  ([((.More (.Header h2 sp 1#usize), none) : Ev)] ++ primEvents h3 sp 2#usize oc) ++
    (match param with | some hp => primEvents hp.1 sp 2#usize hp.2 | none => []) ++
    [((.More (.End h2.tag sp 1#usize), none) : Ev)]

theorem fold_app_ok (l1 l2 : List Ev) (g g1 : keys.Get) (h : l1.foldlM step (.Ok (), g) = ok (.Ok (), g1)) :
    (l1 ++ l2).foldlM step (.Ok (), g) = l2.foldlM step (.Ok (), g1) := by
  rw [List.foldlM_append, h, bind_tc_ok]

theorem fold_app_err (l1 l2 : List Ev) (g g1 : keys.Get) (r : core.result.Result Unit keys.Error)
    (hr : r ≠ .Ok ()) (h : l1.foldlM step (.Ok (), g) = ok (r, g1)) :
    (l1 ++ l2).foldlM step (.Ok (), g) = ok (r, g1) := by
  rw [List.foldlM_append, h, bind_tc_ok]
  cases r with
  | Ok u => exact absurd rfl hr
  | Err e => exact foldlM_err l2 e g1

theorem fold_one (e : Ev) (g : keys.Get) : [e].foldlM step (.Ok (), g) = step (.Ok (), g) e := by
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases step (.Ok (), g) e <;> simp

/-- The AlgorithmIdentifier of a OneAsymmetricKey, as the parser decides it. -/
theorem run_algid_raw (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 1#usize) (h2 h3 : Hdr)
    (ht2 : h2.tag = univ 16#u32 true) (ht3 : h3.tag = univ 6#u32) (sp : Span) (oc : List UInt8)
    (o : Asn1Spec.Oid) (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hl : oc.length ≤ Usize.max) (param : Option (Hdr × List UInt8))
    (hpl : ∀ hp, param = some hp → hp.2.length ≤ Usize.max) :
    ∃ r g', (algEvents h2 h3 sp oc param).foldlM step (.Ok (), g) = ok (r, g') ∧
      (match algCode (Keys.classify o) with
        | .Err _ => r ≠ .Ok ()
        | .Ok code =>
          match param with
          | none => (r = .Ok () ↔ ¬ (code.val = 1 ∨ code.val = 2)) ∧
              (r = .Ok () → ∃ fs, At g' { parent with next := 2#usize, algorithm := code, curve_len := 0#usize, fields := fs })
          | some (h4, pc) =>
            if code = 1#u8 then
              (r = .Ok () ↔ h4.tag = univ 5#u32) ∧
              (r = .Ok () → ∃ fs, At g' { parent with next := 2#usize, algorithm := code, curve_len := 0#usize, fields := fs })
            else if h4.tag = univ 6#u32 then
              (match curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
                | .Ok w => (r = .Ok () ↔ code.val = 2) ∧
                    (r = .Ok () → ∃ fs, At g' { parent with next := 2#usize, algorithm := code, curve_len := w, fields := fs })
                | .Err _ => r ≠ .Ok ())
            else r ≠ .Ok ()) := by
  obtain ⟨g1, hs1, hat1⟩ := run_alg_header g parent hat hk hn h2 ht2 sp
  obtain ⟨r2, g2, hrun2, hout2⟩ := run_alg_oid g1 _ _ hat1 rfl rfl h3 ht3 sp oc o ho hl
  have h1 : [((.More (.Header h2 sp 1#usize), none) : Ev)].foldlM step (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one, hs1]
  unfold algEvents
  have hA : ∀ r g', (primEvents h3 sp 2#usize oc).foldlM step (.Ok (), g1) = ok (r, g') →
      ([((.More (.Header h2 sp 1#usize), none) : Ev)] ++ primEvents h3 sp 2#usize oc).foldlM step (.Ok (), g) =
        ok (r, g') := by
    intro r g' h; rw [fold_app_ok _ _ g g1 h1, h]
  cases hc : algCode (Keys.classify o) with
  | Err e =>
    rw [hc] at hout2
    refine ⟨r2, g2, ?_, hout2⟩
    rw [fold_app_err _ _ g g2 r2 hout2 (fold_app_err _ _ g g2 r2 hout2 (hA r2 g2 hrun2))]
  | Ok code =>
    rw [hc] at hout2
    obtain ⟨hr2, fs1, hat2⟩ := hout2
    subst hr2
    have hA2 := hA _ _ hrun2
    obtain ⟨hc0, hc1, hc12, hc2⟩ := alg_code_facts hc
    cases param with
    | none =>
      obtain ⟨r4, g4, he4, hok4, hst4⟩ := run_alg_end g2 _ _ hat2 rfl (by simp [hk]) rfl h2.tag sp
      refine ⟨r4, g4, ?_, ?_⟩
      · rw [fold_app_ok _ _ g g2 (by rw [fold_app_ok _ _ g g2 hA2]; rfl), fold_one, he4]
      · simp only [fresh] at hok4 hst4
        have h11 : (1#usize : Usize).val = 1 := by simp
        rw [h11] at hok4
        refine ⟨⟨fun h => ?_, fun h => hok4.mpr ⟨hc0, by rw [if_neg h]⟩⟩, fun h => ?_⟩
        · have := (hok4.mp h).2
          by_contra hh
          rw [if_pos hh] at this
          omega
        · obtain ⟨fs, hat4⟩ := hst4 h
          exact ⟨fs, hat4⟩
    | some hp =>
      obtain ⟨h4, pc⟩ := hp
      obtain ⟨r3, g3, hrun3, hout3⟩ := run_alg_param g2 _ _ hat2 rfl rfl h4 sp pc (hpl _ rfl)
      simp only [fresh] at hout3
      have hB : ∀ r g', (primEvents h4 sp 2#usize pc).foldlM step (.Ok (), g2) = ok (r, g') →
          (([((.More (.Header h2 sp 1#usize), none) : Ev)] ++ primEvents h3 sp 2#usize oc) ++
            primEvents h4 sp 2#usize pc).foldlM step (.Ok (), g) = ok (r, g') := by
        intro r g' h; rw [fold_app_ok _ _ g g2 hA2, h]
      have h11 : (2#usize : Usize).val = 2 := by simp
      by_cases h1 : code = 1#u8
      · simp only [h1, ↓reduceIte] at hout3 ⊢
        by_cases ht : h4.tag = univ 5#u32
        · simp only [ht, ↓reduceIte] at hout3
          obtain ⟨hr3, fs3, hat3⟩ := hout3
          subst hr3
          obtain ⟨r4, g4, he4, hok4, hst4⟩ := run_alg_end g3 _ _ hat3 rfl (by simp [hk]) rfl h2.tag sp
          simp only [h11] at hok4
          have hr4 : r4 = .Ok () := hok4.mpr ⟨by simp, by simp⟩
          subst hr4
          refine ⟨_, g4, ?_, ⟨fun _ => ht, fun _ => rfl⟩, fun _ => ?_⟩
          · rw [fold_app_ok _ _ g g3 (hB _ _ hrun3), fold_one, he4]
          · obtain ⟨fs, hat4⟩ := hst4 rfl
            exact ⟨fs, hat4⟩
        · simp only [ht, ↓reduceIte] at hout3
          refine ⟨r3, g3, ?_, ⟨fun h => absurd h hout3, fun h => absurd h ht⟩, fun h => absurd h hout3⟩
          exact fold_app_err _ _ g g3 r3 hout3 (hB _ _ hrun3)
      · simp only [h1, ↓reduceIte] at hout3 ⊢
        by_cases ht : h4.tag = univ 6#u32
        · simp only [ht, ↓reduceIte] at hout3 ⊢
          cases hw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
          | Ok w =>
            rw [hw] at hout3
            obtain ⟨hr3, fs3, hat3⟩ := hout3
            subst hr3
            obtain ⟨r4, g4, he4, hok4, hst4⟩ := run_alg_end g3 _ _ hat3 rfl (by simp [hk]) rfl h2.tag sp
            simp only [h11] at hok4
            refine ⟨r4, g4, ?_, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
            · rw [fold_app_ok _ _ g g3 (hB _ _ hrun3), fold_one, he4]
            · have := (hok4.mp h).2
              by_contra hh
              have h1' : code.val ≠ 1 := fun h' => h1 (UScalar.eq_of_val_eq (by simpa using h'))
              rw [if_neg (by omega)] at this
              omega
            · exact hok4.mpr ⟨hc0, by rw [if_pos (Or.inr h)]⟩
            · obtain ⟨fs, hat4⟩ := hst4 h
              exact ⟨fs, hat4⟩
          | Err e =>
            rw [hw] at hout3
            exact ⟨r3, g3, fold_app_err _ _ g g3 r3 hout3 (hB _ _ hrun3), hout3⟩
        · simp only [ht, ↓reduceIte] at hout3 ⊢
          exact ⟨r3, g3, fold_app_err _ _ g g3 r3 hout3 (hB _ _ hrun3), hout3⟩

theorem curve_width_of (pc : List UInt8) :
    (∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c) ↔
      ∃ w, curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) = .Ok w := by
  cases h : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) with
  | none => simp [curveWidth]
  | some c => cases c <;> simp [curveWidth]

theorem curve_width_val (pc : List UInt8) (w : Usize)
    (h : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) = .Ok w) :
    ∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c ∧ w.val = c.fieldBytes := by
  cases hc : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) with
  | none => rw [hc] at h; simp [curveWidth] at h
  | some c =>
    rw [hc] at h
    refine ⟨c, rfl, ?_⟩
    cases c <;> simp [curveWidth] at h <;> subst h <;> rfl

/-- The AlgorithmIdentifier of a OneAsymmetricKey against RFC 8017 A.1,
RFC 5480 Section 2.1.1 and RFC 8410 Section 3. -/
theorem run_algid (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 1#usize) (h2 h3 : Hdr)
    (ht2 : h2.tag = univ 16#u32 true) (ht3 : h3.tag = univ 6#u32) (sp : Span) (oc : List UInt8)
    (o : Asn1Spec.Oid) (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hpss : Keys.classify o ≠ .rsaPss)
    (hl : oc.length ≤ Usize.max) (param : Option (Hdr × List UInt8))
    (hpl : ∀ hp, param = some hp → hp.2.length ≤ Usize.max)
    (hpc : ∀ hp, param = some hp → hp.1.tag.constructed = false)
    (hp5 : ∀ hp, param = some hp → specTag hp.1.tag = Asn1Spec.Tag.univ 5 → hp.2 = []) :
    ∃ r g', (algEvents h2 h3 sp oc param).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ ((∀ e, ¬ Keys.AlgMust .der ⟨o, param.map (fun hp => .prim (specTag hp.1.tag) hp.2)⟩ e) ∧
        (∀ e, ¬ Keys.AlgMay .der ⟨o, param.map (fun hp => .prim (specTag hp.1.tag) hp.2)⟩ e))) ∧
      (r = .Ok () → ∃ fs code w, algCode (Keys.classify o) = .Ok code ∧ w.val ≤ 66 ∧
        (∀ x, Keys.classify o = .ec x →
          ∃ c, Keys.curveOfParams (param.map (fun hp => .prim (specTag hp.1.tag) hp.2)) = some c ∧
            w.val = c.fieldBytes) ∧
        At g' { parent with next := 2#usize, algorithm := code, curve_len := w, fields := fs }) := by
  obtain ⟨r, g', hrun, hout⟩ := run_algid_raw g parent hat hk hn h2 h3 ht2 ht3 sp oc o ho hl param hpl
  refine ⟨r, g', hrun, ?_⟩
  rw [alg_rules o hpss]
  cases hc : algCode (Keys.classify o) with
  | Err e =>
    rw [hc] at hout
    have hcl : Keys.classify o = .unknown := by
      revert hc hpss
      cases Keys.classify o <;> simp [algCode]
      rename_i a
      cases a <;> simp
    rw [hcl]
    exact ⟨⟨fun h => absurd h hout, fun h => h.elim⟩, fun h => absurd h hout⟩
  | Ok code =>
    rw [hc] at hout
    obtain ⟨hc0, hc1, hc12, hc2⟩ := alg_code_facts hc
    cases param with
    | none =>
      obtain ⟨hiff, hst⟩ := hout
      refine ⟨?_, fun h => ?_⟩
      · rw [hiff]
        rcases hcc : Keys.classify o with _ | _ | x | a | _
        · simp [hcc] at hc12; simp [hc12]
        · exact absurd hcc hpss
        · simp [hcc] at hc12; simp [hc12, Keys.curveOfParams]
        · simp [hcc] at hc12; simp [hc12]
        · rw [hcc] at hc; simp [algCode] at hc
      · obtain ⟨fs, hat'⟩ := hst h
        refine ⟨fs, code, 0#usize, rfl, by simp, fun x hx => ?_, hat'⟩
        exfalso
        have := (hiff.mp h)
        exact this ((hc12.mpr (Or.inr ⟨x, hx⟩)))
    | some hp =>
      obtain ⟨h4, pc⟩ := hp
      have hcon := hpc _ rfl
      have h5 := hp5 _ rfl
      simp only at hout h5 hcon
      simp only [Option.map_some]
      have e5 := spec_tag_univ h4.tag hcon 5#u32
      have e6 := spec_tag_univ h4.tag hcon 6#u32
      by_cases h1 : code = 1#u8
      · simp only [h1, ↓reduceIte] at hout
        obtain ⟨hiff, hst⟩ := hout
        have hrsa : Keys.classify o = .rsa := hc1.mp h1
        refine ⟨?_, fun h => ?_⟩
        · rw [hiff]
          simp only [hrsa]
          constructor
          · intro ht
            have hs : specTag h4.tag = Asn1Spec.Tag.univ 5 := e5.mpr ht
            refine ⟨_, rfl, ?_⟩
            show Asn1Spec.NullNode (.prim (specTag h4.tag) pc)
            rw [hs, h5 hs]; rfl
          · rintro ⟨p, hp, hn⟩
            cases hp
            simp only [Asn1Spec.NullNode, Asn1Spec.Node.prim.injEq] at hn
            exact e5.mp hn.1
        · obtain ⟨fs, hat'⟩ := hst h
          refine ⟨fs, code, 0#usize, rfl, by simp, (by intro x hx; rw [hrsa] at hx; simp at hx), by rw [h1]; exact hat'⟩
      · simp only [h1, ↓reduceIte] at hout
        have hnr : Keys.classify o ≠ .rsa := fun h => h1 (hc1.mpr h)
        by_cases ht : h4.tag = univ 6#u32
        · simp only [ht, ↓reduceIte] at hout
          have hs6 : specTag h4.tag = ⟨.universal, 6⟩ := e6.mpr ht
          rw [hs6]
          cases hw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
          | Ok w =>
            rw [hw] at hout
            obtain ⟨hiff, hst⟩ := hout
            obtain ⟨c, hcw, hwv⟩ := curve_width_val pc w hw
            refine ⟨?_, fun h => ?_⟩
            · rw [hiff]
              rcases hcc : Keys.classify o with _ | _ | x | a | _
              · exact absurd hcc hnr
              · exact absurd hcc hpss
              · simp only [hcc] at hc2; simp only [hc2]; exact ⟨fun _ => ⟨c, hcw⟩, fun _ => ⟨x, rfl⟩⟩
              · simp only [hcc] at hc2; simp [hc2]
              · rw [hcc] at hc; simp [algCode] at hc
            · obtain ⟨fs, hat'⟩ := hst h
              have hfb : c.fieldBytes ≤ 66 := by cases c <;> decide
              exact ⟨fs, code, w, rfl, by omega, fun x hx => ⟨c, hcw, hwv⟩, hat'⟩
          | Err e =>
            rw [hw] at hout
            have hno : ¬ ∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c := by
              rw [curve_width_of, hw]; simp
            refine ⟨⟨fun h => absurd h hout, fun h => ?_⟩, fun h => absurd h hout⟩
            rcases hcc : Keys.classify o with _ | _ | x | a | _ <;> rw [hcc] at h
            · exact absurd hcc hnr
            · exact absurd hcc hpss
            · exact absurd h hno
            · simp at h
            · exact h.elim
        · simp only [ht, ↓reduceIte] at hout
          refine ⟨⟨fun h => absurd h hout, fun h => ?_⟩, fun h => absurd h hout⟩
          have hn6 : specTag h4.tag ≠ ⟨.universal, 6⟩ := fun h' => ht (e6.mp h')
          rcases hcc : Keys.classify o with _ | _ | x | a | _ <;> rw [hcc] at h
          · exact absurd hcc hnr
          · exact absurd hcc hpss
          · obtain ⟨c, hcc'⟩ := h
            obtain ⟨p, hp, hpo⟩ := Keys.curveOfParams_some hcc'
            cases hp
            obtain ⟨-, cc, he, -⟩ := hpo
            simp only [Asn1Spec.Node.prim.injEq] at he
            exact absurd he.1 hn6
          · simp at h
          · exact h.elim

/-! ## A whole OneAsymmetricKey -/

/-- The events of a OneAsymmetricKey without attributes. -/
def oakEvents (h0 h1 h2 h3 h5 h6 : Hdr) (sp : Span) (vc oc pk bc : List UInt8)
    (param : Option (Hdr × List UInt8)) (pub : Bool) : List Ev :=
  (((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
    algEvents h2 h3 sp oc param) ++ primEvents h5 sp 1#usize pk) ++
    (if pub then primEvents h6 sp 1#usize bc else [])) ++ [((.Last (.End h0.tag sp 0#usize), none) : Ev)]

/-- The rules of RFC 5958 Section 2, RFC 5480 Section 2.2 and RFC 8410
Section 7 on a OneAsymmetricKey's publicKey. -/
def pubRule (k : Keys.RawOak) (e : Keys.Error) : Prop :=
  match Keys.classify k.privateKeyAlgorithm.algorithm with
  | .ec _ => ∃ b, k.publicKey = some b ∧ Keys.EcPublicMust (Keys.oakOuterCurve k) b e
  | .curve a => ∃ b, k.publicKey = some b ∧ Keys.CurvePublicMust a b e
  | _ => False

theorem alg_code_curve (a : Keys.CurveAlg) : algCode (.curve a) = .Ok (curveCode a) := by
  cases a <;> rfl

theorem step_end_root' (g : keys.Get) (P : keys.Frame) (hat : At g P) (hk : P.kind = .PrivateKeyInfo)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    ∃ r g', step (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') ∧
      (r = .Ok () ↔ ¬ P.next.val < 3 ∧ ¬ (P.version.val = 0 ∧ P.next.val = 5)) := by
  obtain ⟨g', h⟩ := step_end_root g t sp hat.depth P hat.frame _ (finish_pki P hk)
  refine ⟨_, g', h, ?_⟩
  split_ifs <;> simp_all

theorem oak_run (g0 : keys.Get) (hg0 : keys.Get.new .PrivateKeyInfo = ok g0)
    (h0 h1 h2 h3 h5 h6 : Hdr) (sp : Span) (vc oc pk bc : List UInt8)
    (param : Option (Hdr × List UInt8)) (pub : Bool) (v : Int) (o : Asn1Spec.Oid) (bits : List Bool)
    (ht0 : h0.tag = univ 16#u32 true) (ht1 : h1.tag = univ 2#u32) (ht2 : h2.tag = univ 16#u32 true)
    (ht3 : h3.tag = univ 6#u32) (ht5 : h5.tag = univ 4#u32) (ht6 : h6.tag = ctx 1#u32 false)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hpc : ∀ hp, param = some hp → hp.1.tag.constructed = false)
    (hp5 : ∀ hp, param = some hp → specTag hp.1.tag = Asn1Spec.Tag.univ 5 → hp.2 = [])
    (hb : pub = true → Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits)
    (hpss : Keys.classify o ≠ .rsaPss) (hrsa : Keys.classify o = .rsa → pub = false)
    (hlv : vc.length ≤ Usize.max) (hlo : oc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max)
    (hlb : bc.length ≤ Usize.max) (hlp : ∀ hp, param = some hp → hp.2.length ≤ Usize.max) :
    ∃ r g, (oakEvents h0 h1 h2 h3 h5 h6 sp vc oc pk bc param pub).foldlM step (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔
        (¬ Keys.OakMust .der ⟨v, ⟨o, param.map (fun hp => .prim (specTag hp.1.tag) hp.2)⟩, pk, none,
            if pub then some bits else none, []⟩ .versionMismatch ∧
          (∀ e, ¬ Keys.AlgMust .der ⟨o, param.map (fun hp => .prim (specTag hp.1.tag) hp.2)⟩ e) ∧
          (∀ e, ¬ Keys.AlgMay .der ⟨o, param.map (fun hp => .prim (specTag hp.1.tag) hp.2)⟩ e) ∧
          (∀ e, ¬ pubRule ⟨v, ⟨o, param.map (fun hp => .prim (specTag hp.1.tag) hp.2)⟩, pk, none,
            if pub then some bits else none, []⟩ e) ∧
          (v = 0 ∨ v = 1))) := by
  obtain ⟨g0', hg0', hroot, hframes, hdepth⟩ := get_new .PrivateKeyInfo
  have hge : g0 = g0' := by rw [hg0'] at hg0; simpa using hg0.symm
  subst hge
  have ht : kindTag g0.root = some h0.tag := by rw [hroot, ht0]; rfl
  have he1 := event_root g0 h0 sp false hdepth ht (by rw [hroot]; decide)
  simp only [Bool.false_eq_true, ite_false] at he1
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g0 with frames := Std.Array.set g0.frames 0#usize (fresh g0.root 0#usize), depth := 1#usize, done := false } := ⟨_, rfl⟩
  have hH : [((.More (.Header h0 sp 0#usize), none) : Ev)].foldlM step (.Ok (), g0) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [step, he1, hg1]
  have hat1 : At g1 (fresh .PrivateKeyInfo 0#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, hroot, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  have hmis : ∀ (pb : Option (List Bool)) (a : Keys.AlgId),
      Keys.OakMust .der ⟨v, a, pk, none, pb, []⟩ .versionMismatch ↔ v = 0 ∧ pb ≠ none := by
    intro pb a; rw [oak_version_mismatch]
  obtain ⟨r1, g2, hV, hr1iff, hst1⟩ := run_version g1 _ hat1 rfl rfl h1 ht1 sp vc v hv hlv
  unfold oakEvents
  by_cases hr1 : r1 = .Ok ()
  · obtain ⟨fs1, ver, hver, hat2⟩ := hst1 hr1
    subst hr1
    have hv01 := hr1iff.mp rfl
    have hHV := fold_app_ok _ (primEvents h1 sp 1#usize vc) g0 g1 hH
    rw [hV] at hHV
    obtain ⟨r2, g3, hA, hr2iff, hst2⟩ := run_algid g2 _ hat2 rfl rfl h2 h3 ht2 ht3 sp oc o ho hpss hlo
      param hlp hpc hp5
    by_cases hr2 : r2 = .Ok ()
    · obtain ⟨fs2, code, w, hcode, hw66, hwc, hat3⟩ := hst2 hr2
      subst hr2
      have halg := hr2iff.mp rfl
      have hHVA := fold_app_ok _ (algEvents h2 h3 sp oc param) g0 g2 hHV
      rw [hA] at hHVA
      obtain ⟨g4, fs3, hK, hat4⟩ := run_privkey g3 _ hat3 rfl rfl h5 ht5 sp pk hlk
      have hHVAK := fold_app_ok _ (primEvents h5 sp 1#usize pk) g0 g3 hHVA
      rw [hK] at hHVAK
      cases pub with
      | false =>
        obtain ⟨r5, g5, hE, hr5⟩ := step_end_root' g4 _ hat4 rfl h0.tag sp
        refine ⟨r5, g5, ?_, ?_⟩
        · rw [fold_app_ok _ _ g0 g4 (by rw [fold_app_ok _ _ g0 g4 hHVAK]; rfl), fold_one, hE]
        · simp only [Bool.false_eq_true, ite_false]
          have hr5' : r5 = .Ok () := hr5.mpr ⟨by simp, by simp⟩
          simp only [hr5', true_iff]
          refine ⟨by rw [hmis]; simp, halg.1, halg.2, fun e he => ?_, hv01⟩
          unfold pubRule at he
          split at he <;> simp_all
      | true =>
        have hnr : Keys.classify o ≠ .rsa := fun h => absurd (hrsa h) (by simp)
        obtain ⟨hc0, hc1, hc12, hc2⟩ := alg_code_facts hcode
        have hcode1 : code ≠ 1#u8 := fun h => hnr (hc1.mp h)
        obtain ⟨f, r3, g5, hrf, hP, hr3iff, hst3⟩ := run_public_pki g4 _ hat4 rfl rfl hcode1
          (by simp; omega) h6 ht6 sp bc hlb
        have hHVAKP := fold_app_ok _ (primEvents h6 sp 1#usize bc) g0 g4 hHVAK
        rw [hP] at hHVAKP
        have hpub : (r3 = .Ok ()) ↔ ∀ e, ¬ pubRule ⟨v, ⟨o, param.map (fun hp => .prim (specTag hp.1.tag) hp.2)⟩, pk, none, some bits, []⟩ e := by
          rw [hr3iff]
          simp only [fresh] at hrf
          unfold pubRule
          simp only [Keys.oakOuterCurve]
          rcases hcc : Keys.classify o with _ | _ | x | a | _
          · exact absurd hcc hnr
          · exact absurd hcc hpss
          · obtain ⟨c, hcp, hwv⟩ := hwc x hcc
            have hc2' : code = 2#u8 := UScalar.eq_of_val_eq (by simpa using hc2.mpr ⟨x, hcc⟩)
            rw [hc2'] at hrf ⊢
            rw [public_ec 2#u8 bc bits f hrf (hb rfl) c w hwv, hcp]
            simp
          · rw [hcc, alg_code_curve] at hcode
            simp only [core.result.Result.Ok.injEq] at hcode
            rw [← hcode] at hrf ⊢
            rw [public_curve a bc bits f w hrf (hb rfl)]
            simp
          · rw [hcc] at hcode; simp [algCode] at hcode
        by_cases hr3 : r3 = .Ok ()
        · obtain ⟨fs4, hat5⟩ := hst3 hr3
          subst hr3
          obtain ⟨r6, g6, hE, hr6⟩ := step_end_root' g5 _ hat5 rfl h0.tag sp
          refine ⟨r6, g6, ?_, ?_⟩
          · rw [fold_app_ok _ _ g0 g5 (by rw [if_pos rfl]; exact hHVAKP), fold_one, hE]
          · simp only [↓reduceIte]
            have h55 : (5#usize : Usize).val = 5 := by simp
            simp only [h55, and_true] at hr6
            have hpr := hpub.mp rfl
            by_cases hv0 : ver.val = 0
            · have : v = 0 := by rw [← hver, hv0]; rfl
              have hr6' : r6 ≠ .Ok () := fun h => (hr6.mp h).2 hv0
              simp only [hr6', false_iff]
              exact fun h => h.1 ((hmis _ _).mpr ⟨this, by simp⟩)
            · have : v ≠ 0 := by intro h; apply hv0; omega
              have hr6' : r6 = .Ok () := hr6.mpr ⟨by simp, hv0⟩
              simp only [hr6', true_iff]
              exact ⟨by rw [hmis]; simp [this], halg.1, halg.2, hpr, hv01⟩
        · refine ⟨r3, g5, ?_, ?_⟩
          · exact fold_app_err _ _ g0 g5 r3 hr3 (by rw [if_pos rfl]; exact hHVAKP)
          · simp only [hr3, false_iff, ↓reduceIte]
            exact fun h => hr3 (hpub.mpr h.2.2.2.1)
    · refine ⟨r2, g3, ?_, ?_⟩
      · exact fold_app_err _ _ g0 g3 r2 hr2 (fold_app_err _ _ g0 g3 r2 hr2
          (fold_app_err _ _ g0 g3 r2 hr2 (by rw [fold_app_ok _ _ g0 g2 hHV, hA])))
      · simp only [hr2, false_iff]
        exact fun h => hr2 (hr2iff.mpr ⟨h.2.1, h.2.2.1⟩)
  · refine ⟨r1, g2, ?_, ?_⟩
    · exact fold_app_err _ _ g0 g2 r1 hr1 (fold_app_err _ _ g0 g2 r1 hr1 (fold_app_err _ _ g0 g2 r1 hr1
        (fold_app_err _ _ g0 g2 r1 hr1 (by rw [fold_app_ok _ _ g0 g1 hH, hV]))))
    · simp only [hr1, false_iff]
      exact fun h => hr1 (hr1iff.mpr h.2.2.2.2)

/-- RFC 5958 Section 2, RFC 8017 A.1, RFC 5480 Sections 2.1.1 and 2.2 and
RFC 8410 Sections 3 and 7: a OneAsymmetricKey (PrivateKeyInfo) without
attributes, as the DER parser's events give it to the translated `Get`,
from `Get::new` and through `Get::event` alone: its version `vc`, its
algorithm identifier `oc` with parameters that are one primitive value or
absent, its privateKey `pk` (an OCTET STRING whose contents this parser
does not decode) and, when `pub`, its publicKey `bc`. Outside RSASSA-PSS,
whose keys the crate does not decode, and without a publicKey for
rsaEncryption, the parser accepts exactly when the key breaks none of
`Keys.OakMust`'s versionMismatch rule, `Keys.AlgMust`, the publicKey rules
of `Keys.OakMust` (`Keys.EcPublicMust` on the named curve,
`Keys.CurvePublicMust`), and none of the checks `Keys.AlgMay` and
`Keys.OakMay` (unsupportedVersion) let a receiver make. -/
theorem one_asymmetric_key_rfc
    (h0 h1 h2 h3 h5 h6 : fictionet_proto_asn1.asn1.Header) (sp : fictionet_codec.parse.Span)
    (vc oc pk bc : Asn1Spec.Bytes) (param : Option (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
    (pub : Bool) (v : Int) (o : Asn1Spec.Oid) (bits : List Bool)
    (ht0 : h0.tag = { «class» := .Universal, constructed := true, number := 16#u32 })
    (ht1 : h1.tag = { «class» := .Universal, constructed := false, number := 2#u32 })
    (ht2 : h2.tag = { «class» := .Universal, constructed := true, number := 16#u32 })
    (ht3 : h3.tag = { «class» := .Universal, constructed := false, number := 6#u32 })
    (ht5 : h5.tag = { «class» := .Universal, constructed := false, number := 4#u32 })
    (ht6 : h6.tag = { «class» := .ContextSpecific, constructed := false, number := 1#u32 })
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hpc : ∀ hp, param = some hp → hp.1.tag.constructed = false)
    (hp5 : ∀ hp, param = some hp →
      (⟨match hp.1.tag.class with
        | .Universal => .universal | .Application => .application
        | .ContextSpecific => .contextSpecific | .Private => .private, hp.1.tag.number.val⟩ : Asn1Spec.Tag) =
        Asn1Spec.Tag.univ 5 → hp.2 = [])
    (hb : pub = true → Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits)
    (hpss : Keys.classify o ≠ .rsaPss) (hrsa : Keys.classify o = .rsa → pub = false)
    (hlv : vc.length ≤ Usize.max) (hlo : oc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max)
    (hlb : bc.length ≤ Usize.max) (hlp : ∀ hp, param = some hp → hp.2.length ≤ Usize.max)
    (g0 : keys.Get) (hg0 : keys.Get.new .PrivateKeyInfo = ok g0) :
    let alg : Keys.AlgId := ⟨o, param.map (fun hp => .prim
      ⟨match hp.1.tag.class with
        | .Universal => .universal | .Application => .application
        | .ContextSpecific => .contextSpecific | .Private => .private, hp.1.tag.number.val⟩ hp.2)⟩
    let key : Keys.RawOak := ⟨v, alg, pk, none, if pub then some bits else none, []⟩
    let cs := fun (c : Asn1Spec.Bytes) =>
      c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sp)),
        some (⟨b.toBitVec⟩ : Std.U8)))
    let prim := fun (h : fictionet_proto_asn1.asn1.Header) (d : Std.Usize) (c : Asn1Spec.Bytes) =>
      (((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h sp d)), (none : Option Std.U8)) :: cs c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h.tag sp d)), (none : Option Std.U8))]
    ∃ r g, List.foldlM
        (fun (acc : core.result.Result Unit keys.Error × keys.Get)
            (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
          match acc.1 with
          | .Err _ => ok acc
          | .Ok () => do
            let (r, g) ← keys.Get.event acc.2 e.1 e.2
            ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
        (.Ok (), g0)
        ((((([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h0 sp 0#usize)), (none : Option Std.U8))] ++
            prim h1 1#usize vc) ++
          (([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h2 sp 1#usize)), (none : Option Std.U8))] ++
              prim h3 2#usize oc) ++
            (match param with | some hp => prim hp.1 2#usize hp.2 | none => []) ++
            [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h2.tag sp 1#usize)), (none : Option Std.U8))])) ++
          prim h5 1#usize pk) ++ (if pub then prim h6 1#usize bc else [])) ++
          [((fictionet_codec.parse.Fed.Last (fictionet_proto_asn1.asn1.Event.End h0.tag sp 0#usize)), (none : Option Std.U8))]) =
        ok (r, g) ∧
      (r = .Ok () ↔
        (¬ Keys.OakMust .der key .versionMismatch ∧ (∀ e, ¬ Keys.AlgMust .der alg e) ∧
          (∀ e, ¬ Keys.AlgMay .der alg e) ∧
          (∀ e, ¬ (match Keys.classify o with
            | .ec _ => ∃ b, key.publicKey = some b ∧ Keys.EcPublicMust (Keys.oakOuterCurve key) b e
            | .curve a => ∃ b, key.publicKey = some b ∧ Keys.CurvePublicMust a b e
            | _ => False)) ∧
          (v = 0 ∨ v = 1))) := by
  intro alg key cs prim
  obtain ⟨r, g, hrun, hiff⟩ := oak_run g0 hg0 h0 h1 h2 h3 h5 h6 sp vc oc pk bc param pub v o bits ht0 ht1
    ht2 ht3 ht5 ht6 hv ho hpc hp5 hb hpss hrsa hlv hlo hlk hlb hlp
  refine ⟨r, g, ?_, hiff⟩
  rw [step_eq]
  have hprim : ∀ h d c, prim h d c = primEvents h sp d c := by
    intro h d c
    simp only [prim, cs, primEvents, contentsEvents, List.map_map]
    rfl
  simp only [hprim]
  rw [← hrun]
  rfl

/-! ## The stand-alone ECPrivateKey (RFC 5915 Section 3) -/

theorem kind_eq_pubkey : ∀ a : keys.Kind,
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .PublicKey = ok (decide (a = .PublicKey)) := by
  kind_eq_proof

theorem adv_ec0 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .EcPrivateKey)
    (hn : f.next = 0#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Version 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_ec1 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .EcPrivateKey)
    (hn : f.next = 1#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Octets 1#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_ec2 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .EcPrivateKey)
    (hn : f.next = 2#usize) :
    keys.Frame.advance_tag f t = (if t = ctx 0#u32 true then keys.Frame.finish_tag f t .Parameters 2#usize
      else keys.Frame.finish_tag f t .PublicKey 3#usize) := by
  by_cases ht : t = ctx 0#u32 true <;>
    simp [keys.Frame.advance_tag, hk, hn, tag_context, tag_constructed, tag_eq, ht]

theorem adv_ec3 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .EcPrivateKey)
    (hn : f.next = 3#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .PublicKey 3#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_params0 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .Parameters)
    (hn : f.next = 0#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Oid 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pk0 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .PublicKey)
    (hn : f.next = 0#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Bits 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem finish_one (f : keys.Frame) (hk : f.kind = .Parameters ∨ f.kind = .PublicKey) :
    keys.Frame.finish f = ok (if f.next.val = 1 then .Ok () else .Err .Shape) := by
  by_cases h : f.next.val = 1 <;> rcases hk with hk | hk <;> simp [keys.Frame.finish, hk, usize_bne, h]

theorem finish_bits (f : keys.Frame) (hk : f.kind = .Bits) :
    keys.Frame.finish f = ok (if f.length.val < 2 ∨ f.first.val ≠ 0 then .Err .Bits else .Ok ()) := by
  by_cases h2 : f.length.val < 2
  · have : f.length < 2#usize := by show f.length.val < (2#usize).val; simpa using h2
    simp [keys.Frame.finish, hk, this, h2]
  · have : ¬ f.length < 2#usize := by intro h; have : f.length.val < 2 := h; omega
    have h0 : (f.first = 0#u8) ↔ f.first.val = 0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
    by_cases hf : f.first.val = 0
    · simp [keys.Frame.finish, hk, this, h2, h0.mpr hf, hf]
    · have : f.first ≠ 0#u8 := fun h => hf (h0.mp h)
      simp [keys.Frame.finish, hk, this, h2, hf]

theorem finish_ec (f : keys.Frame) (hk : f.kind = .EcPrivateKey) :
    keys.Frame.finish f = ok (if f.curve_len.val = 0 then .Err .Shape
      else if f.key_len.val ≠ f.curve_len.val then .Err .Length else .Ok ()) := by
  have h0 : (f.curve_len = 0#usize) ↔ f.curve_len.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  by_cases hc : f.curve_len.val = 0
  · simp [keys.Frame.finish, hk, h0.mpr hc, hc]
  · have : f.curve_len ≠ 0#usize := fun h => hc (h0.mp h)
    by_cases hk2 : f.key_len.val = f.curve_len.val
    · have : f.key_len = f.curve_len := UScalar.eq_of_val_eq hk2
      simp [keys.Frame.finish, hk, hc, h0, this]
    · have : f.key_len ≠ f.curve_len := fun h => hk2 (by rw [h])
      simp [keys.Frame.finish, hk, hc, h0, this, hk2]

/-- The end of an ECPrivateKey's version: RFC 5915 Section 3, "SHALL be set to ecPrivkeyVer1 ... (1)". -/
theorem fc_version_ec (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Version) (hpk : parent.kind = .EcPrivateKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (if fr.first = 1#u8 then (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, version := fr.first } })
        else (.Err .Version, { g with frames := g.frames.set p { parent with fields := fs, version := fr.first } })) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  by_cases h1 : fr.first = 1#u8 <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, h1]

/-- The end of an ECPrivateKey's privateKey: the key records its length. -/
theorem fc_octets_ec (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Octets) (hpk : parent.kind = .EcPrivateKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, key_len := fr.length } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk]

/-- The end of the identifier inside ECParameters: the curve's width. -/
theorem fc_params_oid (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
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
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  cases x <;> simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, hs, hx]

/-- The end of `[0] ECParameters`: the key records the curve's width. -/
theorem fc_parameters (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Parameters) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, curve_len := fr.curve_len } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk]

/-- The end of the BIT STRING inside `[1] publicKey`. -/
theorem fc_bits (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
    (hlt : d.val < 33) (parent fr : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (hslot : fr.slot.val < 10) (hk : fr.kind = .Bits) (hpk : parent.kind = .PublicKey) :
    ∃ fs, keys.Get.finish_close g sp d fr =
      ok (.Ok fr, { g with frames := g.frames.set p { parent with fields := fs, first := fr.second, length := fr.length } }) := by
  have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
  have hpar' : g.frames.val[p.val]'hpl = parent := by
    rw [List.getElem?_eq_getElem hpl] at hpar; exact Option.some.inj hpar
  have hsl : fr.slot.val < parent.fields.val.length := by rw [parent.fields.property]; simpa using hslot
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk]

/-- The end of `[1] publicKey` of an ECPrivateKey: the point's length on the key's curve. -/
theorem fc_pubkey_ec (g : keys.Get) (sp : Span) (p d : Usize) (hp : d.val = p.val + 1)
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
  obtain ⟨rb, hrb⟩ := rsa_read g.rsa
  refine ⟨parent.fields.set fr.slot sp, ?_⟩
  cases x with
  | Ok wanted =>
    by_cases hw : fr.length = wanted
    · simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, hx, hw]
    · have hw2 : fr.length.val ≠ wanted.val := fun h => hw (UScalar.eq_of_val_eq h)
      simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, hx, hw, hw2]
  | Err e => simp [keys.Get.finish_close, csub1 d p hp, lift, Std.Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hpl, hpar', List.getElem?_eq_getElem hsl, hrb, frames_back, array_back,
    kind_eq_ec, kind_eq_alg, kind_eq_pki, kind_eq_params, kind_eq_pubkey, Library.result_branch_ok,
    Library.result_branch_err, Library.result_residual_same, hk, hpk, hx]

/-- RFC 5915 Section 3: the version of an ECPrivateKey, ecPrivkeyVer1 (1). -/
theorem run_version_ec (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .EcPrivateKey) (hn : parent.next = 0#usize) (h : Hdr) (ht : h.tag = univ 2#u32)
    (sp : Span) (vc : List UInt8) (v : Int) (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (hl : vc.length ≤ Usize.max) :
    ∃ r g', (primEvents h sp 1#usize vc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ v = 1) ∧
      (r = .Ok () → ∃ fs ver, At g' { parent with next := 1#usize, version := ver, fields := fs }) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Version, 0#usize), { parent with next := 1#usize }) := by
    rw [adv_ec0 _ _ hk hn, finish_tag_eq _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (vc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Version 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Version := hrf.kind
  have hlen : f.length.val = vc.length := by rw [hrf.length]; simp
  have hfirst : f.first = (vc.map octet).headD 0#u8 := hrf.first
  have hfin := finish_version f hfk
  have hpar : ({ g with frames := (g.frames.set 0#usize { parent with next := 1#usize }).set 1#usize f, depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 1#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_version_ec _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
  -- v = 1 exactly when the contents are the one octet 1
  have hv1 : v = 1 ↔ (f.length.val = 1 ∧ f.first = 1#u8) := by
    rw [← htw, hlen]
    constructor
    · intro h1
      obtain ⟨a, he, ha⟩ := (version_contents hok).mp (Or.inr h1)
      subst he
      refine ⟨rfl, ?_⟩
      rw [hfirst]
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      apply UScalar.eq_of_val_eq
      rw [octet_val]
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton] at h1
      split at h1 <;> simp <;> omega
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [hfirst] at h2
      simp only [List.map_cons, List.map_nil, List.headD_cons] at h2
      have ha : a.toNat = 1 := by rw [← octet_val, h2]; rfl
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton]
      split <;> omega
  by_cases hc : f.length.val = 1 ∧ f.first.val ≤ 1
  · rw [if_pos hc] at hfin
    by_cases h1 : f.first = 1#u8
    · rw [if_pos h1] at hfc
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨.Ok (), _, hrun', ⟨fun _ => hv1.mpr ⟨hc.1, h1⟩, fun _ => rfl⟩,
        fun _ => ⟨fs, f.first, at_after g parent _ f f hat (fun q => { q with fields := fs, version := f.first })⟩⟩
    · rw [if_neg h1] at hfc
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨_, _, hrun', ⟨fun h => absurd h (by simp), fun h => absurd (hv1.mp h).2 h1⟩,
        fun h => absurd h (by simp)⟩
  · rw [if_neg hc] at hfin
    have hrun' := hrun (.Err .Version) (.Ok f) g hfin (fun h => absurd h (by simp))
    refine ⟨.Err .Version, _, hrun', ⟨fun h => absurd h (by simp), fun h => ?_⟩, fun h => absurd h (by simp)⟩
    exact absurd ⟨(hv1.mp h).1, by rw [(hv1.mp h).2]; simp⟩ hc

/-- RFC 5915 Section 3: the privateKey OCTET STRING of an ECPrivateKey; the key records its length. -/
theorem run_privkey_ec (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .EcPrivateKey) (hn : parent.next = 1#usize) (h : Hdr) (ht : h.tag = univ 4#u32)
    (sp : Span) (pk : List UInt8) (hl : pk.length ≤ Usize.max) :
    ∃ g' fs kl, (primEvents h sp 1#usize pk).foldlM step (.Ok (), g) = ok (.Ok (), g') ∧
      kl.val = pk.length ∧ At g' { parent with next := 2#usize, fields := fs, key_len := kl } := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Octets, 1#usize), { parent with next := 2#usize }) := by
    rw [adv_ec1 _ _ hk hn, finish_tag_eq _ _ _ _ 2#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pk.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Octets 1#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Octets := hrf.kind
  have hpar : ({ g with frames := (g.frames.set 0#usize { parent with next := 2#usize }).set 1#usize f, depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 2#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_octets_ec _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
  have hrun' := hrun (.Ok ()) _ _ (finish_simple f (Or.inl hfk)) (fun _ => hfc)
  exact ⟨_, fs, f.length, hrun', by rw [hrf.length]; simp,
    at_after g parent _ f f hat (fun q => { q with fields := fs, key_len := f.length })⟩

/-- The events of a constructed value at depth 1 holding one primitive value. -/
def wrapEvents (hc h : Hdr) (sp : Span) (c : List UInt8) : List Ev :=
  ([((.More (.Header hc sp 1#usize), none) : Ev)] ++ primEvents h sp 2#usize c) ++
    [((.More (.End hc.tag sp 1#usize), none) : Ev)]

/-- RFC 5915 Section 3 with RFC 5480 Section 2.1.1: `[0] ECParameters`, a namedCurve. -/
theorem run_params_ec (g : keys.Get) (P : keys.Frame) (hat : At g P)
    (hk : P.kind = .EcPrivateKey) (hn : P.next = 2#usize) (hc : Hdr) (htc : hc.tag = ctx 0#u32 true)
    (h : Hdr) (sp : Span) (pc : List UInt8) (hl : pc.length ≤ Usize.max) :
    ∃ r g', (wrapEvents hc h sp pc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (if h.tag = univ 6#u32 then
        (match curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
          | .Ok w => r = .Ok () ∧ ∃ fs, At g' { P with next := 3#usize, curve_len := w, fields := fs }
          | .Err _ => r ≠ .Ok ())
       else r ≠ .Ok ()) := by
  have hadv : keys.Frame.advance_tag P hc.tag =
      ok (.Ok (.Parameters, 2#usize), { P with next := 3#usize }) := by
    rw [adv_ec2 _ _ hk hn, if_pos htc, finish_tag_eq _ _ _ _ 3#usize (by simp)]
    simp [kindTag, htc]
  have he := event_child g hc sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) P
    hat.frame _ _ _ hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g with frames := (g.frames.set 0#usize { P with next := 3#usize }).set 1#usize (fresh .Parameters 2#usize), depth := 2#usize, done := false } := ⟨_, rfl⟩
  have hs1 : step (.Ok (), g) (.More (.Header hc sp 1#usize), none) = ok (.Ok (), g1) := by
    simp [step, he, hg1]
  have hat1 : AtAlg g1 { P with next := 3#usize } (fresh .Parameters 2#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len],
      by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  have h1 : [((.More (.Header hc sp 1#usize), none) : Ev)].foldlM step (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one, hs1]
  have hadv2 := adv_params0 (fresh .Parameters 2#usize) h.tag rfl rfl
  rw [finish_tag_eq _ _ _ _ 1#usize (by simp)] at hadv2
  unfold wrapEvents
  by_cases ht : h.tag = univ 6#u32
  · simp only [if_pos ht]
    rw [if_pos (Or.inl (by rw [ht]; rfl))] at hadv2
    obtain ⟨f, hrf, hrun⟩ := run_prim g1 h sp (pc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
      (by simp) hat1.depth hat1.done _ hat1.alg .Oid 0#usize _ hadv2 (by decide) (by simpa using hl)
    have hfk : f.kind = .Oid := hrf.kind
    have hpar : ({ g1 with frames := (g1.frames.set 1#usize { fresh .Parameters 2#usize with next := 1#usize }).set 2#usize f, depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { fresh .Parameters 2#usize with next := 1#usize } := by
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    have hw : keys.Frame.curve_width f = ok (curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)))) := by
      rw [curve_width_read (read_of _ _ _ _ hrf), curve_class]
    obtain ⟨fs, hfc⟩ := fc_params_oid _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
      (by rw [hrf.slot]; simp [fresh]) hfk rfl (by rw [hrf.slot]; rfl) _ hw
    have hrun' := hrun (.Ok ()) _ _ (finish_simple f (Or.inr (Or.inl hfk))) (fun _ => hfc)
    have hA : ∀ r g', (primEvents h sp 2#usize pc).foldlM step (.Ok (), g1) = ok (r, g') →
        ([((.More (.Header hc sp 1#usize), none) : Ev)] ++ primEvents h sp 2#usize pc).foldlM step (.Ok (), g) =
          ok (r, g') := by
      intro r g' hh; rw [fold_app_ok _ _ g g1 h1, hh]
    cases hcw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
    | Ok w =>
      rw [hcw] at hrun'
      have hat2' := at_alg_after g1 _ _ { fresh .Parameters 2#usize with next := 1#usize } f f hat1
        (fun q => { q with fields := fs, curve_len := w })
      obtain ⟨g2, hrun2, hat2⟩ : ∃ g2, (primEvents h sp 2#usize pc).foldlM step (.Ok (), g1) = ok (.Ok (), g2) ∧
          AtAlg g2 { P with next := 3#usize }
            { fresh .Parameters 2#usize with next := 1#usize, fields := fs, curve_len := w } :=
        ⟨_, hrun', hat2'⟩
      have hA2 := hA _ _ hrun2
      -- the end of the ECParameters
      have hfin := finish_one { fresh .Parameters 2#usize with next := 1#usize, fields := fs, curve_len := w } (Or.inl rfl)
      have h11 : (1#usize : Usize).val = 1 := by simp
      simp only [h11, ↓reduceIte] at hfin
      obtain ⟨fs2, hfc2⟩ := fc_parameters { g2 with depth := 1#usize } sp 0#usize 1#usize (by simp) (by simp)
        { P with next := 3#usize } { fresh .Parameters 2#usize with next := 1#usize, fields := fs, curve_len := w }
        hat2.key (by simp [fresh]) rfl
      have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
        hfin _ _ (fun _ => hfc2)
      obtain ⟨g3, hs3, hat3⟩ : ∃ g3, step (.Ok (), g2) (.More (.End hc.tag sp 1#usize), none) = ok (.Ok (), g3) ∧
          At g3 { P with next := 3#usize, curve_len := w, fields := fs2 } :=
        ⟨_, he2, rfl, rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
      refine ⟨.Ok (), g3, ?_, rfl, fs2, hat3⟩
      rw [fold_app_ok _ _ g _ hA2, fold_one, hs3]
    | Err e =>
      rw [hcw] at hrun'
      exact ⟨.Err e, _, fold_app_err _ _ g _ (.Err e) (by simp) (hA _ _ hrun'), by simp⟩
  · simp only [if_neg ht]
    have hne : ¬ (kindTag .Oid = some h.tag ∨ kindTag .Oid = none) := by
      simp only [kindTag]; simp; exact fun h' => ht h'.symm
    rw [if_neg hne] at hadv2
    obtain ⟨g', hs⟩ := step_child_err g1 h sp 1#usize 2#usize hat1.depth (by simp) (by simp) _ hat1.alg
      _ _ hadv2
    have herr := prim_err g1 h sp 2#usize pc _ g' hs
    exact ⟨.Err .Shape, _, fold_app_err _ _ g g' (.Err .Shape) (by simp) (by rw [fold_app_ok _ _ g g1 h1, herr]), by simp⟩

/-- RFC 5915 Section 3 with RFC 5480 Section 2.2: `[1] publicKey`, a BIT STRING
holding the ECPoint, checked against the key's curve. -/
theorem run_pubkey_ec (g : keys.Get) (P : keys.Frame) (hat : At g P)
    (hk : P.kind = .EcPrivateKey) (hn : P.next = 2#usize ∨ P.next = 3#usize) (hw : P.curve_len.val ≤ 1000)
    (hc : Hdr) (htc : hc.tag = ctx 1#u32 true) (h : Hdr) (ht : h.tag = univ 3#u32)
    (sp : Span) (bc : List UInt8) (hl : bc.length ≤ Usize.max) :
    ∃ f r g', ReadFrom (fresh .Bits 0#usize) (bc.map octet) f ∧
      (wrapEvents hc h sp bc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ (keys.Frame.finish f = ok (.Ok ()) ∧
        keys.point_length P.curve_len f.second = ok (.Ok f.length))) ∧
      (r = .Ok () → ∃ fs, At g' { P with next := 4#usize, fields := fs }) := by
  have hadv : keys.Frame.advance_tag P hc.tag =
      ok (.Ok (.PublicKey, 3#usize), { P with next := 4#usize }) := by
    have hne : hc.tag ≠ ctx 0#u32 true := by rw [htc]; decide
    rcases hn with hn | hn
    · rw [adv_ec2 _ _ hk hn, if_neg hne, finish_tag_eq _ _ _ _ 4#usize (by simp)]
      simp [kindTag, htc]
    · rw [adv_ec3 _ _ hk hn, finish_tag_eq _ _ _ _ 4#usize (by simp)]
      simp [kindTag, htc]
  have he := event_child g hc sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) P
    hat.frame _ _ _ hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g with frames := (g.frames.set 0#usize { P with next := 4#usize }).set 1#usize (fresh .PublicKey 3#usize), depth := 2#usize, done := false } := ⟨_, rfl⟩
  have hs1 : step (.Ok (), g) (.More (.Header hc sp 1#usize), none) = ok (.Ok (), g1) := by
    simp [step, he, hg1]
  have hat1 : AtAlg g1 { P with next := 4#usize } (fresh .PublicKey 3#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len],
      by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  have h1 : [((.More (.Header hc sp 1#usize), none) : Ev)].foldlM step (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one, hs1]
  have hadv2 : keys.Frame.advance_tag (fresh .PublicKey 3#usize) h.tag =
      ok (.Ok (.Bits, 0#usize), { fresh .PublicKey 3#usize with next := 1#usize }) := by
    rw [adv_pk0 _ _ rfl rfl, finish_tag_eq _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g1 h sp (bc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
    (by simp) hat1.depth hat1.done _ hat1.alg .Bits 0#usize _ hadv2 (by decide) (by simpa using hl)
  have hfk : f.kind = .Bits := hrf.kind
  have hpar : ({ g1 with frames := (g1.frames.set 1#usize { fresh .PublicKey 3#usize with next := 1#usize }).set 2#usize f, depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { fresh .PublicKey 3#usize with next := 1#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_bits _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk rfl
  have hA : ∀ r g', (primEvents h sp 2#usize bc).foldlM step (.Ok (), g1) = ok (r, g') →
      ([((.More (.Header hc sp 1#usize), none) : Ev)] ++ primEvents h sp 2#usize bc).foldlM step (.Ok (), g) =
        ok (r, g') := by
    intro r g' hh; rw [fold_app_ok _ _ g g1 h1, hh]
  have hfin := finish_bits f hfk
  obtain ⟨x, hx, -⟩ := point_length_spec P.curve_len f.second hw
  unfold wrapEvents
  by_cases hb : f.length.val < 2 ∨ f.first.val ≠ 0
  · rw [if_pos hb] at hfin
    have hrun' := hrun (.Err .Bits) (.Ok f) g1 hfin (fun h => absurd h (by simp))
    refine ⟨f, .Err .Bits, _, hrf, fold_app_err _ _ g _ (.Err .Bits) (by simp) (hA _ _ hrun'),
      ⟨fun h => absurd h (by simp), fun ⟨h, _⟩ => by rw [hfin] at h; simp at h⟩, fun h => absurd h (by simp)⟩
  · rw [if_neg hb] at hfin
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    have hat2' := at_alg_after g1 _ _ { fresh .PublicKey 3#usize with next := 1#usize } f f hat1
      (fun q => { q with fields := fs, first := f.second, length := f.length })
    obtain ⟨g2, hrun2, hat2⟩ : ∃ g2, (primEvents h sp 2#usize bc).foldlM step (.Ok (), g1) = ok (.Ok (), g2) ∧
        AtAlg g2 { P with next := 4#usize }
          { fresh .PublicKey 3#usize with next := 1#usize, fields := fs, first := f.second, length := f.length } :=
      ⟨_, hrun', hat2'⟩
    have hA2 := hA _ _ hrun2
    have hfin2 := finish_one { fresh .PublicKey 3#usize with next := 1#usize, fields := fs, first := f.second, length := f.length } (Or.inr rfl)
    have h11 : (1#usize : Usize).val = 1 := by simp
    simp only [h11, ↓reduceIte] at hfin2
    obtain ⟨fs2, hfc2⟩ := fc_pubkey_ec { g2 with depth := 1#usize } sp 0#usize 1#usize (by simp) (by simp)
      { P with next := 4#usize } { fresh .PublicKey 3#usize with next := 1#usize, fields := fs, first := f.second, length := f.length }
      hat2.key (by simp [fresh]) rfl (by simp [hk]) x hx
    cases x with
    | Ok wanted =>
      by_cases hwl : f.length = wanted
      · subst hwl
        simp only [eq_self_iff_true, if_true] at hfc2
        have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
          hfin2 _ _ (fun _ => hfc2)
        obtain ⟨g3, hs3, hat3⟩ : ∃ g3, step (.Ok (), g2) (.More (.End hc.tag sp 1#usize), none) = ok (.Ok (), g3) ∧
            At g3 { P with next := 4#usize, fields := fs2 } :=
          ⟨_, he2, rfl, rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
        refine ⟨f, .Ok (), g3, hrf, by rw [fold_app_ok _ _ g _ hA2, fold_one, hs3],
          ⟨fun _ => ⟨hfin, by rw [hx]⟩, fun _ => rfl⟩, fun _ => ⟨fs2, hat3⟩⟩
      · simp only [hwl, ↓reduceIte] at hfc2
        have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
          hfin2 _ _ (fun _ => hfc2)
        refine ⟨f, .Err .Length, _, hrf, by rw [fold_app_ok _ _ g _ hA2, fold_one, he2],
          ⟨fun h => absurd h (by simp), fun ⟨_, h⟩ => ?_⟩, fun h => absurd h (by simp)⟩
        rw [hx] at h; simp at h; exact absurd h.symm hwl
    | Err e =>
      have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
        hfin2 _ _ (fun _ => hfc2)
      refine ⟨f, .Err e, _, hrf, by rw [fold_app_ok _ _ g _ hA2, fold_one, he2],
        ⟨fun h => absurd h (by simp), fun ⟨_, h⟩ => by rw [hx] at h; simp at h⟩, fun h => absurd h (by simp)⟩

/-- RFC 5915 Section 3 for a stand-alone ECPrivateKey: what `Keys.EcKeyMust`
requires and the one check of `Keys.EcKeyMay` this parser makes. -/
theorem ec_rules (km : Keys.KeyMath) (k : Keys.EcPrivateKey) :
    ((∀ e, ¬ Keys.EcKeyMust .standalone k e) ∧ ¬ Keys.EcKeyMay km .standalone k .unsupportedCurve) ↔
      (k.version = 1 ∧ ∃ c, Keys.curveOfParams k.parameters = some c ∧
        k.privateKey.length = c.privateKeyLength ∧
        ∀ bits, k.publicKey = some bits → ∀ e, ¬ Keys.EcPublicMust (some c) bits e) := by
  constructor
  · rintro ⟨hm, hy⟩
    have hv := hm .unsupportedVersion
    simp only [Keys.EcKeyMust, not_not] at hv
    have hmiss := hm .missingParameters
    simp only [Keys.EcKeyMust, true_or, and_true] at hmiss
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hmiss
    have halg := hm .algorithmParameters
    simp only [Keys.EcKeyMust, hp, Option.some.injEq, exists_eq_left', not_not] at halg
    obtain ⟨o, ho⟩ := halg
    have hc : ∃ c, Keys.curveOfParams k.parameters = some c := by
      by_contra hno
      apply hy
      simp only [Keys.EcKeyMay, Keys.ecKeyParams, hp]
      refine ⟨p, o, rfl, ho, fun c hco => hno ⟨c, ?_⟩⟩
      subst hco
      rw [hp]; exact Keys.curveOfParams_of_oid ho
    obtain ⟨c, hcc⟩ := hc
    refine ⟨hv, c, hcc, ?_, fun bits hb e he => ?_⟩
    · have := hm .privateKeyLength
      simp only [Keys.EcKeyMust, Keys.ecKeyCurve, Keys.ecKeyParams, hp, not_exists, not_and, not_not] at this
      rw [← hp] at this
      exact this c hcc
    · cases e <;> simp only [Keys.EcPublicMust] at he
      have := hm .publicKeyFormat
      simp only [Keys.EcKeyMust, Keys.ecKeyCurve, Keys.ecKeyParams, hp, not_exists, not_and] at this
      rw [← hp, hcc] at this
      exact this bits hb he
  · rintro ⟨hv, c, hcc, hlen, hpub⟩
    obtain ⟨p, hp, hpo⟩ := Keys.curveOfParams_some hcc
    obtain ⟨v, pk, params, pub⟩ := k
    simp only at hv hlen hpub hp hcc ⊢
    subst hp
    refine ⟨fun e he => ?_, fun hy => ?_⟩
    · cases e <;> simp only [Keys.EcKeyMust, Keys.ecKeyCurve, Keys.ecKeyParams, hcc] at he <;> first
        | (obtain ⟨bits, hb, hm⟩ := he; exact hpub bits hb _ hm)
        | exact he hv
        | (obtain ⟨q, hq, hno⟩ := he; injection hq with hq; subst hq; exact hno ⟨_, hpo⟩)
        | (simp at he; done)
        | (obtain ⟨c', hc', hl⟩ := he; simp only [Option.some.injEq] at hc'; subst hc'; exact hl hlen)
        | (obtain ⟨o, ho, -⟩ := he; cases ho; done)
    · simp only [Keys.EcKeyMay, Keys.ecKeyParams] at hy
      exact absurd (Keys.otherNamedCurve_none hy) (by rw [hcc]; simp)

theorem pkl_eq (c : Keys.Curve) : c.privateKeyLength = c.fieldBytes := by
  cases c <;> decide +kernel

theorem curve_other (T : Asn1Spec.Tag) (b : List UInt8) (h : T ≠ ⟨.universal, 6⟩) :
    Keys.curveOfParams (some (.prim T b)) = none := by
  obtain ⟨cl, n⟩ := T
  unfold Keys.curveOfParams
  split
  · rename_i b' heq
    simp only [Option.some.injEq, Asn1Spec.Node.prim.injEq] at heq
    exact absurd heq.1 h
  · rfl

/-- The events of a stand-alone ECPrivateKey. -/
def ecEvents (h0 h1 h2 : Hdr) (sp : Span) (vc pk : List UInt8) (param : Option (Hdr × Hdr × List UInt8))
    (pub : Option (Hdr × Hdr)) (bc : List UInt8) : List Ev :=
  (((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
    primEvents h2 sp 1#usize pk) ++
    (match param with | some hp => wrapEvents hp.1 hp.2.1 sp hp.2.2 | none => [])) ++
    (match pub with | some hq => wrapEvents hq.1 hq.2 sp bc | none => [])) ++
    [((.Last (.End h0.tag sp 0#usize), none) : Ev)]

theorem step_end_root_ec (g : keys.Get) (P : keys.Frame) (hat : At g P) (hk : P.kind = .EcPrivateKey)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    ∃ r g', step (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') ∧
      (r = .Ok () ↔ P.curve_len.val ≠ 0 ∧ P.key_len.val = P.curve_len.val) := by
  obtain ⟨g', h⟩ := step_end_root g t sp hat.depth P hat.frame _ (finish_ec P hk)
  refine ⟨_, g', h, ?_⟩
  split_ifs <;> simp_all

theorem ec_run (g0 : keys.Get) (hg0 : keys.Get.new .EcPrivateKey = ok g0) (km : Keys.KeyMath)
    (h0 h1 h2 : Hdr) (sp : Span) (vc pk bc : List UInt8) (param : Option (Hdr × Hdr × List UInt8))
    (pub : Option (Hdr × Hdr)) (v : Int) (bits : List Bool)
    (ht0 : h0.tag = univ 16#u32 true) (ht1 : h1.tag = univ 2#u32) (ht2 : h2.tag = univ 4#u32)
    (hpc : ∀ hp, param = some hp → hp.1.tag = ctx 0#u32 true ∧ hp.2.1.tag.constructed = false)
    (hpq : ∀ hq, pub = some hq → hq.1.tag = ctx 1#u32 true ∧ hq.2.tag = univ 3#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (hb : pub ≠ none → Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ bc) bits)
    (hlv : vc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max) (hlb : bc.length ≤ Usize.max)
    (hlp : ∀ hp, param = some hp → hp.2.2.length ≤ Usize.max) :
    ∃ r g, (ecEvents h0 h1 h2 sp vc pk param pub bc).foldlM step (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔
        ((∀ e, ¬ Keys.EcKeyMust .standalone ⟨v, pk, param.map (fun hp => .prim (specTag hp.2.1.tag) hp.2.2),
            pub.map (fun _ => bits)⟩ e) ∧
          ¬ Keys.EcKeyMay km .standalone ⟨v, pk, param.map (fun hp => .prim (specTag hp.2.1.tag) hp.2.2),
            pub.map (fun _ => bits)⟩ .unsupportedCurve)) := by
  rw [ec_rules]
  simp only
  obtain ⟨g0', hg0', hroot, hframes, hdepth⟩ := get_new .EcPrivateKey
  have hge : g0 = g0' := by rw [hg0'] at hg0; simpa using hg0.symm
  subst hge
  have ht : kindTag g0.root = some h0.tag := by rw [hroot, ht0]; rfl
  have he1 := event_root g0 h0 sp false hdepth ht (by rw [hroot]; decide)
  simp only [Bool.false_eq_true, ite_false] at he1
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g0 with frames := Std.Array.set g0.frames 0#usize (fresh g0.root 0#usize), depth := 1#usize, done := false } := ⟨_, rfl⟩
  have hH : [((.More (.Header h0 sp 0#usize), none) : Ev)].foldlM step (.Ok (), g0) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [step, he1, hg1]
  have hat1 : At g1 (fresh .EcPrivateKey 0#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, hroot, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  obtain ⟨r1, g2, hV, hr1iff, hst1⟩ := run_version_ec g1 _ hat1 rfl rfl h1 ht1 sp vc v hv hlv
  unfold ecEvents
  by_cases hr1 : r1 = .Ok ()
  · obtain ⟨fs1, ver, hat2⟩ := hst1 hr1
    subst hr1
    have hv1 := hr1iff.mp rfl
    have hHV := fold_app_ok _ (primEvents h1 sp 1#usize vc) g0 g1 hH
    rw [hV] at hHV
    obtain ⟨g3, fs2, kl, hK, hkl, hat3⟩ := run_privkey_ec g2 _ hat2 rfl rfl h2 ht2 sp pk hlk
    have hHVK := fold_app_ok _ (primEvents h2 sp 1#usize pk) g0 g2 hHV
    rw [hK] at hHVK
    -- the parameters
    cases param with
    | none =>
      -- no curve: RFC 5915 requires the parameters, and the parser refuses the key at its end
      have hno : ¬ ∃ c, Keys.curveOfParams (none : Option Asn1Spec.Node) = some c := by simp [Keys.curveOfParams]
      have hHVKP : ((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
          primEvents h2 sp 1#usize pk) ++ []).foldlM step (.Ok (), g0) = ok (.Ok (), g3) := by
        rw [List.append_nil]; exact hHVK
      cases pub with
      | none =>
        obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec g3 _ hat3 rfl h0.tag sp
        refine ⟨r5, g5, by rw [fold_app_ok _ _ g0 g3 (by rw [fold_app_ok _ _ g0 g3 hHVKP]; rfl), fold_one, hE], ?_⟩
        refine ⟨fun h => ?_, fun h => absurd h.2 (by rintro ⟨c, hc, -⟩; exact hno ⟨c, hc⟩)⟩
        have := (hr5.mp h).1; simp [fresh] at this
      | some hq =>
        obtain ⟨htc, ht7⟩ := hpq hq rfl
        obtain ⟨f, r4, g4, hrf, hPK, hr4iff, hst4⟩ := run_pubkey_ec g3 _ hat3 rfl (Or.inl rfl) (by simp [fresh])
          hq.1 htc hq.2 ht7 sp bc hlb
        by_cases hr4 : r4 = .Ok ()
        · obtain ⟨fs4, hat4⟩ := hst4 hr4
          subst hr4
          obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec g4 _ hat4 rfl h0.tag sp
          refine ⟨r5, g5, by rw [fold_app_ok _ _ g0 g4 (by rw [fold_app_ok _ _ g0 g3 hHVKP]; exact hPK), fold_one, hE], ?_⟩
          refine ⟨fun h => ?_, fun h => absurd h.2 (by rintro ⟨c, hc, -⟩; exact hno ⟨c, hc⟩)⟩
          have := (hr5.mp h).1; simp [fresh] at this
        · refine ⟨r4, g4, fold_app_err _ _ g0 g4 r4 hr4 (by rw [fold_app_ok _ _ g0 g3 hHVKP]; exact hPK), ?_⟩
          exact ⟨fun h => absurd h hr4, fun h => absurd h.2 (by rintro ⟨c, hc, -⟩; exact hno ⟨c, hc⟩)⟩
    | some hp =>
      obtain ⟨hc, h4, pc⟩ := hp
      obtain ⟨htc, hcon⟩ := hpc _ rfl
      simp only at htc hcon
      obtain ⟨r3, g4, hP, hout3⟩ := run_params_ec g3 _ hat3 rfl rfl hc htc h4 sp pc (hlp _ rfl)
      have e6 := spec_tag_univ h4.tag hcon 6#u32
      simp only [Option.map_some]
      by_cases ht6 : h4.tag = univ 6#u32
      · simp only [if_pos ht6] at hout3
        have hs6 : specTag h4.tag = ⟨.universal, 6⟩ := e6.mpr ht6
        rw [hs6]
        cases hcw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
        | Err e =>
          rw [hcw] at hout3
          have hno : ¬ ∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c := by
            rw [curve_width_of, hcw]; simp
          refine ⟨r3, g4, fold_app_err _ _ g0 g4 r3 hout3 (fold_app_err _ _ g0 g4 r3 hout3
            (by rw [fold_app_ok _ _ g0 g3 hHVK]; exact hP)), ?_⟩
          simp only [hout3, false_iff]
          rintro ⟨-, c, hc', -⟩; exact hno ⟨c, hc'⟩
        | Ok w =>
          rw [hcw] at hout3
          obtain ⟨hr3, fs3, hat4⟩ := hout3
          subst hr3
          obtain ⟨c, hcc, hwv⟩ := curve_width_val pc w hcw
          have hHVKP := fold_app_ok _ (wrapEvents hc h4 sp pc) g0 g3 hHVK
          rw [hP] at hHVKP
          have hfb : c.fieldBytes ≤ 66 := by cases c <;> decide
          have hfb0 : 0 < c.fieldBytes := by cases c <;> decide
          cases pub with
          | none =>
            obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec g4 _ hat4 rfl h0.tag sp
            refine ⟨r5, g5, by rw [fold_app_ok _ _ g0 g4 (by rw [fold_app_ok _ _ g0 g4 hHVKP]; rfl), fold_one, hE], ?_⟩
            simp only at hr5
            rw [hr5]
            constructor
            · rintro ⟨-, hk⟩
              refine ⟨hv1, c, hcc, ?_, fun bits' h' => by simp at h'⟩
              rw [pkl_eq, ← hwv, ← hkl]; exact hk
            · rintro ⟨-, c', hcc', hl, -⟩
              rw [hcc] at hcc'; cases hcc'
              refine ⟨by omega, ?_⟩
              rw [hkl, hwv, hl, pkl_eq]
          | some hq =>
            obtain ⟨htc5, ht7⟩ := hpq hq rfl
            obtain ⟨f, r6, g6, hrf, hPK, hr6iff, hst6⟩ := run_pubkey_ec g4 _ hat4 rfl (Or.inr rfl) (by simp; omega)
              hq.1 htc5 hq.2 ht7 sp bc hlb
            have hpc' : (keys.Frame.finish f = ok (.Ok ()) ∧ keys.point_length w f.second = ok (.Ok f.length)) ↔
                ∀ e, ¬ Keys.EcPublicMust (some c) bits e := by
              have hr := read_of _ _ _ _ hrf
              cases hb (by simp) with
              | prim hc' => exact point_core (Or.inl rfl) hr hc' c w hwv
            simp only at hr6iff
            rw [hpc'] at hr6iff
            by_cases hr6 : r6 = .Ok ()
            · obtain ⟨fs6, hat6⟩ := hst6 hr6
              have hpm := hr6iff.mp hr6
              subst hr6
              obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec g6 _ hat6 rfl h0.tag sp
              refine ⟨r5, g5, by rw [fold_app_ok _ _ g0 g6 (by rw [fold_app_ok _ _ g0 g4 hHVKP]; exact hPK), fold_one, hE], ?_⟩
              simp only at hr5
              rw [hr5]
              constructor
              · rintro ⟨-, hk⟩
                refine ⟨hv1, c, hcc, ?_, fun bits' h' => ?_⟩
                · rw [pkl_eq, ← hwv, ← hkl]; exact hk
                · simp only [Option.map_some, Option.some.injEq] at h'; subst h'; exact hpm
              · rintro ⟨-, c', hcc', hl, -⟩
                rw [hcc] at hcc'; cases hcc'
                refine ⟨by omega, ?_⟩
                rw [hkl, hwv, hl, pkl_eq]
            · refine ⟨r6, g6, fold_app_err _ _ g0 g6 r6 hr6 (by rw [fold_app_ok _ _ g0 g4 hHVKP]; exact hPK), ?_⟩
              simp only [hr6, false_iff]
              rintro ⟨-, c', hcc', -, hpub'⟩
              rw [hcc] at hcc'; cases hcc'
              exact hr6 (hr6iff.mpr (hpub' bits (by simp)))
      · simp only [if_neg ht6] at hout3
        have hn6 : specTag h4.tag ≠ ⟨.universal, 6⟩ := fun h' => ht6 (e6.mp h')
        refine ⟨r3, g4, fold_app_err _ _ g0 g4 r3 hout3 (fold_app_err _ _ g0 g4 r3 hout3
          (by rw [fold_app_ok _ _ g0 g3 hHVK]; exact hP)), ?_⟩
        simp only [hout3, false_iff, curve_other _ _ hn6]
        simp
  · refine ⟨r1, g2, ?_, ?_⟩
    · exact fold_app_err _ _ g0 g2 r1 hr1 (fold_app_err _ _ g0 g2 r1 hr1 (fold_app_err _ _ g0 g2 r1 hr1
        (fold_app_err _ _ g0 g2 r1 hr1 (by rw [fold_app_ok _ _ g0 g1 hH, hV]))))
    · simp only [hr1, false_iff]
      exact fun h => hr1 (hr1iff.mpr h.1)

/-- RFC 5915 Section 3 with RFC 5480 Sections 2.1.1 and 2.2: a stand-alone
ECPrivateKey, as the DER parser's events give it to the translated `Get`,
from `Get::new` and through `Get::event` alone: its version `vc`, its
privateKey `pk`, its `[0] parameters` holding one primitive value, if any,
and its `[1] publicKey` holding a BIT STRING `bc`, if any. The parser
accepts exactly when the key breaks no rule of `Keys.EcKeyMust .standalone`
(version 1; namedCurve parameters, which must be there; the privateKey's
length on the curve; the publicKey's point on the curve) and is not on a
curve outside the scope (`Keys.EcKeyMay`, unsupportedCurve). -/
theorem ec_private_key_rfc (h0 h1 h2 : fictionet_proto_asn1.asn1.Header) (sp : fictionet_codec.parse.Span)
    (vc pk bc : Asn1Spec.Bytes)
    (param : Option (fictionet_proto_asn1.asn1.Header × fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
    (pub : Option (fictionet_proto_asn1.asn1.Header × fictionet_proto_asn1.asn1.Header))
    (v : Int) (bits : List Bool) (km : Keys.KeyMath)
    (ht0 : h0.tag = { «class» := .Universal, constructed := true, number := 16#u32 })
    (ht1 : h1.tag = { «class» := .Universal, constructed := false, number := 2#u32 })
    (ht2 : h2.tag = { «class» := .Universal, constructed := false, number := 4#u32 })
    (hpc : ∀ hp, param = some hp →
      hp.1.tag = { «class» := .ContextSpecific, constructed := true, number := 0#u32 } ∧
        hp.2.1.tag.constructed = false)
    (hpq : ∀ hq, pub = some hq →
      hq.1.tag = { «class» := .ContextSpecific, constructed := true, number := 1#u32 } ∧
        hq.2.tag = { «class» := .Universal, constructed := false, number := 3#u32 })
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (hb : pub ≠ none → Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ bc) bits)
    (hlv : vc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max) (hlb : bc.length ≤ Usize.max)
    (hlp : ∀ hp, param = some hp → hp.2.2.length ≤ Usize.max)
    (g0 : keys.Get) (hg0 : keys.Get.new .EcPrivateKey = ok g0) :
    let key : Keys.EcPrivateKey := ⟨v, pk, param.map (fun hp => .prim
      ⟨match hp.2.1.tag.class with
        | .Universal => .universal | .Application => .application
        | .ContextSpecific => .contextSpecific | .Private => .private, hp.2.1.tag.number.val⟩ hp.2.2),
      pub.map (fun _ => bits)⟩
    let cs := fun (c : Asn1Spec.Bytes) =>
      c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sp)),
        some (⟨b.toBitVec⟩ : Std.U8)))
    let prim := fun (h : fictionet_proto_asn1.asn1.Header) (d : Std.Usize) (c : Asn1Spec.Bytes) =>
      (((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h sp d)), (none : Option Std.U8)) :: cs c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h.tag sp d)), (none : Option Std.U8))]
    let wrap := fun (hc h : fictionet_proto_asn1.asn1.Header) (c : Asn1Spec.Bytes) =>
      ([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header hc sp 1#usize)), (none : Option Std.U8))] ++
        prim h 2#usize c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End hc.tag sp 1#usize)), (none : Option Std.U8))]
    ∃ (r : core.result.Result Unit keys.Error) (g : keys.Get), List.foldlM
        (fun (acc : core.result.Result Unit keys.Error × keys.Get)
            (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
          match acc.1 with
          | .Err _ => ok acc
          | .Ok () => do
            let (r, g) ← keys.Get.event acc.2 e.1 e.2
            ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
        (.Ok (), g0)
        ((((([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h0 sp 0#usize)), (none : Option Std.U8))] ++
            prim h1 1#usize vc) ++ prim h2 1#usize pk) ++
          (match param with | some hp => wrap hp.1 hp.2.1 hp.2.2 | none => [])) ++
          (match pub with | some hq => wrap hq.1 hq.2 bc | none => [])) ++
          [((fictionet_codec.parse.Fed.Last (fictionet_proto_asn1.asn1.Event.End h0.tag sp 0#usize)), (none : Option Std.U8))]) =
        ok (r, g) ∧
      (r = .Ok () ↔ ((∀ e, ¬ Keys.EcKeyMust .standalone key e) ∧
        ¬ Keys.EcKeyMay km .standalone key .unsupportedCurve)) := by
  intro key cs prim wrap
  obtain ⟨r, g, hrun, hiff⟩ := ec_run g0 hg0 km h0 h1 h2 sp vc pk bc param pub v bits ht0 ht1 ht2 hpc hpq
    hv hb hlv hlk hlb hlp
  refine ⟨r, g, ?_, hiff⟩
  rw [step_eq]
  have hprim : ∀ h d c, prim h d c = primEvents h sp d c := by
    intro h d c
    simp only [prim, cs, primEvents, contentsEvents, List.map_map]
    rfl
  have hwrap : ∀ hc h c, wrap hc h c = wrapEvents hc h sp c := by
    intro hc h c
    simp only [wrap, wrapEvents, hprim]
  simp only [hprim, hwrap]
  rw [← hrun]
  rcases pub with _ | hq <;> rcases param with _ | hp <;> rfl

/-! ## The RSAPrivateKey (RFC 8017 A.1.2) -/

theorem land_128 (n : Nat) (hn : n < 256) : n &&& 128 = 0 ↔ n < 128 := by
  constructor
  · intro h
    by_contra hge
    have h7 : n.testBit 7 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    have : (n &&& 128).testBit 7 = true := by
      rw [Nat.testBit_and, h7, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow_self]; rfl
    rw [h] at this; simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 7 = i
    · subst hi; rw [Nat.testBit_lt_two_pow (by simpa using h)]; rfl
    · simp [hi]

theorem first_bit (x : U8) : (x &&& 128#u8 != 0#u8) = decide (128 ≤ x.val) := by
  have hx : x.val < 256 := x.hBounds
  have k := land_128 x.val hx
  by_cases h : 128 ≤ x.val
  · have hne : x &&& 128#u8 ≠ 0#u8 := by
      intro he; have := congrArg UScalar.val he
      rw [UScalar.val_and] at this; simp at this; omega
    simp [hne, h]
  · have he : x &&& 128#u8 = 0#u8 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp; omega
    simp [he, h]

theorem finish_integer (f : keys.Frame) (hk : f.kind = .Integer) :
    keys.Frame.finish f = ok (if 128 ≤ f.first.val ∨ f.nonzero = false then .Err .Integer else .Ok ()) := by
  simp only [keys.Frame.finish, hk, lift, bind_ok, first_bit]
  by_cases h1 : 128 ≤ f.first.val <;> cases hn : f.nonzero <;> simp [h1, hn]

theorem be_zero : ∀ (c : List UInt8) (a : Nat), be a c = 0 ↔ a = 0 ∧ ∀ x ∈ c, x = 0
  | [], a => by simp [be]
  | b :: c, a => by
    have := be_zero c (a * 256 + b.toNat)
    simp only [be, List.foldl] at this ⊢
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact UInt8.toNat_inj.mp (by simp; omega)
      · exact h2 x hx
    · rintro ⟨rfl, h2⟩
      have : b = 0 := h2 b (by simp)
      subst this
      exact ⟨by simp, fun x hx => h2 x (by simp [hx])⟩

/-- X.690 8.3: a minimal INTEGER is positive exactly when its first octet
has bit 8 clear and some octet is nonzero. -/
theorem int_positive {c : List UInt8} {i : Int} (hc : Asn1Spec.IntegerContentOk c)
    (ht : Asn1Spec.twosComplement c = i) :
    ((c.headD 0).toNat < 128 ∧ c.any (· != 0)) ↔ 0 < i := by
  obtain ⟨hne, -⟩ := hc
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hlt := be_lt 0 (a :: rest)
  have hbe : Asn1Spec.bigEndian (a :: rest) = be 0 (a :: rest) := rfl
  have hpow : ((2 : Int) ^ (8 * (a :: rest).length)) = ((256 ^ (a :: rest).length : Nat) : Int) := by
    rw [pow_mul]; push_cast; norm_num
  subst ht
  simp only [Asn1Spec.twosComplement, hbe, List.headD_cons]
  by_cases ha : 128 ≤ a.toNat
  · simp only [ha, ↓reduceIte, hpow]
    constructor
    · rintro ⟨h, -⟩; omega
    · intro h; omega
  · simp only [ha, ↓reduceIte, sub_zero]
    have hz := be_zero (a :: rest) 0
    constructor
    · rintro ⟨-, hany⟩
      have : be 0 (a :: rest) ≠ 0 := by
        intro h0
        obtain ⟨x, hx, hx0⟩ := List.any_eq_true.mp hany
        have hx1 := (hz.mp h0).2 x hx
        simp [hx1] at hx0
      omega
    · intro h
      refine ⟨by omega, ?_⟩
      apply List.any_eq_true.mpr
      by_contra hno
      simp only [not_exists, not_and, Bool.not_eq_true, bne_eq_false_iff_eq] at hno
      have : be 0 (a :: rest) = 0 := hz.mpr ⟨rfl, fun x hx => hno x hx⟩
      omega

theorem adv_rsa0 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .RsaPrivateKey)
    (hn : f.next = 0#usize) : keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Version 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_rsa_int (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .RsaPrivateKey)
    (h1 : 1 ≤ f.next.val) (h8 : f.next.val ≤ 8) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Integer f.next := by
  have hle1 : (1#usize : Usize) ≤ f.next := by show (1#usize).val ≤ f.next.val; simpa using h1
  have hle8 : f.next ≤ (8#usize : Usize) := by show f.next.val ≤ (8#usize).val; simpa using h8
  have hc : f.next.val = 1 ∨ f.next.val = 2 ∨ f.next.val = 3 ∨ f.next.val = 4 ∨ f.next.val = 5 ∨
      f.next.val = 6 ∨ f.next.val = 7 ∨ f.next.val = 8 := by omega
  unfold keys.Frame.advance_tag
  rcases hc with h | h | h | h | h | h | h | h <;> simp [h, hk, hle1, hle8]

theorem adv_rsa9 (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .RsaPrivateKey)
    (hn : f.next = 9#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .OtherPrimeInfos 9#usize := by
  have : ¬ f.next ≤ (8#usize : Usize) := by rw [hn]; decide
  simp [keys.Frame.advance_tag, hk, hn, this]

theorem adv_opi_int (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .OtherPrimeInfo)
    (h2 : f.next.val ≤ 2) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Integer f.next := by
  have hle0 : (0#usize : Usize) ≤ f.next := by show (0#usize).val ≤ f.next.val; simp
  have hle2 : f.next ≤ (2#usize : Usize) := by show f.next.val ≤ (2#usize).val; simpa using h2
  have hc : f.next.val = 0 ∨ f.next.val = 1 ∨ f.next.val = 2 := by omega
  unfold keys.Frame.advance_tag
  rcases hc with h | h | h <;> simp [h, hk, hle0, hle2]

theorem adv_opis (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag) (hk : f.kind = .OtherPrimeInfos) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .OtherPrimeInfo 0#usize := by
  unfold keys.Frame.advance_tag
  split <;> simp [hk]

theorem finish_rsa (f : keys.Frame) (hk : f.kind = .RsaPrivateKey) :
    keys.Frame.finish f = ok (if f.next.val < 9 then .Err .Shape
      else if (f.version.val = 1) ≠ (f.next.val = 10) then .Err .Version else .Ok ()) := by
  have hv : (f.version = 1#u8) ↔ f.version.val = 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  have hn : (f.next = 10#usize) ↔ f.next.val = 10 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  by_cases h9 : f.next.val < 9
  · have : f.next < 9#usize := by show f.next.val < (9#usize).val; simpa using h9
    simp [keys.Frame.finish, hk, this, h9]
  · have : ¬ f.next < 9#usize := by intro h; have : f.next.val < 9 := h; omega
    simp only [keys.Frame.finish, hk, this, h9, ↓reduceIte, hv, hn]
    by_cases a : f.version.val = 1 <;> by_cases b : f.next.val = 10 <;> simp [a, b]

theorem finish_opi (f : keys.Frame) (hk : f.kind = .OtherPrimeInfo) :
    keys.Frame.finish f = ok (if f.next.val = 3 then .Ok () else .Err .Shape) := by
  by_cases h : f.next.val = 3 <;> simp [keys.Frame.finish, hk, usize_bne, h]

theorem finish_opis (f : keys.Frame) (hk : f.kind = .OtherPrimeInfos) :
    keys.Frame.finish f = ok (if f.next.val = 0 then .Err .Shape else .Ok ()) := by
  have hn : (f.next = 0#usize) ↔ f.next.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  by_cases h : f.next.val = 0 <;> simp [keys.Frame.finish, hk, hn, h]

/-- The parser after a whole value inside the frame at `p`: the same depth,
the frames below `p` as they were, `P'` at `p`. -/
structure Agree (g g' : keys.Get) (p : Nat) (P' : keys.Frame) : Prop where
  depth : g'.depth = g.depth
  done : g'.done = false
  parent : g'.frames.val[p]? = some P'
  below : ∀ i, i < p → g'.frames.val[i]? = g.frames.val[i]?

theorem agree_trans {g g1 g2 : keys.Get} {p : Nat} {P1 P2 : keys.Frame} (h1 : Agree g g1 p P1)
    (h2 : Agree g1 g2 p P2) : Agree g g2 p P2 :=
  ⟨by rw [h2.depth, h1.depth], h2.done, h2.parent, fun i hi => by rw [h2.below i hi, h1.below i hi]⟩

theorem agree_refl (g : keys.Get) (p : Nat) (P : keys.Frame) (hd : g.done = false)
    (hp : g.frames.val[p]? = some P) : Agree g g p P := ⟨rfl, hd, hp, fun _ _ => rfl⟩

/-- An INTEGER inside the frame at `p`: positive, or the parser refuses it. -/
theorem run_int (g : keys.Get) (h : Hdr) (sp : Span) (c : List UInt8) (i : Int)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) c) i) (hl : c.length ≤ Usize.max)
    (p d d1 : Usize) (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (P : keys.Frame) (hpar : g.frames.val[p.val]? = some P)
    (slot : Usize) (hslot : slot.val < 10) (P1 : keys.Frame)
    (hadv : keys.Frame.advance_tag P h.tag = ok (.Ok (.Integer, slot), P1)) :
    ∃ r g', (primEvents h sp d c).foldlM step (.Ok (), g) = ok (r, g') ∧ (r = .Ok () ↔ 0 < i) ∧
      (r = .Ok () → ∃ fs, Agree g g' p.val { P1 with fields := fs }) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (c.map octet) p d d1 hp hd1 hlt hd hdone P hpar .Integer slot P1
    hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Integer := hrf.kind
  have hfin := finish_integer f hfk
  have hpos : (128 ≤ f.first.val ∨ f.nonzero = false) ↔ ¬ 0 < i := by
    rw [← int_positive hok htw]
    have hf : f.first.val = (c.headD 0).toNat := by
      rw [hrf.first]; cases c <;> simp [octet_val]
    have key : ∀ x : UInt8, (octet x != 0#u8) = (x != 0) := by
      intro x
      by_cases hx : x = 0
      · subst hx; rfl
      · have h1 : octet x ≠ 0#u8 := by
          intro he; apply hx; apply UInt8.toNat_inj.mp
          have := congrArg UScalar.val he; rw [octet_val] at this; simpa using this
        rw [(bne_iff_ne).mpr h1, (bne_iff_ne).mpr hx]
    have hn : f.nonzero = c.any (· != 0) := by
      rw [hrf.nonzero]; simp [fresh, List.any_map, Function.comp_def, key]
    rw [hf, hn]
    generalize c.any (fun x => x != 0) = b
    generalize (c.headD 0).toNat = n
    cases b <;> simp <;> omega
  have hpd : p.val ≠ d.val := by omega
  have hpar1 : ({ g with frames := (g.frames.set p P1).set d f, depth := d } : keys.Get).frames.val[p.val]? = some P1 := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len, hpd]; omega
  obtain ⟨fs, hfc⟩ := fc_plain _ sp p d hp (by omega) _ f hpar1 (by rw [hrf.slot]; simpa [fresh] using hslot)
    (Or.inr (Or.inl hfk))
  by_cases hb : 128 ≤ f.first.val ∨ f.nonzero = false
  · rw [if_pos hb] at hfin
    have hrun' := hrun (.Err .Integer) (.Ok f) g hfin (fun h => absurd h (by simp))
    exact ⟨_, _, hrun', ⟨fun h => absurd h (by simp), fun h => absurd h (hpos.mp hb)⟩, fun h => absurd h (by simp)⟩
  · rw [if_neg hb] at hfin
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    refine ⟨_, _, hrun', ⟨fun _ => by by_contra hh; exact hb (hpos.mpr hh), fun _ => rfl⟩, fun _ => ⟨fs, ?_⟩⟩
    refine ⟨by simp [hd], rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len, hpd]; omega, ?_⟩
    intro j hj
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    split_ifs <;> first | omega | rfl

/-- INTEGERs one after another inside the frame at `p`, whose kind numbers
them from `lo` to `hi`. -/
theorem run_ints (sp : Span) (p d d1 : Usize) (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1)
    (hlt : d1.val < 33) (P : keys.Frame) (lo hi : Nat) (hhi : hi < 10)
    (hadvF : ∀ (fs : Std.Array Span 10#usize) (j : Usize) (h : Hdr), h.tag = univ 2#u32 → lo ≤ j.val → j.val ≤ hi →
      ∃ j1 : Usize, j1.val = j.val + 1 ∧
        keys.Frame.advance_tag { P with next := j, fields := fs } h.tag =
          ok (.Ok (.Integer, j), { P with next := j1, fields := fs })) :
    ∀ (items : List (Hdr × List UInt8)) (values : List Int),
      List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) items values →
      ∀ (g : keys.Get) (fs : Std.Array Span 10#usize) (j : Usize), g.depth = d → g.done = false →
        g.frames.val[p.val]? = some { P with next := j, fields := fs } → lo ≤ j.val →
        j.val + items.length ≤ hi + 1 →
        ∃ r g', (items.flatMap (fun it => primEvents it.1 sp d it.2)).foldlM step (.Ok (), g) = ok (r, g') ∧
          (r = .Ok () ↔ ∀ i ∈ values, 0 < i) ∧
          (r = .Ok () → ∃ fs' j', j'.val = j.val + items.length ∧
            Agree g g' p.val { P with next := j', fields := fs' })
  | [], [], .nil, g, fs, j, _, hdone, hpar, _, _ =>
    ⟨.Ok (), g, rfl, by simp, fun _ => ⟨fs, j, by simp, agree_refl g _ _ hdone hpar⟩⟩
  | it :: items, i :: values, .cons ⟨ht, hv, hl⟩ hrest, g, fs, j, hd, hdone, hpar, hlo, hle => by
    obtain ⟨j1, hj1, hadv⟩ := hadvF fs j it.1 ht hlo (by simp at hle; omega)
    obtain ⟨r1, g1, hrun1, hiff1, hst1⟩ := run_int g it.1 sp it.2 i hv hl p d d1 hp hd1 hlt hd hdone _ hpar j
      (by simp at hle; omega) _ hadv
    simp only [List.flatMap_cons]
    by_cases hr1 : r1 = .Ok ()
    · obtain ⟨fs1, hag1⟩ := hst1 hr1
      subst hr1
      obtain ⟨r2, g2, hrun2, hiff2, hst2⟩ := run_ints sp p d d1 hp hd1 hlt P lo hi hhi hadvF items values hrest g1 fs1
        j1 (by rw [hag1.depth, hd]) hag1.done hag1.parent (by omega) (by simp at hle; omega)
      refine ⟨r2, g2, by rw [fold_app_ok _ _ g g1 hrun1, hrun2], ?_, fun h => ?_⟩
      · rw [hiff2]
        constructor
        · intro h x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hiff1.mp rfl
          · exact h x hx
        · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)
      · obtain ⟨fs2, j2, hj2, hag2⟩ := hst2 h
        exact ⟨fs2, j2, by simp; omega, agree_trans hag1 hag2⟩
    · refine ⟨r1, g1, fold_app_err _ _ g g1 r1 hr1 hrun1, ⟨fun h => absurd h hr1, fun h => ?_⟩, fun h => absurd h hr1⟩
      exact absurd (hiff1.mpr (h i (by simp))) hr1

theorem usize_succ (j : Usize) (hj : j.val ≤ 16) : ∃ j1 : Usize, j1.val = j.val + 1 := by
  obtain ⟨z, -, hzv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := j) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
  exact ⟨z, by scalar_tac⟩

/-- The INTEGERs of an RSAPrivateKey, numbered 1 to 8. -/
theorem rsa_adv (P : keys.Frame) (hk : P.kind = .RsaPrivateKey) (fs : Std.Array Span 10#usize) (j : Usize)
    (h : Hdr) (ht : h.tag = univ 2#u32) (h1 : 1 ≤ j.val) (h8 : j.val ≤ 8) :
    ∃ j1 : Usize, j1.val = j.val + 1 ∧
      keys.Frame.advance_tag { P with next := j, fields := fs } h.tag =
        ok (.Ok (.Integer, j), { P with next := j1, fields := fs }) := by
  obtain ⟨j1, hj1⟩ := usize_succ j (by omega)
  refine ⟨j1, hj1, ?_⟩
  rw [adv_rsa_int _ _ (by simp [hk]) (by simpa using h1) (by simpa using h8)]
  rw [finish_tag_eq _ _ _ _ j1 (by simpa using hj1)]
  simp [kindTag, ht]

/-- The INTEGERs of an OtherPrimeInfo, numbered 0 to 2. -/
theorem opi_adv (P : keys.Frame) (hk : P.kind = .OtherPrimeInfo) (fs : Std.Array Span 10#usize) (j : Usize)
    (h : Hdr) (ht : h.tag = univ 2#u32) (h0 : 0 ≤ j.val) (h2 : j.val ≤ 2) :
    ∃ j1 : Usize, j1.val = j.val + 1 ∧
      keys.Frame.advance_tag { P with next := j, fields := fs } h.tag =
        ok (.Ok (.Integer, j), { P with next := j1, fields := fs }) := by
  obtain ⟨j1, hj1⟩ := usize_succ j (by omega)
  refine ⟨j1, hj1, ?_⟩
  rw [adv_opi_int _ _ (by simp [hk]) (by simpa using h2)]
  rw [finish_tag_eq _ _ _ _ j1 (by simpa using hj1)]
  simp [kindTag, ht]

/-- The events of one OtherPrimeInfo at depth 2. -/
def opiEvents (ho : Hdr) (sp : Span) (ints : List (Hdr × List UInt8)) : List Ev :=
  ([((.More (.Header ho sp 2#usize), none) : Ev)] ++ ints.flatMap (fun it => primEvents it.1 sp 3#usize it.2)) ++
    [((.More (.End ho.tag sp 2#usize), none) : Ev)]

/-- One OtherPrimeInfo inside otherPrimeInfos (frame `S` at 1): its three
INTEGERs positive, or the parser refuses it. -/
theorem run_opi (g : keys.Get) (S : keys.Frame) (hS : S.kind = .OtherPrimeInfos)
    (hd : g.depth = 2#usize) (_hdone : g.done = false) (hpar : g.frames.val[1]? = some S)
    (ho : Hdr) (hto : ho.tag = univ 16#u32 true) (sp : Span) (ints : List (Hdr × List UInt8)) (o : Keys.OtherPrimeInfo)
    (hints : List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ints
      [o.prime, o.exponent, o.coefficient]) :
    ∃ r g', (opiEvents ho sp ints).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient) ∧
      (r = .Ok () → ∃ fs, Agree g g' 1 { S with next := 1#usize, fields := fs }) := by
  have hadv : keys.Frame.advance_tag S ho.tag =
      ok (.Ok (.OtherPrimeInfo, 0#usize), { S with next := 1#usize }) := by
    rw [adv_opis _ _ hS, finish_tag_eq _ _ _ _ 1#usize (by simp)]
    simp [kindTag, hto]
  have he := event_child g ho sp 1#usize 2#usize 3#usize hd (by simp) (by simp) (by simp) S hpar _ _ _ hadv
    (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g with frames := (g.frames.set 1#usize { S with next := 1#usize }).set 2#usize (fresh .OtherPrimeInfo 0#usize), depth := 3#usize, done := false } := ⟨_, rfl⟩
  have h1 : [((.More (.Header ho sp 2#usize), none) : Ev)].foldlM step (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [step, he, hg1]
  have hlen3 : ints.length = 3 := by have := hints.length_eq; simpa using this
  obtain ⟨r2, g2, hrun2, hiff2, hst2⟩ := run_ints sp 2#usize 3#usize 4#usize (by simp) (by simp) (by simp)
    (fresh .OtherPrimeInfo 0#usize) 0 2 (by decide)
    (fun fs j h ht h0 h2 => opi_adv _ rfl fs j h ht h0 h2) ints _ hints g1
    (fresh .OtherPrimeInfo 0#usize).fields 0#usize (by rw [hg1]) (by rw [hg1])
    (by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]; rfl) (by simp) (by simp [hlen3])
  unfold opiEvents
  have hpos : (∀ i ∈ [o.prime, o.exponent, o.coefficient], 0 < i) ↔
      (0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient) := by simp
  by_cases hr2 : r2 = .Ok ()
  · obtain ⟨fs2, j2, hj2, hag2⟩ := hst2 hr2
    subst hr2
    have hp1 := hiff2.mp rfl
    -- the end of the OtherPrimeInfo
    have hO : g2.frames.val[2]? = some { fresh .OtherPrimeInfo 0#usize with next := j2, fields := fs2 } :=
      hag2.parent
    have hfin := finish_opi { fresh .OtherPrimeInfo 0#usize with next := j2, fields := fs2 } rfl
    have hj3 : j2.val = 3 := by simp [hlen3] at hj2; omega
    simp only [hj3, ↓reduceIte] at hfin
    have hS1 : ({ g2 with depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { S with next := 1#usize } := by
      have := hag2.below 1 (by decide)
      have h11 : (1#usize : Usize).val = 1 := by simp
      simp only [h11] at this ⊢
      rw [this]; simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs3, hfc3⟩ := fc_plain _ sp 1#usize 2#usize (by simp) (by simp) _
      { fresh .OtherPrimeInfo 0#usize with next := j2, fields := fs2 } hS1 (by simp [fresh])
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hd2 : g2.depth = 3#usize := by rw [hag2.depth, hg1]
    have he3 := step_end_child g2 ho.tag sp 2#usize 3#usize hd2 (by simp) (by simp) (by simp) _ hO _ hfin _ _
      (fun _ => hfc3)
    obtain ⟨g3, hs3, hag3⟩ : ∃ g3, step (.Ok (), g2) (.More (.End ho.tag sp 2#usize), none) = ok (.Ok (), g3) ∧
        Agree g g3 1 { S with next := 1#usize, fields := fs3 } := by
      refine ⟨_, he3, ⟨by simp [hd], rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len], ?_⟩⟩
      intro i hi
      have : i = 0 := by omega
      subst this
      have h0 := hag2.below 0 (by decide)
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len] at h0 ⊢
      rw [h0]; simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]
    exact ⟨_, _, by rw [fold_app_ok _ _ g g2 (by rw [fold_app_ok _ _ g g1 h1, hrun2]), fold_one, hs3],
      ⟨fun _ => hpos.mp hp1, fun _ => rfl⟩, fun _ => ⟨fs3, hag3⟩⟩
  · refine ⟨r2, g2, fold_app_err _ _ g g2 r2 hr2 (by rw [fold_app_ok _ _ g g1 h1, hrun2]),
      ⟨fun h => absurd h hr2, fun h => absurd (hiff2.mpr (hpos.mpr h)) hr2⟩, fun h => absurd h hr2⟩

/-- The shape of the INTEGERs of one OtherPrimeInfo. -/
def OpiItem (it : Hdr × List (Hdr × List UInt8)) (o : Keys.OtherPrimeInfo) : Prop :=
  it.1.tag = univ 16#u32 true ∧
    List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
      Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) it.2
      [o.prime, o.exponent, o.coefficient]

/-- OtherPrimeInfos one after another inside otherPrimeInfos (frame at 1). -/
theorem run_opi_list (sp : Span) :
    ∀ (items : List (Hdr × List (Hdr × List UInt8))) (os : List Keys.OtherPrimeInfo),
      List.Forall₂ OpiItem items os →
      ∀ (g : keys.Get) (n : Usize) (fs : Std.Array Span 10#usize), g.depth = 2#usize → g.done = false →
        g.frames.val[1]? = some { fresh .OtherPrimeInfos 9#usize with next := n, fields := fs } →
        ∃ r g', (items.flatMap (fun it => opiEvents it.1 sp it.2)).foldlM step (.Ok (), g) = ok (r, g') ∧
          (r = .Ok () ↔ ∀ o ∈ os, 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient) ∧
          (r = .Ok () → ∃ fs', Agree g g' 1
            { fresh .OtherPrimeInfos 9#usize with next := if items = [] then n else 1#usize, fields := fs' })
  | [], [], .nil, g, n, fs, _, hdone, hpar =>
    ⟨.Ok (), g, rfl, by simp, fun _ => ⟨fs, by simpa using agree_refl g 1 _ hdone hpar⟩⟩
  | it :: items, o :: os, .cons ⟨hto, hints⟩ hrest, g, n, fs, hd, hdone, hpar => by
    obtain ⟨r1, g1, hrun1, hiff1, hst1⟩ := run_opi g _ rfl hd hdone hpar it.1 hto sp it.2 o hints
    simp only [List.flatMap_cons]
    by_cases hr1 : r1 = .Ok ()
    · obtain ⟨fs1, hag1⟩ := hst1 hr1
      subst hr1
      obtain ⟨r2, g2, hrun2, hiff2, hst2⟩ := run_opi_list sp items os hrest g1 1#usize fs1 (by rw [hag1.depth, hd])
        hag1.done hag1.parent
      refine ⟨r2, g2, by rw [fold_app_ok _ _ g g1 hrun1, hrun2], ?_, fun h => ?_⟩
      · rw [hiff2]
        constructor
        · intro h x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hiff1.mp rfl
          · exact h x hx
        · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)
      · obtain ⟨fs2, hag2⟩ := hst2 h
        refine ⟨fs2, ?_⟩
        have := agree_trans hag1 hag2
        simpa using this
    · refine ⟨r1, g1, fold_app_err _ _ g g1 r1 hr1 hrun1, ⟨fun h => absurd h hr1, fun h => ?_⟩, fun h => absurd h hr1⟩
      exact absurd (hiff1.mpr (h o (by simp))) hr1

/-- The events of otherPrimeInfos at depth 1. -/
def opisEvents (hs : Hdr) (sp : Span) (items : List (Hdr × List (Hdr × List UInt8))) : List Ev :=
  ([((.More (.Header hs sp 1#usize), none) : Ev)] ++ items.flatMap (fun it => opiEvents it.1 sp it.2)) ++
    [((.More (.End hs.tag sp 1#usize), none) : Ev)]

/-- RFC 8017 A.1.2: `otherPrimeInfos OtherPrimeInfos OPTIONAL`, a
`SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo`. -/
theorem run_opis (g : keys.Get) (R : keys.Frame) (hat : At g R) (hk : R.kind = .RsaPrivateKey)
    (hn : R.next = 9#usize) (hs : Hdr) (hts : hs.tag = univ 16#u32 true) (sp : Span)
    (items : List (Hdr × List (Hdr × List UInt8))) (os : List Keys.OtherPrimeInfo)
    (hitems : List.Forall₂ OpiItem items os) :
    ∃ r g', (opisEvents hs sp items).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ os ≠ [] ∧ ∀ o ∈ os, 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient) ∧
      (r = .Ok () → ∃ fs, At g' { R with next := 10#usize, fields := fs }) := by
  have hadv : keys.Frame.advance_tag R hs.tag =
      ok (.Ok (.OtherPrimeInfos, 9#usize), { R with next := 10#usize }) := by
    rw [adv_rsa9 _ _ hk hn, finish_tag_eq _ _ _ _ 10#usize (by simp)]
    simp [kindTag, hts]
  have he := event_child g hs sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) R hat.frame _ _ _
    hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g with frames := (g.frames.set 0#usize { R with next := 10#usize }).set 1#usize (fresh .OtherPrimeInfos 9#usize), depth := 2#usize, done := false } := ⟨_, rfl⟩
  have h1 : [((.More (.Header hs sp 1#usize), none) : Ev)].foldlM step (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [step, he, hg1]
  obtain ⟨r2, g2, hrun2, hiff2, hst2⟩ := run_opi_list sp items os hitems g1 0#usize (fresh .OtherPrimeInfos 9#usize).fields
    (by rw [hg1]) (by rw [hg1]) (by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]; rfl)
  have hlen := hitems.length_eq
  unfold opisEvents
  by_cases hr2 : r2 = .Ok ()
  · obtain ⟨fs2, hag2⟩ := hst2 hr2
    subst hr2
    have hall := hiff2.mp rfl
    have hfin := finish_opis { fresh .OtherPrimeInfos 9#usize with next := if items = [] then 0#usize else 1#usize, fields := fs2 } rfl
    have hR : ({ g2 with depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { R with next := 10#usize } := by
      have := hag2.below 0 (by decide)
      have h00 : (0#usize : Usize).val = 0 := by simp
      simp only [h00] at this ⊢
      rw [this]; simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs3, hfc3⟩ := fc_plain _ sp 0#usize 1#usize (by simp) (by simp) _
      { fresh .OtherPrimeInfos 9#usize with next := if items = [] then 0#usize else 1#usize, fields := fs2 } hR
      (by simp [fresh]) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hd2 : g2.depth = 2#usize := by rw [hag2.depth, hg1]
    by_cases he0 : items = []
    · subst he0
      have hos : os = [] := by cases os <;> simp_all
      simp only [↓reduceIte] at hfin
      have h00 : (0#usize : Usize).val = 0 := by simp
      simp only [h00, ↓reduceIte] at hfin
      have he3 := step_end_child g2 hs.tag sp 1#usize 2#usize hd2 (by simp) (by simp) (by simp) _ hag2.parent _ hfin
        (.Ok { fresh .OtherPrimeInfos 9#usize with next := 0#usize, fields := fs2 }) g2 (fun h => absurd h (by simp))
      refine ⟨_, _, by rw [fold_app_ok _ _ g g2 (by rw [fold_app_ok _ _ g g1 h1, hrun2]), fold_one, he3],
        ⟨fun h => absurd h (by simp), fun h => absurd hos h.1⟩, fun h => absurd h (by simp)⟩
    · simp only [he0, ↓reduceIte] at hfin hag2 hfc3
      have h11 : (1#usize : Usize).val = 1 := by simp
      simp only [h11] at hfin
      simp only [show ¬ (1 = 0) from by omega, ↓reduceIte] at hfin
      have he3 := step_end_child g2 hs.tag sp 1#usize 2#usize hd2 (by simp) (by simp) (by simp) _ hag2.parent _ hfin
        _ _ (fun _ => hfc3)
      have hos : os ≠ [] := by intro h; subst h; cases items <;> simp_all
      obtain ⟨g3, hs3, hat3⟩ : ∃ g3, step (.Ok (), g2) (.More (.End hs.tag sp 1#usize), none) = ok (.Ok (), g3) ∧
          At g3 { R with next := 10#usize, fields := fs3 } :=
        ⟨_, he3, rfl, rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
      exact ⟨_, _, by rw [fold_app_ok _ _ g g2 (by rw [fold_app_ok _ _ g g1 h1, hrun2]), fold_one, hs3],
        ⟨fun _ => ⟨hos, hall⟩, fun _ => rfl⟩, fun _ => ⟨fs3, hat3⟩⟩
  · refine ⟨r2, g2, fold_app_err _ _ g g2 r2 hr2 (by rw [fold_app_ok _ _ g g1 h1, hrun2]),
      ⟨fun h => absurd h hr2, fun h => absurd (hiff2.mpr h.2) hr2⟩, fun h => absurd h hr2⟩

/-- RFC 8017 A.1.2: the version of an RSAPrivateKey, `INTEGER { two-prime(0), multi(1) }`. -/
theorem run_version_rsa (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .RsaPrivateKey) (hn : parent.next = 0#usize) (h : Hdr) (ht : h.tag = univ 2#u32)
    (sp : Span) (vc : List UInt8) (v : Int) (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (hl : vc.length ≤ Usize.max) :
    ∃ r g', (primEvents h sp 1#usize vc).foldlM step (.Ok (), g) = ok (r, g') ∧
      (r = .Ok () ↔ (v = 0 ∨ v = 1)) ∧
      (r = .Ok () → ∃ fs ver, (ver.val : Int) = v ∧
        At g' { parent with next := 1#usize, version := ver, fields := fs }) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Version, 0#usize), { parent with next := 1#usize }) := by
    rw [adv_rsa0 _ _ hk hn, finish_tag_eq _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (vc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Version 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Version := hrf.kind
  have hlen : f.length.val = vc.length := by rw [hrf.length]; simp
  have hfirst : f.first = (vc.map octet).headD 0#u8 := hrf.first
  have hfin := finish_version f hfk
  have hcond : (f.length.val = 1 ∧ f.first.val ≤ 1) ↔ (v = 0 ∨ v = 1) := by
    rw [← htw, version_contents hok, hlen]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [hfirst] at h2
      simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val] at h2
      exact ⟨a, rfl, h2⟩
    · rintro ⟨a, rfl, ha⟩
      refine ⟨rfl, ?_⟩
      rw [hfirst]
      simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val]
      exact ha
  by_cases hc : f.length.val = 1 ∧ f.first.val ≤ 1
  · rw [if_pos hc] at hfin
    have hpar : ({ g with frames := (g.frames.set 0#usize { parent with next := 1#usize }).set 1#usize f, depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 1#usize } := by
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs, hfc⟩ := fc_version _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
      (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    refine ⟨.Ok (), _, hrun', ⟨fun _ => hcond.mp hc, fun _ => rfl⟩, fun _ => ⟨fs, f.first, ?_, ?_⟩⟩
    · obtain ⟨a, he, ha⟩ := (version_contents hok).mp (by rw [htw]; exact hcond.mp hc)
      subst he
      rw [← htw, hfirst]
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton]
      rw [octet_val]
      split <;> omega
    · exact at_after g parent _ f f hat (fun q => { q with fields := fs, version := f.first })
  · rw [if_neg hc] at hfin
    have hrun' := hrun (.Err .Version) (.Ok f) g hfin (fun h => absurd h (by simp))
    refine ⟨.Err .Version, _, hrun', ⟨fun h => absurd h (by simp), fun h => absurd (hcond.mpr h) hc⟩,
      fun h => absurd h (by simp)⟩


/-- What RFC 8017 A.1.2 requires of the version and otherPrimeInfos (`Keys.RsaKeyMust`). -/
theorem rsa_rules (k : Keys.RsaPrivateKey) :
    (∀ e, ¬ Keys.RsaKeyMust k e) ↔ ((k.version = 0 ∨ k.version = 1) ∧
      (k.version = 1 ↔ k.otherPrimeInfos ≠ none) ∧ k.otherPrimeInfos ≠ some []) := by
  constructor
  · intro h
    have h1 := h .unsupportedVersion
    have h2 := h .rsaOtherPrimes
    simp only [Keys.RsaKeyMust, not_and, not_or, not_not] at h1 h2
    obtain ⟨h2a, h2b, h2c⟩ := h2
    refine ⟨by omega, ⟨fun hv => fun hn => by simp_all, fun hn => ?_⟩, h2c⟩
    by_contra hv
    have : k.version = 0 := by omega
    exact hn (h2a this)
  · rintro ⟨hv, hiff, hne⟩ e he
    cases e <;> simp only [Keys.RsaKeyMust] at he
    · omega
    · rcases he with ⟨h0, hn⟩ | ⟨h1, hn⟩ | hn
      · have := hiff.mpr hn; omega
      · exact (hiff.mp h1) hn
      · exact hne hn

/-- The events of an RSAPrivateKey. -/
def rsaEvents (h0 h1 : Hdr) (sp : Span) (vc : List UInt8) (ints : List (Hdr × List UInt8))
    (opis : Option (Hdr × List (Hdr × List (Hdr × List UInt8)))) : List Ev :=
  ((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
    ints.flatMap (fun it => primEvents it.1 sp 1#usize it.2)) ++
    (match opis with | some o => opisEvents o.1 sp o.2 | none => [])) ++
    [((.Last (.End h0.tag sp 0#usize), none) : Ev)]

theorem step_end_root_rsa (g : keys.Get) (P : keys.Frame) (hat : At g P) (hk : P.kind = .RsaPrivateKey)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    ∃ r g', step (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') ∧
      (r = .Ok () ↔ ¬ P.next.val < 9 ∧ ((P.version.val = 1) ↔ (P.next.val = 10))) := by
  obtain ⟨g', h⟩ := step_end_root g t sp hat.depth P hat.frame _ (finish_rsa P hk)
  refine ⟨_, g', h, ?_⟩
  split_ifs with h1 h2 <;> simp_all <;> tauto

/-- Every INTEGER of an RSAPrivateKey positive. -/
def rsaPositive (k : Keys.RsaPrivateKey) : Prop :=
  0 < k.modulus ∧ 0 < k.publicExponent ∧ 0 < k.privateExponent ∧ 0 < k.prime1 ∧ 0 < k.prime2 ∧
    0 < k.exponent1 ∧ 0 < k.exponent2 ∧ 0 < k.coefficient ∧
    ∀ o ∈ k.otherPrimeInfos.getD [], 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient

theorem rsa_run (g0 : keys.Get) (hg0 : keys.Get.new .RsaPrivateKey = ok g0)
    (h0 h1 : Hdr) (sp : Span) (vc : List UInt8) (ints : List (Hdr × List UInt8))
    (opis : Option (Hdr × List (Hdr × List (Hdr × List UInt8)))) (k : Keys.RsaPrivateKey)
    (ht0 : h0.tag = univ 16#u32 true) (ht1 : h1.tag = univ 2#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) k.version) (hlv : vc.length ≤ Usize.max)
    (hints : List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ints
      [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2, k.exponent1, k.exponent2,
        k.coefficient])
    (hopis : match k.otherPrimeInfos, opis with
      | none, none => True
      | some os, some o => o.1.tag = univ 16#u32 true ∧ List.Forall₂ OpiItem o.2 os
      | _, _ => False) :
    ∃ r g, (rsaEvents h0 h1 sp vc ints opis).foldlM step (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔ (∀ e, ¬ Keys.RsaKeyMust k e) ∧ rsaPositive k) := by
  rw [rsa_rules]
  obtain ⟨g0', hg0', hroot, hframes, hdepth⟩ := get_new .RsaPrivateKey
  have hge : g0 = g0' := by rw [hg0'] at hg0; simpa using hg0.symm
  subst hge
  have ht : kindTag g0.root = some h0.tag := by rw [hroot, ht0]; rfl
  have he1 := event_root g0 h0 sp false hdepth ht (by rw [hroot]; decide)
  simp only [Bool.false_eq_true, ite_false] at he1
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get, g1 = { g0 with frames := Std.Array.set g0.frames 0#usize (fresh g0.root 0#usize), depth := 1#usize, done := false } := ⟨_, rfl⟩
  have hH : [((.More (.Header h0 sp 0#usize), none) : Ev)].foldlM step (.Ok (), g0) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [step, he1, hg1]
  have hat1 : At g1 (fresh .RsaPrivateKey 0#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, hroot, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  obtain ⟨r1, g2, hV, hr1iff, hst1⟩ := run_version_rsa g1 _ hat1 rfl rfl h1 ht1 sp vc k.version hv hlv
  unfold rsaEvents
  have hlen8 : ints.length = 8 := by have := hints.length_eq; simpa using this
  by_cases hr1 : r1 = .Ok ()
  · obtain ⟨fs1, ver, hver, hat2⟩ := hst1 hr1
    subst hr1
    have hv01 := hr1iff.mp rfl
    have hHV := fold_app_ok _ (primEvents h1 sp 1#usize vc) g0 g1 hH
    rw [hV] at hHV
    obtain ⟨r2, g3, hI, hr2iff, hst2⟩ := run_ints sp 0#usize 1#usize 2#usize (by simp) (by simp) (by simp)
      { fresh .RsaPrivateKey 0#usize with version := ver } 1 8 (by decide)
      (fun fs j h ht h1 h8 => rsa_adv _ rfl fs j h ht h1 h8) ints _ hints g2 fs1 1#usize hat2.depth hat2.done
      hat2.frame (by simp) (by simp [hlen8])
    have hpos8 : (∀ i ∈ [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2, k.exponent1,
        k.exponent2, k.coefficient], 0 < i) ↔ (0 < k.modulus ∧ 0 < k.publicExponent ∧ 0 < k.privateExponent ∧
        0 < k.prime1 ∧ 0 < k.prime2 ∧ 0 < k.exponent1 ∧ 0 < k.exponent2 ∧ 0 < k.coefficient) := by simp
    by_cases hr2 : r2 = .Ok ()
    · obtain ⟨fs2, j2, hj2, hag2⟩ := hst2 hr2
      subst hr2
      have hp8 := hpos8.mp (hr2iff.mp rfl)
      have hj9 : j2 = 9#usize := UScalar.eq_of_val_eq (by simp [hlen8] at hj2; simp; omega)
      subst hj9
      have hat3 : At g3 { fresh .RsaPrivateKey 0#usize with version := ver, next := 9#usize, fields := fs2 } :=
        ⟨by rw [hag2.depth, hat2.depth], hag2.done, hag2.parent⟩
      have hHVI := fold_app_ok _ (ints.flatMap (fun it => primEvents it.1 sp 1#usize it.2)) g0 g2 hHV
      rw [hI] at hHVI
      cases hko : k.otherPrimeInfos with
      | none =>
        rw [hko] at hopis
        cases opis with
        | some o => exact absurd hopis (by simp)
        | none =>
        obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_rsa g3 _ hat3 rfl h0.tag sp
        refine ⟨r5, g5, by rw [fold_app_ok _ _ g0 g3 (by rw [fold_app_ok _ _ g0 g3 hHVI]; rfl), fold_one, hE], ?_⟩
        simp only at hr5
        have h9 : (9#usize : Usize).val = 9 := by simp
        rw [hr5, h9]
        constructor
        · rintro ⟨-, hvv⟩
          have hvn : ¬ (ver.val = 1) := fun h => by have := hvv.mp h; omega
          have hk1 : k.version ≠ 1 := fun h => hvn (by omega)
          refine ⟨⟨hv01, ⟨fun h => absurd h hk1, fun h => absurd rfl h⟩, by simp⟩, ?_⟩
          unfold rsaPositive; rw [hko]
          exact ⟨hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1,
            hp8.2.2.2.2.2.2.2, by simp⟩
        · rintro ⟨⟨-, hvn, -⟩, -⟩
          have hk1 : k.version ≠ 1 := fun h => (hvn.mp h) rfl
          refine ⟨by simp, ⟨fun h => absurd (by omega) hk1, fun h => by simp at h⟩⟩
      | some os =>
        rw [hko] at hopis
        cases opis with
        | none => exact absurd hopis (by simp)
        | some o =>
        obtain ⟨hts, hitems⟩ := hopis
        obtain ⟨r4, g4, hO, hr4iff, hst4⟩ := run_opis g3 _ hat3 rfl rfl o.1 hts sp o.2 os hitems
        have hHVIO := fold_app_ok _ (opisEvents o.1 sp o.2) g0 g3 hHVI
        rw [hO] at hHVIO
        by_cases hr4 : r4 = .Ok ()
        · obtain ⟨fs4, hat4⟩ := hst4 hr4
          subst hr4
          obtain ⟨hne, hpo⟩ := hr4iff.mp rfl
          obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_rsa g4 _ hat4 rfl h0.tag sp
          refine ⟨r5, g5, by rw [fold_app_ok _ _ g0 g4 hHVIO, fold_one, hE], ?_⟩
          simp only at hr5
          have h10 : (10#usize : Usize).val = 10 := by simp
          rw [hr5, h10]
          constructor
          · rintro ⟨-, hvv⟩
            have h1 : ver.val = 1 := hvv.mpr rfl
            have hk1 : k.version = 1 := by omega
            refine ⟨⟨hv01, ⟨fun _ => by simp, fun _ => hk1⟩, by simpa using hne⟩, ?_⟩
            unfold rsaPositive; rw [hko]
            exact ⟨hp8.1, hp8.2.1, hp8.2.2.1, hp8.2.2.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.1, hp8.2.2.2.2.2.2.1,
              hp8.2.2.2.2.2.2.2, hpo⟩
          · rintro ⟨⟨-, hvn, -⟩, -⟩
            have hk1 : k.version = 1 := hvn.mpr (by simp)
            refine ⟨by simp, ⟨fun _ => rfl, fun _ => by omega⟩⟩
        · refine ⟨r4, g4, fold_app_err _ _ g0 g4 r4 hr4 hHVIO, ?_⟩
          simp only [hr4, false_iff]
          rintro ⟨⟨-, -, hne⟩, hpos⟩
          unfold rsaPositive at hpos; rw [hko] at hpos
          exact hr4 (hr4iff.mpr ⟨by simpa using hne, hpos.2.2.2.2.2.2.2.2⟩)
    · refine ⟨r2, g3, ?_, ?_⟩
      · exact fold_app_err _ _ g0 g3 r2 hr2 (fold_app_err _ _ g0 g3 r2 hr2
          (by rw [fold_app_ok _ _ g0 g2 hHV, hI]))
      · simp only [hr2, false_iff]
        rintro ⟨-, hpos⟩
        unfold rsaPositive at hpos
        exact hr2 (hr2iff.mpr (hpos8.mpr ⟨hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1,
          hpos.2.2.2.2.2.1, hpos.2.2.2.2.2.2.1, hpos.2.2.2.2.2.2.2.1⟩))
  · refine ⟨r1, g2, ?_, ?_⟩
    · exact fold_app_err _ _ g0 g2 r1 hr1 (fold_app_err _ _ g0 g2 r1 hr1 (fold_app_err _ _ g0 g2 r1 hr1
        (by rw [fold_app_ok _ _ g0 g1 hH, hV])))
    · simp only [hr1, false_iff]
      exact fun h => hr1 (hr1iff.mpr h.1.1)

/-- RFC 8017 Sections 3.1 and 3.2: every INTEGER of a valid RSA private key
is positive, so a key with one that is not breaks `MathValid`, which
`Keys.RsaKeyMay` lets a receiver check. -/
theorem math_positive (k : Keys.RsaPrivateKey) (h : k.MathValid) : rsaPositive k := by
  obtain ⟨hrs, ⟨hlen, -, hpr, hn, he3, -, -⟩, hd, -, -, -, he1, -, -, -, he2, -, -, hc, -, -, hopi⟩ := h
  have hmem : ∀ x ∈ k.primes, 0 < x := hrs
  have hp1 : 0 < k.prime1 := hmem _ (by simp [Keys.RsaPrivateKey.primes])
  have hp2 : 0 < k.prime2 := hmem _ (by simp [Keys.RsaPrivateKey.primes])
  have hprod : 0 < (k.primes.map Int.toNat).prod := by
    apply List.prod_pos
    intro x hx
    exact (hpr x hx).1.pos
  refine ⟨by rw [hn]; exact_mod_cast hprod, by omega, hd, hp1, hp2, he1, he2, hc, ?_⟩
  intro o ho
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  have hoj := hopi j hj
  simp only at hoj
  obtain ⟨hexp, hcong, hco, -, -⟩ := hoj
  set o := (k.otherPrimeInfos.getD [])[j] with ho_def
  have hop : 0 < o.prime := hmem _ (by
    simp only [Keys.RsaPrivateKey.primes, List.mem_append, List.mem_map]
    exact Or.inr ⟨o, List.getElem_mem hj, rfl⟩)
  have hodd : o.prime.toNat.Prime ∧ o.prime.toNat % 2 = 1 := hpr _ (by
    simp only [Keys.RsaPrivateKey.primes, List.map_append, List.mem_append, List.mem_map]
    exact Or.inr ⟨o.prime, ⟨o, List.getElem_mem hj, rfl⟩, rfl⟩)
  have h2 : 2 ≤ o.prime.toNat := hodd.1.two_le
  have h3 : 3 ≤ o.prime := by
    have : o.prime.toNat ≠ 2 := by intro h2'; rw [h2'] at hodd; simp at hodd
    omega
  refine ⟨hop, ?_, hco⟩
  have hm : 0 < o.prime - 1 := by omega
  have hnn : 0 ≤ o.exponent := by rw [hexp]; exact Int.emod_nonneg _ (by omega)
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq, mul_zero] at hcong
    have := Int.emod_emod_of_dvd 1 (dvd_refl (o.prime - 1))
    have hc1 : (1 : Int) % (o.prime - 1) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hc0 : (0 : Int) % (o.prime - 1) = 0 := Int.zero_emod _
    have := hcong
    unfold Int.ModEq at this
    rw [hc0, hc1] at this
    exact absurd this (by omega)

/-- RFC 8017 A.1.2: an RSAPrivateKey, as the DER parser's events give it to
the translated `Get`, from `Get::new` and through `Get::event` alone: its
version `vc`, its eight INTEGERs `ints` and its otherPrimeInfos `opis`, if
any. The parser accepts exactly when the key breaks no rule of
`Keys.RsaKeyMust` (the version, and otherPrimeInfos exactly for version 1,
never empty) and all its INTEGERs are positive; a key with an INTEGER that
is not positive is not a valid RSA key, which `Keys.RsaKeyMay` lets a
receiver refuse. -/
theorem rsa_versions_rfc (h0 h1 : fictionet_proto_asn1.asn1.Header) (sp : fictionet_codec.parse.Span)
    (vc : Asn1Spec.Bytes) (ints : List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
    (opis : Option (fictionet_proto_asn1.asn1.Header ×
      List (fictionet_proto_asn1.asn1.Header × List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))))
    (k : Keys.RsaPrivateKey)
    (ht0 : h0.tag = { «class» := .Universal, constructed := true, number := 16#u32 })
    (ht1 : h1.tag = { «class» := .Universal, constructed := false, number := 2#u32 })
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) k.version) (hlv : vc.length ≤ Usize.max)
    (hints : List.Forall₂ (fun it i => it.1.tag = { «class» := .Universal, constructed := false, number := 2#u32 } ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ints
      [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2, k.exponent1, k.exponent2,
        k.coefficient])
    (hopis : match k.otherPrimeInfos, opis with
      | none, none => True
      | some os, some o => o.1.tag = ({ «class» := .Universal, constructed := true, number := 16#u32 } : fictionet_proto_asn1.asn1.Tag) ∧
          List.Forall₂ (fun (it : fictionet_proto_asn1.asn1.Header × List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
              (oi : Keys.OtherPrimeInfo) =>
            it.1.tag = ({ «class» := .Universal, constructed := true, number := 16#u32 } : fictionet_proto_asn1.asn1.Tag) ∧
            List.Forall₂ (fun (it : fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes) (i : Int) =>
              it.1.tag = ({ «class» := .Universal, constructed := false, number := 2#u32 } : fictionet_proto_asn1.asn1.Tag) ∧
              Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) it.2
              [oi.prime, oi.exponent, oi.coefficient]) o.2 os
      | _, _ => False)
    (g0 : keys.Get) (hg0 : keys.Get.new .RsaPrivateKey = ok g0) :
    let cs := fun (c : Asn1Spec.Bytes) =>
      c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sp)),
        some (⟨b.toBitVec⟩ : Std.U8)))
    let prim := fun (h : fictionet_proto_asn1.asn1.Header) (d : Std.Usize) (c : Asn1Spec.Bytes) =>
      (((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h sp d)), (none : Option Std.U8)) :: cs c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h.tag sp d)), (none : Option Std.U8))]
    let opi := fun (ho : fictionet_proto_asn1.asn1.Header) (items : List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes)) =>
      ([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header ho sp 2#usize)), (none : Option Std.U8))] ++
        items.flatMap (fun it => prim it.1 3#usize it.2)) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End ho.tag sp 2#usize)), (none : Option Std.U8))]
    let opisEv := fun (hs : fictionet_proto_asn1.asn1.Header)
        (items : List (fictionet_proto_asn1.asn1.Header × List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))) =>
      ([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header hs sp 1#usize)), (none : Option Std.U8))] ++
        items.flatMap (fun it => opi it.1 it.2)) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End hs.tag sp 1#usize)), (none : Option Std.U8))]
    let positive : Prop := 0 < k.modulus ∧ 0 < k.publicExponent ∧ 0 < k.privateExponent ∧ 0 < k.prime1 ∧
      0 < k.prime2 ∧ 0 < k.exponent1 ∧ 0 < k.exponent2 ∧ 0 < k.coefficient ∧
      ∀ o ∈ k.otherPrimeInfos.getD [], 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient
    ∃ (r : core.result.Result Unit keys.Error) (g : keys.Get), List.foldlM
        (fun (acc : core.result.Result Unit keys.Error × keys.Get)
            (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
          match acc.1 with
          | .Err _ => ok acc
          | .Ok () => do
            let (r, g) ← keys.Get.event acc.2 e.1 e.2
            ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
        (.Ok (), g0)
        (((([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h0 sp 0#usize)), (none : Option Std.U8))] ++
            prim h1 1#usize vc) ++ ints.flatMap (fun it => prim it.1 1#usize it.2)) ++
          (match opis with | some o => opisEv o.1 o.2 | none => [])) ++
          [((fictionet_codec.parse.Fed.Last (fictionet_proto_asn1.asn1.Event.End h0.tag sp 0#usize)), (none : Option Std.U8))]) =
        ok (r, g) ∧
      (r = .Ok () ↔ (∀ e, ¬ Keys.RsaKeyMust k e) ∧ positive) ∧
      (¬ positive → Keys.RsaKeyMay k .invalidKey) := by
  intro cs prim opi opisEv positive
  obtain ⟨r, g, hrun, hiff⟩ := rsa_run g0 hg0 h0 h1 sp vc ints opis k ht0 ht1 hv hlv hints hopis
  refine ⟨r, g, ?_, hiff, fun hn hm => hn (math_positive k hm)⟩
  rw [step_eq]
  have hprim : ∀ h d c, prim h d c = primEvents h sp d c := by
    intro h d c
    simp only [prim, cs, primEvents, contentsEvents, List.map_map]
    rfl
  have hopi : ∀ ho items, opi ho items = opiEvents ho sp items := by
    intro ho items
    simp only [opi, opiEvents, hprim]
  have hopis' : ∀ hs items, opisEv hs items = opisEvents hs sp items := by
    intro hs items
    simp only [opisEv, opisEvents, hopi]
  simp only [hprim, hopis']
  rw [← hrun]
  rcases opis with _ | o <;> rfl

end KeysParse

