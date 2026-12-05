import KeysProofs.Effect.Parser
import KeysProofs.Lemmas.Checks

open Aeneas Aeneas.Std Result fictionet_proto_keys
open KeysProofs.Effect KeysChecks

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

noncomputable section

namespace KeysParseBase

/-- An event as `Get::event` takes it: the event and, for contents, the octet. -/
abbrev Ev := fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option U8

/-- The parse state between events: the first error, if any, and the parser. -/
abbrev St := core.result.Result Unit keys.Error × keys.Get

/-- One event, after an error nothing. -/
def stepBase (acc : St) (e : Ev) : Result St :=
  match acc.1 with
  | .Err _ => ok acc
  | .Ok () => do
    let (r, g) ← keys.Get.event acc.2 e.1 e.2
    ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g)

theorem foldlM_err (es : List Ev) (x : keys.Error) (g : keys.Get) :
    es.foldlM stepBase (.Err x, g) = ok (.Err x, g) := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldlM, stepBase] using ih

theorem fold_one (s : St) (e : Ev) : [e].foldlM stepBase s = stepBase s e := by
  simp [List.foldlM]

theorem fold_app_ok (a b : List Ev) (g g1 : keys.Get)
    (ha : a.foldlM stepBase (.Ok (), g) = ok (.Ok (), g1)) :
    (a ++ b).foldlM stepBase (.Ok (), g) = b.foldlM stepBase (.Ok (), g1) := by
  rw [List.foldlM_append, ha, bind_tc_ok]

theorem fold_app_err (a b : List Ev) (g g1 : keys.Get) (r : core.result.Result Unit keys.Error)
    (hr : r ≠ .Ok ()) (ha : a.foldlM stepBase (.Ok (), g) = ok (r, g1)) :
    (a ++ b).foldlM stepBase (.Ok (), g) = ok (r, g1) := by
  cases r with
  | Ok u => exact absurd rfl hr
  | Err e => rw [List.foldlM_append, ha, bind_tc_ok]; exact foldlM_err b e g1

/-- A frame `f` is the frame `f0` after the contents octets `c`. -/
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
    Empty { fresh kind slot with algorithm := a } where
  result := rfl
  length := rfl
  first := rfl
  second := rfl
  nonzero := rfl
  oid := rfl

theorem empty_fresh' (kind : keys.Kind) (slot : Usize) : Empty (fresh kind slot) where
  result := rfl
  length := rfl
  first := rfl
  second := rfl
  nonzero := rfl
  oid := rfl

theorem readFrom_nil (f0 : keys.Frame) (h : Empty f0) : ReadFrom f0 [] f0 where
  result := h.result
  kind := rfl
  fields := rfl
  next := rfl
  slot := rfl
  version := rfl
  algorithm := rfl
  curve_len := rfl
  key_len := rfl
  length := by simp [h.length]
  first := by simp [h.first]
  second := by simp [h.second]
  nonzero := by simp [h.nonzero]
  oid := by simp [h.oid, accList]

theorem readFrom_snoc {f0 f : keys.Frame} {c : List U8} (h : ReadFrom f0 c f) (b : U8)
    (hl : c.length < Usize.max) :
    ∃ f', keys.Frame.advance_byte f b = ok (.Ok (), f') ∧
      ReadFrom f0 (c ++ [b]) { f' with result := .Ok () } := by
  obtain ⟨ab⟩ := advance_byte_effect f b (by rw [h.length]; exact hl)
  refine ⟨_, ab.call, ?_⟩
  have hk : f.kind = f0.kind := h.kind
  have hlen := h.length
  refine {
    result := rfl
    kind := h.kind
    fields := h.fields
    next := h.next
    slot := h.slot
    version := h.version
    algorithm := h.algorithm
    curve_len := h.curve_len
    key_len := h.key_len
    length := by show ab.n.val = (c ++ [b]).length; simp [ab.lenEq, hlen]
    first := by
      show (if f.length = 0#usize then b else f.first) = (c ++ [b]).headD 0#u8
      rw [h.first]
      by_cases hp : c = []
      · subst hp; simp at hlen
        have : f.length = 0#usize := UScalar.eq_of_val_eq (by simpa using hlen)
        simp [this]
      · have : f.length ≠ 0#usize := fun he => by
          have := congrArg UScalar.val he; simp [hlen] at this; exact hp this
        obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
        simp [this]
    second := by
      show (if f.length = 1#usize then b else f.second) = ((c ++ [b]).drop 1).headD 0#u8
      rw [h.second]
      match c, hlen with
      | [], hlen =>
        have : f.length ≠ 1#usize := fun he => by have := congrArg UScalar.val he; simp [hlen] at this
        simp [this]
      | [x], hlen =>
        have : f.length = 1#usize := UScalar.eq_of_val_eq (by simpa using hlen)
        simp [this]
      | x :: y :: ys, hlen =>
        have : f.length ≠ 1#usize := fun he => by have := congrArg UScalar.val he; simp [hlen] at this
        simp [this]
    nonzero := by
      show (if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero) =
        (decide (f0.kind = .Integer) && (c ++ [b]).any (· != 0#u8))
      rw [h.nonzero, hk]
      by_cases hki : f0.kind = .Integer <;> simp [hki, List.any_append]
    oid := by
      show ab.o.map (·.val) = if f0.kind = .Oid then accList (c ++ [b]) else some 0
      rw [ab.oidEq, hk]
      by_cases hko : f0.kind = .Oid
      · simp only [hko, ite_true]; rw [h.oid]; simp [hko, accList, List.foldl_append]
      · simp only [hko, ite_false]; rw [h.oid]; simp [hko]
  }

/-- The contents events of a value. -/
def contentsEvents (sp : Span) (c : List U8) : List Ev :=
  c.map (fun b => (.More (.Contents sp), some b))

/-- The events of a primitive value at depth `d` with contents `c`. -/
def primEvents (h : Hdr) (sp : Span) (d : Usize) (c : List UInt8) : List Ev :=
  (((.More (.Header h sp d), none) :: contentsEvents sp (c.map octet) : List Ev)) ++
    [((.More (.End h.tag sp d), none) : Ev)]

theorem run_contents (sp : Span) (p d : Usize) (hp : d.val = p.val + 1) (hlt : d.val < 33)
    (f0 : keys.Frame) (h0 : Empty f0) (hk : f0.kind ≠ .ImplicitBits ∨ f0.algorithm ≠ 1#u8) :
    ∀ (c pre : List U8) (g : keys.Get) (f : keys.Frame), g.depth = d → g.done = false →
      g.frames.val[p.val]? = some f → ReadFrom f0 pre f → pre.length + c.length ≤ Usize.max →
      ∃ f', ReadFrom f0 (pre ++ c) f' ∧
        (contentsEvents sp c).foldlM stepBase (.Ok (), g) =
          ok (.Ok (), { g with frames := g.frames.set p f' })
  | [], pre, g, f, _, _, hf, hr, _ => by
    refine ⟨f, by simpa using hr, ?_⟩
    have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
    have : g.frames.set p f = g.frames := by
      rw [Std.Array.eq_iff, Std.Array.set_val_eq]
      rw [List.getElem?_eq_getElem hpl] at hf
      rw [← Option.some.inj hf, List.set_getElem_self]
    simp [contentsEvents, this]; rfl
  | b :: c, pre, g, f, hd, hdone, hf, hr, hl => by
    obtain ⟨f', hadv, hr'⟩ := readFrom_snoc hr b (by simp at hl; omega)
    have hk' : f'.kind ≠ .ImplicitBits ∨ f'.algorithm ≠ 1#u8 := by
      have h1 : f'.kind = f0.kind := hr'.kind
      have h2 : f'.algorithm = f0.algorithm := hr'.algorithm
      rw [h1, h2]; exact hk
    have he := event_contents_effect g sp b p d hd hp hlt f hf hr.result f' hadv hk'
    have hpl : p.val < g.frames.val.length := by rw [frames_len]; omega
    obtain ⟨f2, hr2, hrun⟩ := run_contents sp p d hp hlt f0 h0 hk c (pre ++ [b])
      { g with frames := g.frames.set p { f' with result := .Ok () } } { f' with result := .Ok () }
      hd hdone (by simp [Std.Array.set_val_eq, List.getElem?_set, hpl]; omega) hr'
      (by simp at hl ⊢; omega)
    refine ⟨f2, by simpa using hr2, ?_⟩
    have hg : { g with frames := g.frames.set p { f' with result := .Ok () }, done := false } =
        { g with frames := g.frames.set p { f' with result := .Ok () } } := by rw [← hdone]
    have hs1 : stepBase (.Ok (), g) (.More (.Contents sp), some b) =
        ok (.Ok (), { g with frames := g.frames.set p { f' with result := .Ok () } }) := by
      simp [stepBase, he, hg]
    have hc : contentsEvents sp (b :: c) = (.More (.Contents sp), some b) :: contentsEvents sp c := rfl
    rw [hc, List.foldlM_cons, hs1, bind_tc_ok, hrun]
    congr 3
    rw [Std.Array.eq_iff]; simp [Std.Array.set_val_eq]

theorem step_end_root (g : keys.Get) (t : fictionet_proto_asn1.asn1.Tag) (sp : Span)
    (hd : g.depth = 1#usize) (fr : keys.Frame) (hfr : g.frames.val[0]? = some fr)
    (r : core.result.Result Unit keys.Error) (hfin : keys.Frame.finish fr = ok r) :
    ∃ g', stepBase (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') := by
  obtain ⟨r', g', he, hr⟩ := event_end_root_effect g t sp hd fr hfr r hfin
  refine ⟨g', ?_⟩
  cases r' <;> simp [stepBase, he] at hr ⊢ <;> exact hr

theorem step_end_child (g : keys.Get) (t : fictionet_proto_asn1.asn1.Tag) (sp : Span)
    (d d1 : Usize) (hd : g.depth = d1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd0 : d.val ≠ 0) (fr : keys.Frame) (hfr : g.frames.val[d.val]? = some fr)
    (r : core.result.Result Unit keys.Error) (hfin : keys.Frame.finish fr = ok r)
    (r2 : core.result.Result keys.Frame keys.Error) (g2 : keys.Get)
    (hfc : r = .Ok () → keys.Get.finish_close { g with depth := d } sp d fr = ok (r2, g2)) :
    stepBase (.Ok (), g) (.More (.End t sp d), none) =
      ok (match r with
        | .Err e => (.Err e, { g with depth := d })
        | .Ok () => match r2 with
          | .Ok v => (.Ok (), { g2 with frames := g2.frames.set d v, done := false })
          | .Err e => (.Err e, g2)) := by
  have he := event_end_child_effect g t sp d d1 hd hd1 hlt hd0 fr hfr r hfin r2 g2 hfc
  cases r with
  | Err e => simp [stepBase, he]
  | Ok u =>
    cases r2 with
    | Ok v => simp [stepBase, he]
    | Err e => simp [stepBase, he]

theorem step_child_err (g : keys.Get) (h : Hdr) (sp : Span) (p d : Usize)
    (hd : g.depth = d) (hp : d.val = p.val + 1) (hlt : d.val < 33)
    (parent : keys.Frame) (hpar : g.frames.val[p.val]? = some parent)
    (e : keys.Error) (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Err e, parent')) :
    ∃ g', stepBase (.Ok (), g) (.More (.Header h sp d), none) = ok (.Err e, g') := by
  obtain ⟨g', he⟩ := event_child_err_effect g h sp p d hd hp hlt parent hpar e parent' hadv
  exact ⟨g', by simp [stepBase, he]⟩

theorem run_prim_open (g : keys.Get) (h : Hdr) (sp : Span) (c : List U8) (p d d1 : Usize)
    (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (parent : keys.Frame)
    (hpar : g.frames.val[p.val]? = some parent) (kind : keys.Kind) (slot : Usize)
    (parent' : keys.Frame) (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (kind, slot), parent'))
    (hk : kind ≠ .ImplicitBits) (hl : c.length ≤ Usize.max) :
    ∃ f, ReadFrom (fresh kind slot) c f ∧
      ((.More (.Header h sp d), none) :: contentsEvents sp c).foldlM stepBase (.Ok (), g) =
        ok (.Ok (), { g with frames := (g.frames.set p parent').set d f, depth := d1 }) := by
  have he := event_child_effect g h sp p d d1 hd hp hd1 (by omega) parent hpar kind slot parent' hadv hk
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set p parent').set d (fresh kind slot), depth := d1, done := false } :=
    ⟨_, rfl⟩
  have hs1 : stepBase (.Ok (), g) (.More (.Header h sp d), none) = ok (.Ok (), g1) := by
    simp [stepBase, he, hg1]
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

theorem run_public_open (g : keys.Get) (h : Hdr) (sp : Span) (c : List U8) (p d d1 : Usize)
    (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (parent : keys.Frame)
    (hpar : g.frames.val[p.val]? = some parent) (slot : Usize)
    (parent' : keys.Frame)
    (hadv : keys.Frame.advance_tag parent h.tag = ok (.Ok (.ImplicitBits, slot), parent'))
    (halg : parent'.algorithm ≠ 1#u8) (hl : c.length ≤ Usize.max) :
    ∃ f, ReadFrom { fresh .ImplicitBits slot with algorithm := parent'.algorithm } c f ∧
      ((.More (.Header h sp d), none) :: contentsEvents sp c).foldlM stepBase (.Ok (), g) =
        ok (.Ok (), { g with frames := (g.frames.set p parent').set d f, depth := d1 }) := by
  have he := event_public_effect g h sp p d d1 hd hp hd1 (by omega) parent hpar slot parent' hadv
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with
        frames := (g.frames.set p parent').set d ({ fresh .ImplicitBits slot with algorithm := parent'.algorithm })
        depth := d1
        done := false } := ⟨_, rfl⟩
  have hs1 : stepBase (.Ok (), g) (.More (.Header h sp d), none) = ok (.Ok (), g1) := by
    simp [stepBase, he, hg1]
  have hf1 : g1.frames.val[d.val]? =
      some { fresh .ImplicitBits slot with algorithm := parent'.algorithm } := by
    simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]; omega
  obtain ⟨f, hrf, hrun⟩ := run_contents sp d d1 hd1 hlt _ (empty_fresh _ _ _)
    (Or.inr halg) c [] g1 _ (by rw [hg1]) (by rw [hg1]) hf1
    (readFrom_nil _ (empty_fresh _ _ _)) (by simpa using hl)
  refine ⟨f, by simpa using hrf, ?_⟩
  rw [List.foldlM_cons, hs1, bind_tc_ok, hrun, hg1]
  congr 3
  · rw [Std.Array.eq_iff]; simp [Std.Array.set_val_eq]
  · rw [hdone]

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
      ((((.More (.Header h sp d), none) :: contentsEvents sp c : List Ev)) ++
          [((.More (.End h.tag sp d), none) : Ev)]).foldlM stepBase (.Ok (), g) =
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
      ((((.More (.Header h sp d), none) :: contentsEvents sp c : List Ev)) ++
          [((.More (.End h.tag sp d), none) : Ev)]).foldlM stepBase (.Ok (), g) =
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

/-- The parser between the components of a root container whose frame is `parent`. -/
structure At (g : keys.Get) (parent : keys.Frame) : Prop where
  depth : g.depth = 1#usize
  done : g.done = false
  frame : g.frames.val[0]? = some parent

theorem at_after (g : keys.Get) (parent parent' f f' : keys.Frame)
    (_hat : At g parent) (upd : keys.Frame → keys.Frame) :
    At { { { g with frames := (g.frames.set 0#usize parent').set 1#usize f, depth := 1#usize } with
            frames := ((g.frames.set 0#usize parent').set 1#usize f).set 0#usize (upd parent') } with
          frames := (((g.frames.set 0#usize parent').set 1#usize f).set 0#usize (upd parent')).set 1#usize f',
          done := false } (upd parent') :=
  ⟨rfl, rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩

theorem read_of (kind : keys.Kind) (slot : Usize) (c : List U8) (f : keys.Frame)
    (h : ReadFrom (fresh kind slot) c f) : Read kind slot c f where
  kind := h.kind
  slot := h.slot
  result := h.result
  fields := h.fields
  next := h.next
  version := h.version
  algorithm := h.algorithm
  curve_len := h.curve_len
  key_len := h.key_len
  length := h.length
  first := h.first
  second := h.second
  nonzero := h.nonzero
  oid := h.oid

theorem uint_contents {vc : List UInt8} {v : Int}
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v) :
    Asn1Spec.IntegerContentOk vc ∧ Asn1Spec.twosComplement vc = v := by
  obtain ⟨_, he, hok, htw⟩ := hv; cases he; exact ⟨hok, htw⟩

/-! ## Identifiers and curve classes -/

theorem algorithm_code_read {slot : Usize} {c : List UInt8} {f : keys.Frame}
    (hr : Read .Oid slot (c.map octet) f) :
    keys.Frame.algorithm_code f = ok (
      if c = kRsa then .Ok 1#u8 else if c = kEc then .Ok 2#u8 else if c = kEcDh then .Ok 2#u8
      else if c = kEcMqv then .Ok 2#u8 else if c = kEd25519 then .Ok 3#u8
      else if c = kX25519 then .Ok 4#u8 else if c = kX448 then .Ok 5#u8
      else if c = kEd448 then .Ok 6#u8 else .Err .Algorithm) := by
  rw [algorithm_code_effect f
    (decide (c = kRsa)) (decide (c = kEc)) (decide (c = kEcDh)) (decide (c = kEcMqv))
    (decide (c = kEd25519)) (decide (c = kX25519)) (decide (c = kX448)) (decide (c = kEd448))
    (is_oid_read hr _ kRsa oid_RSA_ENCRYPTION_val (by decide))
    (is_oid_read hr _ kEc oid_EC_PUBLIC_KEY_val (by decide))
    (is_oid_read hr _ kEcDh oid_EC_DH_val (by decide))
    (is_oid_read hr _ kEcMqv oid_EC_MQV_val (by decide))
    (is_oid_read hr _ kEd25519 oid_ED25519_val (by decide))
    (is_oid_read hr _ kX25519 oid_X25519_val (by decide))
    (is_oid_read hr _ kX448 oid_X448_val (by decide))
    (is_oid_read hr _ kEd448 oid_ED448_val (by decide))]
  simp only [decide_eq_true_eq]

theorem curve_width_read {slot : Usize} {c : List UInt8} {f : keys.Frame}
    (hr : Read .Oid slot (c.map octet) f) :
    keys.Frame.curve_width f = ok (
      if c = kP256 then .Ok 32#usize else if c = kP384 then .Ok 48#usize
      else if c = kP521 then .Ok 66#usize else .Err .Algorithm) := by
  rw [curve_width_effect f
    (decide (c = kP256)) (decide (c = kP384)) (decide (c = kP521))
    (is_oid_read hr _ kP256 oid_PRIME256V1_val (by decide))
    (is_oid_read hr _ kP384 oid_SECP384R1_val (by decide))
    (is_oid_read hr _ kP521 oid_SECP521R1_val (by decide))]
  simp only [decide_eq_true_eq]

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
  · subst b
    have h12 : (kP256 == kP384) = false := by decide
    simp [curveWidth, a, h12]
  by_cases d : c = kP521
  · subst d
    have h13 : (kP256 == kP521) = false := by decide
    have h23 : (kP384 == kP521) = false := by decide
    simp [curveWidth, a, b, h13, h23]
  have a' : (kP256 == c) = false := by rw [beq_eq_false_iff_ne]; exact fun h => a h.symm
  have b' : (kP384 == c) = false := by rw [beq_eq_false_iff_ne]; exact fun h => b h.symm
  have d' : (kP521 == c) = false := by rw [beq_eq_false_iff_ne]; exact fun h => d h.symm
  simp [a, b, d, a', b', d', curveWidth]

def specTagBase (t : fictionet_proto_asn1.asn1.Tag) : Asn1Spec.Tag :=
  ⟨match t.class with
    | .Universal => .universal | .Application => .application
    | .ContextSpecific => .contextSpecific | .Private => .private, t.number.val⟩

theorem spec_tag_univ (t : fictionet_proto_asn1.asn1.Tag) (hc : t.constructed = false) (n : U32) :
    specTagBase t = Asn1Spec.Tag.univ n.val ↔ t = univ n := by
  obtain ⟨cl, con, num⟩ := t
  simp only at hc; subst hc
  constructor
  · intro h
    simp only [specTagBase, Asn1Spec.Tag.univ, Asn1Spec.Tag.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : num = n := UScalar.eq_of_val_eq h2
    subst this; cases cl <;> simp_all [univ]
  · intro h; rw [h]; rfl

/-! ## CurvePrivateKey helper -/

def curveKind : Keys.CurveAlg → keys.Kind
  | .ed25519 => .Ed25519PrivateKey
  | .x25519 => .X25519PrivateKey
  | .x448 => .X448PrivateKey
  | .ed448 => .Ed448PrivateKey

theorem finish_curve (a : Keys.CurveAlg) (f : keys.Frame) (hk : f.kind = curveKind a) :
    keys.Frame.finish f = ok (if f.length.val = a.keyLength then .Ok () else .Err .Length) := by
  have h := finish_curve_effect f (by rw [hk]; cases a <;> simp [curveKind])
  rw [h, hk]; cases a <;> rfl

theorem curve_private_key_aux (a : Keys.CurveAlg) (kind : keys.Kind) (hkd : kind = curveKind a)
    (c : Asn1Spec.Bytes) (h : fictionet_proto_asn1.asn1.Header)
    (sh sc se : fictionet_codec.parse.Span) (t : fictionet_proto_asn1.asn1.Tag)
    (htag : h.tag = univ 4#u32) (hl : c.length ≤ Usize.max) (g0 : keys.Get)
    (hg0 : keys.Get.new kind = ok g0) :
    ∃ r g, ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h sh 0#usize), none) ::
            c.map (fun (b : UInt8) => (fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sc), some (⟨b.toBitVec⟩ : U8))) ++
            [(fictionet_codec.parse.Fed.Last (fictionet_proto_asn1.asn1.Event.End t se 0#usize), none)]).foldlM stepBase (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔ ∀ e, ¬ Keys.CurveKeyMust a c e) := by
  subst hkd
  obtain ⟨gn⟩ := get_new_effect (curveKind a)
  have hge : g0 = gn.g := by rw [gn.call] at hg0; simpa using hg0.symm
  subst hge
  have ht : kindTag gn.g.root = some h.tag := by rw [gn.rootEq, htag]; cases a <;> rfl
  have hk : gn.g.root ≠ .ImplicitBits := by rw [gn.rootEq]; cases a <;> simp [curveKind]
  have he1 := event_root_effect gn.g h sh false gn.depthEq ht hk
  simp only [Bool.false_eq_true, ite_false] at he1
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { gn.g with frames := Std.Array.set gn.g.frames 0#usize (fresh gn.g.root 0#usize),
                       depth := 1#usize, done := false } := ⟨_, rfl⟩
  have hs1 : stepBase (.Ok (), gn.g) (.More (.Header h sh 0#usize), none) = ok (.Ok (), g1) := by
    simp [stepBase, he1, hg1]
  have hf1 : g1.frames.val[(0#usize).val]? = some (fresh (curveKind a) 0#usize) := by
    simp [hg1, Std.Array.set_val_eq, gn.rootEq, List.getElem?_set, frames_len]
  obtain ⟨f, hrf, hrun⟩ := run_contents sc 0#usize 1#usize (by simp) (by simp)
    (fresh (curveKind a) 0#usize) (empty_fresh' _ _) (Or.inl (by cases a <;> simp [fresh, curveKind]))
    (c.map octet) [] g1 (fresh (curveKind a) 0#usize) (by rw [hg1]) (by rw [hg1]) hf1
    (readFrom_nil _ (empty_fresh' _ _)) (by simpa using hl)
  have hcs : c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sc)),
      some (⟨b.toBitVec⟩ : U8))) = contentsEvents sc (c.map octet) := by
    simp [contentsEvents, List.map_map]
  have hk2 : f.kind = curveKind a := by rw [hrf.kind]; rfl
  have hfin := finish_curve a f hk2
  obtain ⟨g2, hg2⟩ : ∃ g2 : keys.Get, g2 = { g1 with frames := Std.Array.set g1.frames 0#usize f } := ⟨_, rfl⟩
  have hf2 : g2.frames.val[0]? = some f := by
    simp [hg2, Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨g3, hs3⟩ := step_end_root g2 t se (by simp [hg2, hg1]) f hf2 _ hfin
  refine ⟨if f.length.val = a.keyLength then .Ok () else .Err .Length, g3, ?_, ?_⟩
  · rw [List.foldlM_append, List.foldlM_cons, hs1, bind_tc_ok, hcs, hrun, bind_tc_ok]
    simp only [List.foldlM_cons, List.foldlM_nil]
    rw [← hg2, hs3]; simp
  · have hlen : f.length.val = c.length := by rw [hrf.length]; simp
    rw [hlen]
    constructor
    · intro hr e he; cases e <;> simp [Keys.CurveKeyMust] at he; simp [he] at hr
    · intro hall
      have : c.length = a.keyLength := by by_contra hne; exact hall .privateKeyLength hne
      simp [this]

end KeysParseBase
