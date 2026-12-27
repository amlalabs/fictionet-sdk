module

public import JoseProofs.Effect.Buffers
public import JoseProofs.Effect.UriParts
import all FictionetProtoJose.Groups.uri_authority
import all FictionetProtoJose.Groups.uri_hier_part
import all FictionetProtoJose.Groups.uri_host_port
import all FictionetProtoJose.Groups.uri_is_uri
import all FictionetProtoJose.Groups.uri_optional_query
import all FictionetProtoJose.Groups.uri_scheme
import all FictionetProtoJose.Groups.uri_string_or_uri

/-!
# Effect lemmas for `uri.scheme`, `uri.host_port`, `uri.authority`, `uri.hier_part`, `uri.optional_query`, `uri.is_uri`, and `uri.string_or_uri`
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec JoseJwkRfc

namespace JoseUriRfc

theorem scheme_sound {text : Slice U8} {e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.scheme text e = ok true) : Rfc3986.Scheme (seg text.val 0 e.val) := by
  unfold uri.scheme at h
  by_cases zero : e = 0#usize
  · simp [zero] at h
  simp only [zero, ↓reduceIte] at h
  obtain ⟨o, read, h⟩ := bind_inv h
  obtain ⟨_, got⟩ := index_ok read
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have pos : 0 < e.val := by scalar_tac
  have rest := (run_fn_sound text 1#usize e .Scheme inside h).2 escapes_scheme
  have firstIs : text.val[0] = o := get_of got (by omega)
  exists o, seg text.val 1 e.val
  refine ⟨?_, is_alpha_true bRun, fun b member => rest b member⟩
  rw [seg_cons text.val pos (by omega), firstIs]

/-- `host [ ":" port ]`. -/
structure HostPort (l : Bytes) where
  host : Bytes
  port : Bytes
  spelled : l = host ++ port
  isHost : Rfc3986.Host host
  isPort : port = [] ∨ ∃ digits, (∀ b ∈ digits, Rfc3986.digit b) ∧ port = 58#u8 :: digits

theorem host_port_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.host_port text a e = ok true) : Nonempty (HostPort (seg text.val a.val e.val)) := by
  unfold uri.host_port at h
  by_cases empty : a = e
  · rw [empty, seg_self]
    exact ⟨{ host := [], port := [], spelled := rfl, isHost := .inr (.inr .nil), isPort := .inl rfl }⟩
  simp only [empty, ↓reduceIte] at h
  obtain ⟨o, oRead, h⟩ := bind_inv h
  obtain ⟨aIn, oGot⟩ := index_ok oRead
  have oIs : text.val[a.val] = o := get_of oGot aIn
  by_cases bracket : o = 91#u8
  · simp only [bracket, ↓reduceIte] at h
    obtain ⟨close, closeRun, h⟩ := bind_inv h
    by_cases ae : a.val ≤ e.val
    swap
    · rw [find_of_ge text a e 93#u8 (by omega), ok.injEq] at closeRun
      subst closeRun
      simp at h
    obtain ⟨c1, c2, _, c4⟩ := find_fn_sound text a e 93#u8 close ae closeRun
    by_cases closeEnd : close = e
    · simp [closeEnd] at h
    simp only [closeEnd, ↓reduceIte] at h
    have closeLt : close.val < e.val := by have := ne_of_val closeEnd; omega
    have closeIs : text.val[close.val] = 93#u8 := get_of (c4 closeLt) (by omega)
    have aLt : a.val < close.val := by
      rcases Nat.lt_or_eq_of_le c1 with lt | same
      · exact lt
      · exfalso
        have := closeIs
        simp only [← same, oIs, bracket] at this
        exact absurd this (by decide)
    obtain ⟨i1, i1Run, h⟩ := bind_inv h
    have i1v := add_ok i1Run
    replace i1v : i1.val = a.val + 1 := by scalar_tac
    obtain ⟨b, bRun, h⟩ := bind_inv h
    cases b
    · simp at h
    simp only [↓reduceIte] at h
    have literal := ip_inner_sound (by omega) bRun
    obtain ⟨i2, i2Run, h⟩ := bind_inv h
    have i2v := add_ok i2Run
    replace i2v : i2.val = close.val + 1 := by scalar_tac
    have hostSpelled : seg text.val a.val (close.val + 1) =
        [91#u8] ++ seg text.val i1.val close.val ++ [93#u8] := by
      rw [seg_cons text.val (by omega) aIn, oIs, bracket, i1v,
        seg_append text.val (by omega : a.val + 1 ≤ close.val) (by omega : close.val ≤ close.val + 1),
        seg_one text.val (by omega), closeIs]
      simp
    have host : Rfc3986.Host (seg text.val a.val (close.val + 1)) :=
      .inl ⟨_, literal, hostSpelled⟩
    by_cases closed : i2 = e
    · simp only [closed, ↓reduceIte] at h
      have : e.val = close.val + 1 := by rw [← closed, i2v]
      rw [this]
      exact ⟨{
        host := seg text.val a.val (close.val + 1), port := [], spelled := by simp,
        isHost := host, isPort := .inl rfl }⟩
    simp only [closed, ↓reduceIte] at h
    obtain ⟨o3, o3Read, h⟩ := bind_inv h
    obtain ⟨_, o3Got⟩ := index_ok o3Read
    by_cases colon : o3 = 58#u8
    swap
    · simp [colon] at h
    simp only [colon, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i4, i4Run, h⟩ := bind_inv h
    have i4v := add_ok i4Run
    replace i4v : i4.val = close.val + 2 := by scalar_tac
    have digits := (run_fn_sound text i4 e .Digit inside h).2 escapes_digit
    have i2Lt : i2.val < e.val := by have := ne_of_val closed; omega
    have colonIs : text.val[close.val + 1] = 58#u8 := by
      rw [i2v] at o3Got; rw [get_of o3Got (by omega), colon]
    refine ⟨{
      host := seg text.val a.val (close.val + 1),
      port := 58#u8 :: seg text.val i4.val e.val, spelled := ?_, isHost := host,
      isPort := .inr ⟨_, digits, rfl⟩ }⟩
    rw [seg_split text.val (by omega : a.val ≤ close.val + 1) (by omega) inside, colonIs, i4v]
  · simp only [bracket, ↓reduceIte] at h
    obtain ⟨colon, colonRun, h⟩ := bind_inv h
    by_cases ae : a.val ≤ e.val
    swap
    · have : e.val < a.val := by omega
      have : seg text.val a.val e.val = [] := by simp [seg]; omega
      rw [this]
      exact ⟨{ host := [], port := [], spelled := rfl, isHost := .inr (.inr .nil), isPort := .inl rfl }⟩
    obtain ⟨k1, k2, _, k4⟩ := find_fn_sound text a e 58#u8 colon ae colonRun
    obtain ⟨b, bRun, h⟩ := bind_inv h
    cases b
    · simp at h
    simp only [↓reduceIte] at h
    have regName := (run_fn_sound text a colon .RegName (by omega) bRun).1
    by_cases noPort : colon = e
    · rw [← noPort]
      exact ⟨{
        host := seg text.val a.val colon.val, port := [], spelled := by simp,
        isHost := .inr (.inr regName), isPort := .inl rfl }⟩
    simp only [noPort, ↓reduceIte] at h
    obtain ⟨i1, i1Run, h⟩ := bind_inv h
    have i1v := add_ok i1Run
    replace i1v : i1.val = colon.val + 1 := by scalar_tac
    have colonLt : colon.val < e.val := by have := ne_of_val noPort; omega
    have colonIs : text.val[colon.val] = 58#u8 := get_of (k4 colonLt) (by omega)
    have digits := (run_fn_sound text i1 e .Digit inside h).2 escapes_digit
    refine ⟨{
      host := seg text.val a.val colon.val, port := 58#u8 :: seg text.val i1.val e.val,
      spelled := ?_, isHost := .inr (.inr regName), isPort := .inr ⟨_, digits, rfl⟩ }⟩
    rw [seg_split text.val k1 colonLt inside, colonIs, i1v]

theorem authority_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.authority text a e = ok true) : Rfc3986.Authority (seg text.val a.val e.val) := by
  unfold uri.authority at h
  obtain ⟨at', atRun, h⟩ := bind_inv h
  by_cases ae : a.val ≤ e.val
  swap
  · have : seg text.val a.val e.val = [] := by simp [seg]; omega
    rw [this]
    exists [], [], []
    exact ⟨rfl, .inl rfl, .inr (.inr .nil), .inl rfl⟩
  obtain ⟨t1, t2, _, t4⟩ := find_fn_sound text a e 64#u8 at' ae atRun
  by_cases none : at' = e
  · simp only [none, ↓reduceIte] at h
    obtain ⟨hp⟩ := host_port_sound inside h
    exists [], hp.host, hp.port
    exact ⟨by simpa using hp.spelled, .inl rfl, hp.isHost, hp.isPort⟩
  simp only [none, ↓reduceIte] at h
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = at'.val + 1 := by scalar_tac
  have atLt : at'.val < e.val := by have := ne_of_val none; omega
  have atIs : text.val[at'.val] = 64#u8 := get_of (t4 atLt) (by omega)
  have info := (run_fn_sound text a at' .Userinfo (by omega) bRun).1
  obtain ⟨hp⟩ := host_port_sound inside h
  exists seg text.val a.val at'.val ++ [64#u8], hp.host, hp.port
  refine ⟨?_, .inr ⟨_, info, rfl⟩, hp.isHost, hp.isPort⟩
  have hsp : seg text.val (at'.val + 1) e.val = hp.host ++ hp.port :=
    (congrArg (fun k => seg text.val k e.val) iv.symm).trans hp.spelled
  rw [seg_split text.val t1 atLt inside, atIs, hsp]
  simp

/-! ## Paths -/

theorem run_head {P : Wire.Byte → Prop} {x : Wire.Byte} {t : Bytes} (h : Rfc3986.Run P (x :: t)) :
    P x ∨ x = 37#u8 := by
  cases h with
  | plain p _ => exact .inl p
  | escaped _ _ _ => exact .inr rfl

theorem slash_not_pchar : ¬ Rfc3986.pcharPlain 47#u8 := by
  simp [Rfc3986.pcharPlain, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit, Rfc3986.subDelim]

structure PathSegments (l : Bytes) where
  first : Bytes
  segments : List Bytes
  hf : Rfc3986.Run Rfc3986.pcharPlain first
  hs : ∀ s ∈ segments, Rfc3986.Segment s
  spelled : l = first ++ segments.flatMap (fun s => 47#u8 :: s)

theorem path_segments {l : Bytes} (h : Rfc3986.Run (Cls .Path) l) : Nonempty (PathSegments l) := by
  induction h with
  | nil => exact ⟨{ first := [], segments := [], hf := .nil, hs := by simp, spelled := rfl }⟩
  | @plain b rest pb _ ih =>
    obtain ⟨ps⟩ := ih
    by_cases slash : b.val = 47
    · have : b = 47#u8 := UScalar.eq_of_val_eq (by rw [slash]; rfl)
      subst this
      refine ⟨{
        first := [], segments := ps.first :: ps.segments, hf := .nil, hs := ?_,
        spelled := by simp [ps.spelled] }⟩
      intro s member
      rcases List.mem_cons.mp member with same | later
      · rw [same]; exact ps.hf
      · exact ps.hs s later
    · have pc : Rfc3986.pcharPlain b := by
        rcases pb with p | p
        · exact p
        · exact absurd p slash
      exact ⟨{
        first := b :: ps.first, segments := ps.segments, hf := .plain pc ps.hf,
        hs := ps.hs, spelled := by simp [ps.spelled] }⟩
  | @escaped high low rest hh hl _ ih =>
    obtain ⟨ps⟩ := ih
    exact ⟨{
      first := 37#u8 :: high :: low :: ps.first, segments := ps.segments,
      hf := .escaped hh hl ps.hf, hs := ps.hs, spelled := by simp [ps.spelled] }⟩

theorem path_abempty_of {l : Bytes} (h : Rfc3986.Run (Cls .Path) l)
    (start : l = [] ∨ l.head? = some 47#u8) : Rfc3986.PathAbempty l := by
  obtain ⟨ps⟩ := path_segments h
  cases hfirst : ps.first with
  | nil =>
    have hsp := ps.spelled
    rw [hfirst] at hsp
    exact ⟨ps.segments, ps.hs, by simpa using hsp⟩
  | cons x t =>
    exfalso
    have hsp := ps.spelled
    have hf := ps.hf
    rw [hfirst] at hsp hf
    rcases start with empty | head
    · rw [hsp] at empty; simp at empty
    · rw [hsp] at head
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at head
      subst head
      rcases run_head hf with p | p
      · exact slash_not_pchar p
      · exact absurd p (by decide)

theorem path_rootless_of {l : Bytes} (h : Rfc3986.Run (Cls .Path) l) (nonempty : l ≠ [])
    (noSlash : l.head? ≠ some 47#u8) : Rfc3986.PathRootless l := by
  obtain ⟨ps⟩ := path_segments h
  cases hfirst : ps.first with
  | nil =>
    exfalso
    have hsp := ps.spelled
    rw [hfirst] at hsp
    cases hseg : ps.segments with
    | nil =>
      rw [hseg] at hsp
      exact nonempty (by simpa using hsp)
    | cons s rest =>
      rw [hseg] at hsp
      exact noSlash (by rw [hsp]; simp)
  | cons x t =>
    have hsp := ps.spelled
    have hf := ps.hf
    rw [hfirst] at hsp hf
    exists x :: t, ps.segments.flatMap (fun s => 47#u8 :: s)
    exact ⟨⟨by simp, hf⟩, ⟨ps.segments, ps.hs, rfl⟩, hsp⟩

theorem hier_part_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.hier_part text a e = ok true) : Rfc3986.HierPart (seg text.val a.val e.val) := by
  unfold uri.hier_part at h
  by_cases empty : a = e
  · rw [empty, seg_self]; exact .inr (.inr (.inr rfl))
  simp only [empty, ↓reduceIte] at h
  obtain ⟨o, oRead, h⟩ := bind_inv h
  obtain ⟨aIn, oGot⟩ := index_ok oRead
  have oIs : text.val[a.val] = o := get_of oGot aIn
  by_cases ae : a.val < e.val
  swap
  · have : seg text.val a.val e.val = [] := by simp [seg]; omega
    rw [this]; exact .inr (.inr (.inr rfl))
  have cons := seg_cons text.val ae aIn
  by_cases slash : o = 47#u8
  swap
  · simp only [slash, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at h
    have path := (run_fn_sound text a e .Path inside h).1
    refine .inr (.inr (.inl (path_rootless_of path (by rw [cons]; simp) ?_)))
    rw [cons, oIs]; simpa using slash
  simp only [slash, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i1, i1Run, h⟩ := bind_inv h
  have i1v := add_ok i1Run
  replace i1v : i1.val = a.val + 1 := by scalar_tac
  by_cases one : i1 = e
  · have : e.val = a.val + 1 := by rw [← one, i1v]
    rw [this, seg_one text.val aIn, oIs, slash]
    exact .inr (.inl (.inl rfl))
  simp only [one, ↓reduceIte] at h
  have i1Lt : a.val + 1 < e.val := by have := ne_of_val one; omega
  obtain ⟨o2, o2Read, h⟩ := bind_inv h
  obtain ⟨i1In, o2Got⟩ := index_ok o2Read
  have o2Is : text.val[a.val + 1] = o2 := by rw [i1v] at o2Got; exact get_of o2Got (by omega)
  have cons2 := seg_cons text.val (a := a.val + 1) (b := e.val) i1Lt (by omega)
  by_cases slash2 : o2 = 47#u8
  swap
  · simp only [slash2, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at h
    have path := (run_fn_sound text i1 e .Path inside h).1
    rw [i1v] at path
    have rootless := path_rootless_of path (by rw [cons2]; simp) (by rw [cons2, o2Is]; simpa using slash2)
    obtain ⟨first, rest, hrl⟩ := rootless
    refine .inr (.inl (.inr ?_))
    exists first, rest
    refine ⟨hrl.1, hrl.2.1, ?_⟩
    rw [cons, oIs, slash, hrl.2.2]
    rfl
  simp only [slash2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i3, i3Run, h⟩ := bind_inv h
  have i3v := add_ok i3Run
  replace i3v : i3.val = a.val + 2 := by scalar_tac
  obtain ⟨slashAt, slashRun, h⟩ := bind_inv h
  obtain ⟨s1, s2, _, s4⟩ := find_fn_sound text i3 e 47#u8 slashAt (by omega) slashRun
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have auth := authority_sound (by omega) bRun
  have path := (run_fn_sound text slashAt e .Path inside h).1
  have ab := path_abempty_of path (by
    by_cases atEnd : slashAt.val = e.val
    · left; rw [atEnd, seg_self]
    · right
      rw [seg_cons text.val (by omega) (by omega), get_of (s4 (by omega)) (by omega)]
      rfl)
  refine .inl ?_
  exists seg text.val i3.val slashAt.val, seg text.val slashAt.val e.val
  refine ⟨auth, ab, ?_⟩
  rw [cons, oIs, slash, cons2, o2Is, slash2, ← i3v, seg_append text.val s1 s2]
  simp

theorem optional_query_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.optional_query text a e = ok true) :
    seg text.val a.val e.val = [] ∨ ∃ body, Rfc3986.Query body ∧ seg text.val a.val e.val =
      text.val[a.val]! :: body := by
  unfold uri.optional_query at h
  by_cases empty : a = e
  · rw [empty, seg_self]; exact .inl rfl
  simp only [empty, ↓reduceIte] at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = a.val + 1 := by scalar_tac
  by_cases ae : a.val < e.val
  swap
  · have : seg text.val a.val e.val = [] := by simp [seg]; omega
    exact .inl this
  have q := (run_fn_sound text i e .Query inside h).1
  rw [iv] at q
  refine .inr ⟨_, q, ?_⟩
  rw [seg_cons text.val ae (by omega), getElem!_pos text.val a.val (by omega)]

/-! ## The URI -/

theorem is_uri_effect (text : Slice U8) (accepted : uri.is_uri text = ok true) :
    JoseProtoSpec.Uri3986 text.val := by
  unfold uri.is_uri at accepted
  have h := accepted
  simp only at h
  obtain ⟨colon, colonRun, h⟩ := bind_inv h
  obtain ⟨c1, c2, _, c4⟩ := find_fn_sound text 0#usize (Slice.len text) 58#u8 colon (by simp) colonRun
  by_cases none : colon = Slice.len text
  · simp [none] at h
  simp only [none, ↓reduceIte] at h
  have lenv : (Slice.len text).val = text.val.length := rfl
  have colonLt : colon.val < text.val.length := by have := ne_of_val none; omega
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have sch := scheme_sound (by omega) bRun
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = colon.val + 1 := by scalar_tac
  obtain ⟨hash, hashRun, h⟩ := bind_inv h
  obtain ⟨h1, h2, _, h4⟩ := find_fn_sound text i (Slice.len text) 35#u8 hash (by omega) hashRun
  obtain ⟨question, questionRun, h⟩ := bind_inv h
  obtain ⟨q1, q2, _, q4⟩ := find_fn_sound text i hash 63#u8 question h1 questionRun
  obtain ⟨b1, b1Run, h⟩ := bind_inv h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  have hier := hier_part_sound (by omega) b1Run
  obtain ⟨b2, b2Run, h⟩ := bind_inv h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  have query := optional_query_sound (by omega) b2Run
  have fragment := optional_query_sound (by omega) h
  exists seg text.val 0 colon.val, seg text.val i.val question.val,
    seg text.val question.val hash.val, seg text.val hash.val text.val.length
  refine ⟨sch, hier, ?_, ?_⟩
  · rcases query with empty | ⟨body, isQuery, spelled⟩
    · exact .inl empty
    · refine .inr ⟨body, isQuery, ?_⟩
      have qLt : question.val < hash.val := by
        rcases Nat.lt_or_eq_of_le q2 with lt | same
        · exact lt
        · rw [same, seg_self] at spelled; simp at spelled
      rw [spelled, getElem!_pos text.val question.val (by omega), get_of (q4 qLt) (by omega)]
  · refine ⟨?_, ?_⟩
    · rcases fragment with empty | ⟨body, isQuery, spelled⟩
      · exact .inl (by rw [← lenv]; exact empty)
      · refine .inr ⟨body, isQuery, ?_⟩
        have hLt : hash.val < text.val.length := by
          rcases Nat.lt_or_eq_of_le (show hash.val ≤ text.val.length by omega) with lt | same
          · exact lt
          · rw [lenv, ← same, seg_self] at spelled; simp at spelled
        rw [← lenv, spelled, getElem!_pos text.val hash.val (by omega), get_of (h4 (by omega)) (by omega)]
    · have whole : text.val = seg text.val 0 text.val.length := by simp [seg]
      conv => lhs; rw [whole]
      rw [seg_split text.val (by omega : 0 ≤ colon.val) colonLt (le_refl _), get_of (c4 (by omega)) (by omega),
        ← iv, seg_append text.val (q1 : i.val ≤ question.val) (by omega : question.val ≤ text.val.length),
        seg_append text.val (q2 : question.val ≤ hash.val) (by omega : hash.val ≤ text.val.length)]
      simp

theorem string_or_uri_effect (text : Slice U8) (accepted : uri.string_or_uri text = ok true) :
    JoseProtoSpec.StringOrURI JoseProtoSpec.Uri3986 text.val := by
  unfold uri.string_or_uri at accepted
  simp only at accepted
  obtain ⟨found, foundRun, h⟩ := bind_inv accepted
  intro hasColon
  by_cases none : found = Slice.len text
  · exfalso
    obtain ⟨_, _, before, _⟩ := find_fn_sound text 0#usize (Slice.len text) 58#u8 found (by simp) foundRun
    have whole : seg text.val (0#usize).val found.val = text.val := by
      rw [none]; simp [seg]
    rw [whole] at before
    exact before _ hasColon rfl
  simp only [none, ↓reduceIte] at h
  exact is_uri_effect text h

/-! ## Acceptance witnesses for `uri.is_uri` and `uri.string_or_uri` -/

private theorem add_lit {x y z : Usize} (h : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨w, run, wv⟩ := JoseCodec.ok_of_spec (UScalar.add_spec (x := x) (y := y) (by
    have := z.hBounds
    rw [← h] at this
    scalar_tac))
  rw [run]
  congr
  apply UScalar.eq_of_val_eq
  rw [wv, h]

/-- `is_uri` accepts `"s:"`. -/
theorem is_uri_s_colon (text : Slice U8) (hv : text.val = [115#u8, 58#u8]) :
    uri.is_uri text = ok true := by
  have hlen : text.len = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, hv]
  have r0 : text.index_usize 0#usize = ok 115#u8 := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, hv]
  have r1 : text.index_usize 1#usize = ok 58#u8 := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, hv]
  have one : (0#usize : Usize) + 1#usize = ok 1#usize := add_lit (by simp)
  have two : (1#usize : Usize) + 1#usize = ok 2#usize := add_lit (by simp)
  have hcolon : uri.find text 0#usize 2#usize 58#u8 = ok 1#usize := by
    rw [find_step_ne text 0#usize 1#usize 2#usize 115#u8 58#u8 (by simp) r0 (by decide) one]
    exact find_at_match text 1#usize 2#usize 58#u8 (by simp) r1
  have hscheme : uri.run text 1#usize 1#usize .Scheme = ok true :=
    run_of_ge text 1#usize 1#usize .Scheme (by simp)
  have hhash : uri.find text 2#usize 2#usize 35#u8 = ok 2#usize :=
    find_of_ge text 2#usize 2#usize 35#u8 (by simp)
  have hq : uri.find text 2#usize 2#usize 63#u8 = ok 2#usize :=
    find_of_ge text 2#usize 2#usize 63#u8 (by simp)
  unfold uri.is_uri uri.scheme uri.hier_part uri.optional_query
  simp only [hlen]
  rw [hcolon]
  simp [r0, is_alpha_s, hscheme, two, hhash, hq]

/-- `string_or_uri` accepts the empty slice. -/
theorem string_or_uri_empty (text : Slice U8) (hv : text.val = []) :
    uri.string_or_uri text = ok true := by
  have hlen : text.len = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, hv]
  have hfind : uri.find text 0#usize 0#usize 58#u8 = ok 0#usize :=
    find_of_ge text 0#usize 0#usize 58#u8 (by simp)
  unfold uri.string_or_uri
  simp [hlen, hfind]

end JoseUriRfc
