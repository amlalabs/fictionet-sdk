import Http1Engine.Effect.Http1.RetryWritten

/-! # The head of the error response, line by line

The status line and each field fit in the room the engine keeps for them, so
the encoder takes every one. -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K) {base e : Encoder K L} {out : Slice U8}
  {status : U16} {fs : List Field} {n : Nat}

/-- A response head with the fields `fs`, of `n` octets so far, that `base` began. -/
structure Opening (base : Encoder K L) (status : U16) (fs : List Field) (n : Nat)
    (e : Encoder K L) (out : Slice U8) : Prop where
  written : Written e out fs
  values : ∀ f ∈ fs, fieldValueB f.value = true
  room : out.val.length = 128
  filled : e.filled.val = n
  start : e.start_end.val = 13
  code : e.status = status
  version : e.version = http1.start.Version.HTTP_11
  response : e.request = false
  limits : e.limits = base.limits

/-- The status line of an error is 13 octets, and its line end two more. -/
theorem status_opens (idle : base.state = .Idle) (room : out.val.length = 128)
    (range : 100 ≤ status.val ∧ status.val ≤ 599) {reason : Slice U8} (empty : reason.val = []) :
    ∃ e o, Encoder.status_line api base out http1.start.Version.HTTP_11 status reason =
      ok (.Ok (), e, o) ∧ Opening base status [] 15 e o := by
  have modern : (Encoder.versionOf http1.start.Version.HTTP_11 == http11 ||
      Encoder.versionOf http1.start.Version.HTTP_11 == http10) = true := by
    rw [version_HTTP_11_eq]
    decide +kernel
  obtain ⟨line, r, more⟩ :=
    Encoder.status_line_spec api base idle out http1.start.Version.HTTP_11 status reason modern range
  obtain ⟨e, o, more⟩ := more
  obtain ⟨run, text, checks⟩ := more
  have taken := checks.2.2.2
  have size : line.length = 13 := by
    rw [← Http1ChunkLine.specBytes_length, text, version_HTTP_11_eq, empty]
    rfl
  have parsed := Encoder.parse_render
    (StatusLine.mk (Encoder.versionOf http1.start.Version.HTTP_11) status.val
      (Http1ChunkLine.specBytes reason.val)) (Encoder.sendable_valid _ modern) (by simp; omega)
  rw [ite_eq_left (by rw [empty]; rfl), ← text] at parsed
  obtain ⟨w, rfl, wide, last⟩ := taken (by omega) parsed
  obtain ⟨bytes, rfl⟩ := last
  have long : o.val.length = 128 := by rw [bytes, Encoder.overwrite_length, room]
  exact ⟨_, o, run, {
    written := .empty rfl rfl (by rw [long]; simp; omega)
    values := by simp
    room := long
    filled := by simp; omega
    start := by
      have two : (2#usize : Usize).val = 2 := rfl
      simp only
      rw [wsub_val _ _ (by omega), two]
      omega
    code := rfl, version := rfl, response := rfl, limits := rfl }⟩

/-- A valid field that fits is written behind the others. -/
theorem Opening.field (open_ : Opening base status fs n e out) (nm v : Slice U8)
    (good : Encoder.fieldOk false ⟨sb nm, sb v⟩ = true) (rows : fs.length < L.val)
    {size : Nat} (long : (sb nm).length + (sb v).length + 2 = size) (room : n + size + 2 ≤ 128)
    (line : size ≤ base.limits.max_field_line.val) :
    ∃ e₂ o, Encoder.field api e out nm v = ok (.Ok (), e₂, o) ∧
      Opening base status (fs ++ [⟨sb nm, sb v⟩]) (n + size + 2) e₂ o := by
  obtain ⟨text, r, more⟩ :=
    Encoder.field_spec api e false (.inl ⟨open_.written.st, rfl⟩) out nm v
  obtain ⟨e₂, o, more⟩ := more
  obtain ⟨run, octets, _, checks⟩ := more
  have taken := And.right (And.right (And.right (And.right (And.right (And.right checks)))))
  have length : text.length = size := by
    rw [octets, ← long]
    simp [sb, Http1ChunkLine.specBytes_length]
    omega
  have := open_.filled
  have := open_.room
  obtain ⟨we, w, table, more⟩ := taken good (by rw [open_.written.cnt]; exact rows) (by omega)
    (by omega) (by simp) (fun _ => by rw [open_.limits]; omega)
  obtain ⟨stop, wide, rfl, last⟩ := more
  obtain ⟨bytes, _, rfl⟩ := last
  refine ⟨_, o, run, { open_ with
    written := (written_field api open_.written run).1
    values := ?_
    room := by rw [bytes, Encoder.overwrite_length, open_.room]
    filled := by simp only; omega }⟩
  intro f mem
  rcases List.mem_append.mp mem with old | new
  · exact open_.values f old
  · obtain rfl := List.mem_singleton.mp new
    simp only [Encoder.fieldOk, sendFieldB, Bool.and_eq_true] at good
    exact good.1.1.2

end Http1EnginePorts.Sender
