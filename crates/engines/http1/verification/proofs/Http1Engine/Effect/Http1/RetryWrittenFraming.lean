import Http1Engine.Effect.Http1.RetryWrittenLength

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

theorem joined (c : Chained h src fs) (key : U8) (j : Nat) (nmKey : Bytes)
    (eq : key.val = j) (pos : j ≠ 0) (lt : j < 8)
    (known : ∀ nm, (Http1Bridge.Field.knownRef nm).val = j ↔ ciEq nm nmKey = true) :
    ∃ i, http1.head.first_of h.section key = ok i ∧
      Field.JoinedOpt h.bytes h.rows i.val (combinedValue fs nmKey) := by
  obtain ⟨i, read, size⟩ := first_cast h.section key
  obtain ⟨_, zero, joinedValues, _⟩ := section_known h.bytes src h.rows fieldShape (rowsOf src)
    h.section fs c.index c.rows c.lines j nmKey pos lt known
  refine ⟨i, read, ?_⟩
  rw [size, eq]
  cases got : combinedValue fs nmKey with
  | none => exact zero.mpr got
  | some v => exact joinedValues v got

/-- The table counts the lines of each known field. -/
theorem counted (c : Chained h src fs) (key : U8) (j : Nat) (nmKey : Bytes)
    (eq : key.val = j) (pos : j ≠ 0) (lt : j < 8)
    (known : ∀ nm, (Http1Bridge.Field.knownRef nm).val = j ↔ ciEq nm nmKey = true) :
    ∃ n, http1.head.lines_of h.section key = ok n ∧ n.val = countOf fs nmKey := by
  obtain ⟨n, read, size⟩ := lines_cast h.section key
  refine ⟨n, read, ?_⟩
  rw [size, eq]
  exact (section_known h.bytes src h.rows fieldShape (rowsOf src) h.section fs c.index c.rows
    c.lines j nmKey pos lt known).1

theorem expectations (c : Chained h src fs) (sender : Bool) :
    ∃ i e, http1.head.first_of h.section http1.field.EXPECT = ok i ∧
      http1.field.expect h.bytes h.rows i sender = ok e := by
  obtain ⟨i, read, spec⟩ := joined c _ _ _ EXPECT_val (by decide) (by decide) knownRef_expect
  exact ⟨i, _, read, Field.expect_spec _ _ _ _ spec sender⟩

variable {K : Type} {L : Usize} (api : Knowledge K)

theorem lists (c : Chained h src fs) (e : Encoder K L) :
    ∃ b, Encoder.lists api e h.bytes h.rows h.section = ok b := by
  obtain ⟨i, read, spec⟩ := joined c _ _ _ CONNECTION_val (by decide) (by decide) knownRef_connection
  obtain ⟨_, _, first, checked⟩ := expectations c true
  simp only [Encoder.lists, read, first, Field.connection_spec _ _ _ _ spec true, checked, bind_ok]
  exact ⟨_, rfl⟩

private theorem host (c : Chained h src fs) (v : http1.start.Version) :
    ∃ b, http1.head.host_ok h.bytes h.rows h.section v = ok b := by
  have details := section_known h.bytes src h.rows fieldShape (rowsOf src) h.section fs
    c.index c.rows c.lines 1 (str "Host") (by decide) (by decide) knownRef_host
  refine details.elim fun num rest => rest.elim fun _ more => more.elim fun _ spec => ?_
  have one := spec.1
  obtain ⟨n, lines, val⟩ := lines_cast h.section http1.field.HOST
  refine ⟨_, Head.host_ok_spec _ _ _ _ fs n lines (by rw [val, HOST_val, num]; rfl) ?_⟩
  intro x single
  refine (one x single).elim fun k found => found.elim fun row data =>
    data.elim fun start info => ?_
  obtain ⟨atRow, lo, hi, value⟩ := info
  obtain ⟨i, first, idx⟩ := first_cast h.section http1.field.HOST
  rw [HOST_val, start] at idx
  apply Exists.intro i
  apply Exists.intro row
  simp only [first, true_and]
  constructor
  · simp [Head.row_eq, wsub_val _ _ (show (1#usize : Usize).val ≤ i.val by scalar_tac), idx, atRow]
  · have left := Head.cast32 row.value_start
    have right := Head.cast32 row.value_end
    rw [host_value_ref _ _ _ (by rw [left, right]; exact lo) (by rw [right]; exact hi),
      left, right, ← value, Field.seg_eq _ lo hi, specBytes_drop']

private theorem framing (c : Chained h src fs) (request : Bool) (most : U64) :
    ∃ result, http1.head.framing h.bytes h.rows h.section request true most = ok result := by
  obtain ⟨_, _, cl, length⟩ := content_length c most
  obtain ⟨i, te, chain⟩ := joined c _ _ _ TRANSFER_ENCODING_val (by decide) (by decide) knownRef_te
  simp only [http1.head.framing, cl, te, bind_ok]
  split
  · rename_i present
    split
    · exact ⟨_, rfl⟩
    · cases got : combinedValue fs (str "Transfer-Encoding") with
      | none =>
        rw [got, Field.JoinedOpt] at chain
        simp [chain] at present
      | some v =>
        rw [got, Field.JoinedOpt] at chain
        have bound := (combined_le fs _ v got).trans c.size
        obtain ⟨_, checked, _⟩ := Field.transfer_encoding_spec _ _ _ _ chain (by omega) true
        simp only [checked, bind_ok, lift]
        repeat' first | exact ⟨_, rfl⟩ | split
  · rw [length, bind_ok]
    repeat' first | exact ⟨_, rfl⟩ | split

theorem framed (c : Chained h src fs) (request : Bool) (kind : http1.head.BodyKind) :
    ∃ b, http1.encoder.framed_as h.bytes h.rows h.section request kind = ok b := by
  obtain ⟨_, frame⟩ := framing c request core.num.U64.MAX
  have same (a : http1.head.BodyKind) : ∃ b, http1.encoder.same_kind a kind = ok b := by
    cases a <;> cases kind <;> exact ⟨_, rfl⟩
  simp only [http1.encoder.framed_as, frame, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | exact same _ | split

theorem request_ok (c : Chained h src fs) (e : Encoder K L) (kind : http1.head.BodyKind) :
    ∃ b, Encoder.request_ok api e h.bytes h.rows h.section kind = ok b := by
  obtain ⟨_, valid⟩ := host c e.version
  obtain ⟨_, list⟩ := lists api c e
  obtain ⟨_, body⟩ := framed c true kind
  simp only [Encoder.request_ok, valid, Head.lines_of_spec, at_least_11_spec, list, body, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split | rw [bind_ok]

end Http1EnginePorts.Sender
