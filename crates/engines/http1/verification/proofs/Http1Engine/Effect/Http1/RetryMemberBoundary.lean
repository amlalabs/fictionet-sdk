import Http1Engine.Top.RetryFinishWith
import Http1Engine.Effect.Fields.At
import Http1Engine.Effect.Fields.Part

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open Http1EngineLengthBody (bind_eq_ok uadd_ok)

set_option autoImplicit false

namespace Http1RetryBoundary

private def letters : List U8 :=
  [99#u8, 111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8, 110#u8]

private def connectionName := (Array.make 10#usize letters (by rfl)).to_slice

/-- The slice model includes the largest unsigned length. Both spans may
refer to the same octets. -/
def octets : Slice U8 :=
  Slice.from (letters ++ List.replicate (Usize.max - 10) 97#u8) (by
    simp only [List.length_append, List.length_replicate, show letters.length = 10 from rfl]
    scalar_tac)

theorem size : octets.val.length = Usize.max := by
  simp only [octets, Slice.from_val, List.length_append, List.length_replicate,
    show letters.length = 10 from rfl]
  scalar_tac

private theorem lowerBound {b : U8} (mem : b ∈ octets.val) : 97 ≤ b.val := by
  rw [octets, Slice.from_val, List.mem_append, List.mem_replicate] at mem
  rcases mem with small | ⟨_, rfl⟩
  · have h : ∀ c ∈ letters, 97 ≤ c.val := by decide
    exact h b small
  · decide

private theorem scan (i : Usize) {answer}
    (run : fields.member_loop0 octets i .Outside true = ok answer) :
    answer = (octets.len, true) := by
  rw [fields.member_loop0.eq_1] at run
  split at run
  · rename_i more
    have inside : i.val < octets.val.length := by simpa [Slice.len] using more
    have large := lowerBound (List.getElem_mem inside)
    rw [at_spec _ _ inside, bind_ok] at run
    have wide := core.convert.num.FromU16U8.from_val_eq (octets.val[i.val]'inside)
    simp only at run
    split at run
    · rename_i h; rw [h] at wide; change 44 = _ at wide; omega
    · rename_i h; rw [h] at wide; change 34 = _ at wide; omega
    · simp only [bind_ok, uncurry_apply_pair] at run
      obtain ⟨j, inc, rest⟩ := bind_eq_ok.mp run
      have := uadd_ok inc
      exact scan j rest
  · have same : i = octets.len := by
      rename_i stopped
      simp [Slice.len, size] at stopped
      apply UScalar.eq_of_val_eq
      simp [Slice.len, size]
      scalar_tac
    rw [same] at run
    exact (Result.ok_injective run).symm
termination_by Usize.max - i.val
decreasing_by scalar_tac

theorem member_ne {from_ : Usize} {m : fields.Member} :
    fields.member octets from_ ≠ ok m := by
  intro run
  unfold fields.member at run
  obtain ⟨pair, read, run⟩ := bind_eq_ok.mp run
  rw [scan _ read] at run
  simp only [uncurry_apply_pair, ↓reduceIte, bind_ok] at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨j, inc, _⟩ := bind_eq_ok.mp run
  have := uadd_ok inc
  simp only [Slice.len, size] at this
  scalar_tac

private theorem same (s : Slice U8) (i : Usize) :
    fields.same_loop s s i true = ok true := by
  rw [fields.same_loop.eq_1]
  split
  · rename_i less
    have valid : i.val < s.val.length := by simpa [Slice.len] using less
    have lower (b : U16) : ∃ v, fields.lower b = ok v := by
      simp only [fields.lower, lift, bind_ok]
      split
      · split
        · obtain ⟨_, add, _⟩ := Library.ok_of_spec
            (U16.add_spec (x := b) (y := 32#u16) (by scalar_tac))
          exact ⟨_, add⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨_, read⟩ := lower (core.convert.num.FromU16U8.from (s.val[i.val]'valid))
    obtain ⟨j, inc, step⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    simp only [at_spec s i valid, bind_ok, read, decide_true, inc]
    exact same s j
  · rfl
termination_by s.val.length - i.val
decreasing_by scalar_tac

private theorem line_ne (facts next : fields.Facts) :
    fields.line facts connectionName octets ≠ ok next := by
  have eq : fields.same connectionName connectionName = ok true := by
    simp only [fields.same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, same]
  intro run
  unfold fields.line at run
  simp only [lift, bind_ok] at run
  obtain ⟨b, test, run⟩ := bind_eq_ok.mp run
  have yes := Result.ok_injective (test.symm.trans eq)
  subst b
  simp only [↓reduceIte] at run
  obtain ⟨_, found, _⟩ := bind_eq_ok.mp run
  unfold fields.has_member at found
  rw [fields.has_member_loop.eq_1] at found
  simp only [UScalar.zero_le, decide_true] at found
  obtain ⟨_, read, _⟩ := bind_eq_ok.mp found
  exact member_ne read

abbrev Field := fictionet_proto_http1.http1.decoder.Field

def head : fields.Head Field where
  octets _ := ok octets
  fields _ := ok 1#usize
  field f _ := ok (some { f with
    «name» := { fictionet_codec.parse.Span.EMPTY with «end» := 10#usize }
    value := { fictionet_codec.parse.Span.EMPTY with «end» := octets.len } })

theorem reads : HeadCalls head := ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩

private theorem namePart : fields.part octets 0#usize 10#usize = ok connectionName := by
  obtain ⟨v, run, text⟩ := part_spec octets 0#usize 10#usize (by simp) (by rw [size]; scalar_tac)
  rw [run]
  apply congrArg ok
  apply Slice.ext
  rw [text, octets, Slice.from_val]
  change ((letters ++ _).take letters.length).drop 0 = letters
  simp

theorem whole : fields.part octets 0#usize octets.len = ok octets := by
  obtain ⟨v, run, text⟩ := part_spec octets 0#usize octets.len (by simp) (by simp [Slice.len])
  rw [run]
  apply congrArg ok
  apply Slice.ext
  simpa [Slice.len] using text

theorem facts_ne (f : Field) (facts : fields.Facts) : fields.facts_of head f ≠ ok facts := by
  intro run
  simp only [fields.facts_of, head, bind_ok, fictionet_codec.parse.Span.EMPTY] at run
  rw [fields.facts_of_loop.eq_1] at run
  simp only [show (0#usize < 1#usize) from by decide, ↓reduceIte, bind_ok,
    namePart, whole] at run
  obtain ⟨next, line, _⟩ := bind_eq_ok.mp run
  exact line_ne fields.Facts.NONE next line

variable {B K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B Field K C HEAD LINES PENDING USER WIRE}

/-- A ready server with an outstanding request must read the field facts
before it can return from any response branch. -/
theorem respond_ne {info} (server : s.server = true) (ready : s.write = .Ready)
    (oldest : connection.Rules.oldest s.rules = ok (some info))
    (f : Field) (response : rules.ResponseMessage) (room : B) (drain : Bool) (result) :
    rules.Http1.respond aR aM cB head kK cC s f response room drain ≠ ok result := by
  intro run
  cases (respond_iff aR aM cB head kK cC _ _ _ _ _ _).mp run with
  | notReady bad _ => simp [server, ready] at bad
  | noOldest _ _ no _ => rw [oldest] at no; cases Result.ok_injective no
  | _ => exact facts_ne f _ (by assumption)

theorem reached_new {opened config server knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB head kK cC opened config server knowledge clock =
      ok (some s)) : RetryReached aR aM cB head kK cC s := by
  unfold RetryReached
  apply Exists.intro (fun _ => some s)
  apply Exists.intro 0
  apply Exists.intro opened
  apply Exists.intro config
  apply Exists.intro server
  apply Exists.intro knowledge
  apply Exists.intro clock
  apply Exists.intro s
  simp [made]

/-- Even with no pending request, the public call reads these same facts
while checking the required room, before dispatch. -/
theorem response_preflight_ne {opened config knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB head kK cC opened config true knowledge clock =
      ok (some s))
    (available : rules.Http1.takes_command aR aM cB head kK cC s = ok true)
    (now f ctx version status reason room kind drain result) :
    Http1.take_above aR aM cB head kK cC s now
      (.Response f ctx version status reason room kind drain) ≠ ok result := by
  have live : s.connection.live = true := by
    cases (http1_new_iff aR aM cB head kK cC opened _ _ _ _ _).mp made with
    | unfit _ eq | noDecoder _ _ eq => cases eq
    | created _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq fields =>
      cases Option.some.inj eq
      exact fields.live_eq
  intro run
  simp only [Http1.take_above, rules.Http1.room_above, available, bind_ok, ↓reduceIte] at run
  obtain ⟨_, short, _⟩ := bind_eq_ok.mp run
  simp only [rules.Http1.short_room, live, ↓reduceIte] at short
  iterate 2 obtain ⟨_, _, short⟩ := bind_eq_ok.mp short
  obtain ⟨facts, read, _⟩ := bind_eq_ok.mp short
  exact facts_ne f facts read

end Http1RetryBoundary

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- A response that actually returned a room requirement has already
completed both reads needed to select a response handler. -/
theorem response_reads_of_room {now f ctx version status reason room kind drain returned needed next}
    (refused : Http1.take_above aR aM cB hH kK cC s now
      (.Response f ctx version status reason room kind drain) = ok (.Err (.Room returned needed), next)) :
    (∃ facts, fields.facts_of hH f = ok facts) ∧
    (∃ oldest, connection.Rules.oldest s.rules = ok oldest) := by
  unfold Http1.take_above at refused
  obtain ⟨available, _, refused⟩ := bind_eq_ok.mp refused
  cases available with
  | false => simp at refused
  | true =>
    simp only [↓reduceIte] at refused
    obtain ⟨count, short, refused⟩ := bind_eq_ok.mp refused
    cases count with
    | none =>
      iterate 2 obtain ⟨_, _, refused⟩ := bind_eq_ok.mp refused
      cases Result.ok_injective refused
    | some _ =>
      unfold rules.Http1.short_room at short
      split at short
      · iterate 2 obtain ⟨_, _, short⟩ := bind_eq_ok.mp short
        obtain ⟨facts, read, short⟩ := bind_eq_ok.mp short
        obtain ⟨oldest, first, _⟩ := bind_eq_ok.mp short
        exact ⟨⟨facts, read⟩, ⟨oldest, first⟩⟩
      · simp at short

end Http1EnginePorts
