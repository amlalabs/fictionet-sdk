import Http1Engine.Effect.Http1.RetryOfferScan
import Http1Engine.Effect.Http1.RetryOfferSection
import Http1Engine.Effect.Proto.Decoder

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

open Http1EngineRuns http1.decoder

variable {H L : Usize} {d next : Decoder H L} {st : Step}

def Ready (d : Decoder H L) : Prop :=
  d.server = true → Limits H d.head_bounds ∧
    (d.state = .Head → Scan H d.head_bounds d.scanner d.rows)

def Report (d : Decoder H L) (ev : Option Event) : Prop :=
  ev = some .RequestHead ∨ (∃ err, ev = some (.RejectedHead err)) →
    Packed d.rows.val d.fields.val H.val

/-- A body outside the chunked reader. One with a length still has octets
to come. -/
def Plain (d : Decoder H L) : Prop :=
  match d.state with
  | .Length left => left ≠ 0#u64
  | .UntilClose | .Finish | .Stopped _ => True
  | _ => False

def BodyStart (d : Decoder H L) : Prop :=
  Plain d ∨ (d.state = .ChunkSize ∧ http1.chunk_line.ChunkLine.new d.budget false = ok d.line)

theorem BodyStart.away (start : BodyStart d) : d.state ≠ .Head := by
  intro head
  simp [BodyStart, Plain, head] at start

theorem enter {kind out} (run : d.enter kind out = ok (next, st)) :
    BodyStart next ∧ next.rows = d.rows ∧ next.fields = d.fields := by
  unfold Decoder.enter Decoder.chunk_line at run
  invert run <;> cases ok_eq_ok.mp run <;> simp_all [BodyStart, Plain]
  rename_i more
  exact more

theorem done {rest f out} (lim : Limits H d.head_bounds)
    (raw : Raw d.rows.val d.scanner.count.val H.val)
    (run : d.request_done rest f out = ok (next, st)) :
    next.state ≠ .Head ∧ Packed next.rows.val next.fields.val H.val := by
  unfold Decoder.request_done at run
  obtain ⟨ext, _, run⟩ := bind_eq_ok.mp run
  refine (bind_eq_ok.mp run).elim fun res pair => ?_
  obtain ⟨rh, rows, verdict⟩ := res
  obtain ⟨read, run⟩ := pair
  have packed : Packed rows.val d.scanner.count.val H.val := by
    cases f <;> simp only [lift, bind_ok, Array.to_slice_mut] at read
    all_goals obtain ⟨_, _, read⟩ := bind_eq_ok.mp read
    all_goals try cases ok_eq_ok.mp read; exact raw.packed
    all_goals
      refine (bind_eq_ok.mp read).elim fun result pair => ?_
      obtain ⟨v, rs, r⟩ := result
      obtain ⟨step, read⟩ := pair
      have post := request lim (s := d.scanner) (rows := Array.to_slice d.rows) (by simpa) step
      simp only [uncurry_apply_pair] at read
      cases ok_eq_ok.mp read
      rw [Array.from_slice_val _ _ (by rw [post.1]; simp)]
      exact post.2
  simp only [uncurry_apply_pair] at run
  cases verdict
  · obtain ⟨ne, rowsEq, fieldsEq⟩ := enter run
    rw [rowsEq, fieldsEq]
    exact ⟨ne.away, packed⟩
  · unfold Decoder.stop at run
    cases ok_eq_ok.mp run; exact ⟨by simp, packed⟩
  · cases ok_eq_ok.mp run; exact ⟨by simp, packed⟩

end Http1EnginePorts.Offer
