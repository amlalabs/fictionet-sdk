import RfcAcceptance
import Http1EngineLengthBodyRfc
import Http1BridgeDecoder
import Http1BridgeEncoderState

/-! # HTTP/1.1 engine: the RFC acceptance test

`Http1EngineLengthBody.length_body_rfc` checked by `#rfc_acceptance` against
`rfc/http1` (`Http1Spec`): a server engine made by `Http1::new` with the
configuration of the engine's own tests is the satisfiability witness, and an
`advance` that completes a message declaring a 3-octet body with none of its
octets is the mutant the statement refutes (RFC 9112 6.3 item 6). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineAcceptance

/-! ## The mutant of `rules.Http1.advance` -/

/-- The mutant's one step: from `Head`, a head declaring a 3-octet body
queued as message 0 and the message read as complete at the next step; from
`Body`, the end of the message with none of its octets. -/
def mutStep {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Bool × Http1 B H K C HEAD LINES PENDING USER WIRE :=
  match s.read with
  | .Head =>
    (true, { s with
      read := .Body ⟨0#u64, 0#usize, false, false, false, ⟨false, false, false⟩⟩,
      decoder := { s.decoder with request := { s.decoder.request with kind := .Length 3#u64 } },
      user := ⟨s.user.slots.set 0#usize (some (Event.RequestHead 0#u64)), 0#usize, 1#usize⟩,
      connection := { s.connection with live := false } })
  | .Body rd =>
    (true, { s with
      read := .Head,
      user := ⟨s.user.slots.set 1#usize (some (Event.EndMessage rd.number 0#usize)),
        s.user.head, 2#usize⟩ })
  | _ => (false, s)

/-- `advance` replaced by `mutStep`: a recipient that takes a message whose
Content-Length is 3 as complete after 0 octets. -/
def mutAdvance {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (_aR : core.convert.AsRef B (Slice U8)) (_aM : core.convert.AsMut B (Slice U8))
    (_cB : core.clone.Clone B) (_hH : fields.Head H)
    (_kK : fictionet_proto_http1.http1.send.Knowledge K) (_cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Result (Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  ok (mutStep s)

/-! ## Fixtures: a server over `Unit` buffers and heads -/

def aRU : core.convert.AsRef Unit (Slice U8) := ⟨fun _ => ok (Slice.new U8)⟩
def aMU : core.convert.AsMut Unit (Slice U8) := ⟨fun _ => ok (Slice.new U8, fun _ => ())⟩
def cBU : core.clone.Clone Unit := { clone := ok }
def hHU : fields.Head Unit := ⟨fun _ => ok (Slice.new U8), fun _ => ok 0#usize, fun _ _ => ok none⟩
def kKU : fictionet_proto_http1.http1.send.Knowledge Unit :=
  ⟨fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false,
    fun _ _ _ => ok false, fun _ _ => ok none, fun _ _ _ => ok false, fun _ _ _ => ok false,
    fun _ _ => ok false⟩

/-- The configuration of the engine's own tests (`engines/http1/src/tests.rs`). -/
def cfg : Config where
  decoder :=
    { limits := { max_target := 256#usize, max_header := 512#usize, max_method := 16#usize,
                  max_trailer := 256#usize, max_field_line := 256#usize },
      max_content := 1048576#u64 }
  idle_timeout := none
  continue_wait := 1000#u64
  peer_known_11 := true
  user_octets := 48#usize
  transport_octets := 128#usize
  piece := 64#usize
  stream_segment := 256#usize
  stream_backing := 4096#usize
  failed_pipeline := false

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem queue_new_ok (T : Type) (N : Usize) :
    ∃ a, fictionet_core.queue.Queue.new T N = ok { slots := a, head := 0#usize, len := 0#usize } := by
  have hfn := core.array.from_fn.spec_stateless N
    (fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by
      simp [fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_spec hfn
  exact ⟨a, by unfold fictionet_core.queue.Queue.new; simp [ha]⟩

theorem table_new_ok (K V : Type) (N : Usize) :
    ∃ t, fictionet_core.table.Table.new K V N = ok t := by
  have hfn := core.array.from_fn.spec_stateless N
    (fictionet_core.table.Table.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPair K V N)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by
      simp [fictionet_core.table.Table.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPair.call_mut])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_spec hfn
  exact ⟨{ rows := a }, by unfold fictionet_core.table.Table.new; simp [ha]⟩

theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem usize_sub_eq (a b c : Usize) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem fits_ok :
    Http1.fits (B := Unit) (H := Unit) (K := Unit) (C := NoClock) 1024#usize 180#usize 1#usize 6#usize 6#usize
      aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock cfg = ok true := by
  simp [Http1.fits, cfg, rules.RULE_WRITES, rules.READ_WRITES,
    usize_add_eq 4#usize 2#usize 6#usize (by simp), usize_sub_eq 6#usize 5#usize 1#usize (by simp) (by simp)]

theorem server_ok :
    ∃ d, fictionet_proto_http1.http1.decoder.Decoder.impl.server 1024#usize 180#usize cfg.decoder
      = ok (some d) := by
  unfold fictionet_proto_http1.http1.decoder.Decoder.impl.server
    fictionet_proto_http1.http1.decoder.Decoder.new
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits cfg.decoder.limits 1024 180 := by
    simp [Http1BridgeDecoder.Fits, cfg]
    scalar_tac
  simp [this, fictionet_proto_http1.http1.lines.Scanner.new,
    fictionet_proto_http1.http1.chunk_line.ChunkLine.new,
    fictionet_proto_http1.http1.numeral.Numeral.new, fictionet_proto_http1.http1.decoder.bounds]

/-- `Http1::new` of the test configuration makes a server engine, reading a
head, with an empty application queue at slot 0. -/
theorem new_ok : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 180#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 180#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock cfg true () () = ok (some s0) ∧
    s0.read = .Head ∧ s0.user.head.val = 0 ∧ s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 180#usize) kKU ()
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu]
  exact ⟨_, rfl, rfl, by simp, by simp⟩

end Http1EngineAcceptance

open Http1EngineAcceptance

#rfc_acceptance Http1EngineLengthBody.length_body_rfc
  (witness :=
    let ⟨s0, hnew, _⟩ := new_ok
    ⟨Unit, Unit, Unit, NoClock, 1024#usize, 180#usize, 1#usize, 6#usize, 6#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock, cfg, true, (), (),
      s0, hnew, trivial⟩)
  (mutant rules.Http1.advance := @mutAdvance)
  (refutes := fun claim => by
    obtain ⟨s0, hnew, hread, hhead, hlen⟩ := new_ok
    have e0 : mutStep s0 = (true, (mutStep s0).2) := by
      unfold mutStep; rw [hread]
    have e1 : mutStep (mutStep s0).2 = (true, (mutStep (mutStep s0).2).2) := by
      unfold mutStep; rw [hread]
    -- Two `advance` steps of the mutant: the head of message 0 declaring 3
    -- octets, then the end of message 0 with none of them.
    have hrun := (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock cfg true () ()
      s0 hnew).1 2
      (fun i => if i = 0 then s0 else if i = 1 then (mutStep s0).2 else (mutStep (mutStep s0).2).2)
      (fun _ => 2) (fun _ => 0#u64) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
      (fun _ => none) (fun _ => none) rfl
      (by
        intro i hi
        match i, hi with
        | 0, _ => show ok (mutStep s0) = ok (true, (mutStep s0).2); exact congrArg ok e0
        | 1, _ =>
          show ok (mutStep (mutStep s0).2) = ok (true, (mutStep (mutStep s0).2).2)
          exact congrArg ok e1)
      0 0#u64 3#u64 (by decide) (by decide)
      (Or.inl ⟨by simp [mutStep, hread, hhead, hlen], ⟨_, rfl, by simp [mutStep, hread]⟩⟩)
    -- The trace read off the run is `[declared 3, complete]`.
    simp [mutStep, hread, hhead, hlen, List.range_succ] at hrun
    -- `complete` after 0 of the 3 declared octets.
    exact absurd ((hrun.2 [.declared 3] .complete [] rfl).1 rfl)
      (by simp [Http1Spec.LengthBodyEvent.received])
  )
  (pin := 6309858215661672121)

#rfc_coverage (spec := Http1Connection)
  Http1Spec.LengthBodyTraceOk => Http1EngineLengthBody.length_body_rfc
  Http1Spec.LengthBodyStopOk => not covered
