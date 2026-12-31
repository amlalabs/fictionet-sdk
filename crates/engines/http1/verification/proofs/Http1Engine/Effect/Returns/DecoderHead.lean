import Http1Engine.Effect.Returns.DecoderBounds
import Http1Engine.Effect.Returns.DecoderReject
import Http1Engine.Effect.Returns.DecoderEnd
import Http1Engine.Effect.Returns.DecoderData
import Http1Reference.ClientOk
import Http1Properties.ServerWitness

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

private theorem method_witness (asked : http1.head.Asked) :
    ∃ m : Slice U8, http1.head.asked m = ok asked := by
  cases asked with
  | Other =>
    refine ⟨Slice.from [] (by simp), ?_⟩
    rw [Http1Bridge.Head.asked_spec]
    rfl
  | Head =>
    refine ⟨Slice.from [72#u8, 69#u8, 65#u8, 68#u8] (by scalar_tac), ?_⟩
    rw [Http1Bridge.Head.asked_spec]
    rfl
  | Connect =>
    refine ⟨Slice.from [67#u8, 79#u8, 78#u8, 78#u8, 69#u8, 67#u8, 84#u8] (by scalar_tac), ?_⟩
    rw [Http1Bridge.Head.asked_spec]
    rfl

def requestChoices (config : http1.head.Config) : Choices :=
  { serverChoices with maxContent := config.max_content.val }

theorem request_strict (config : http1.head.Config) : StrictServer (requestChoices config) := by
  have spec := Http1Spec.Properties.serverChoices_strict
  exact {
    toStrictLines := by constructor <;> rfl
    lenient := spec.lenient
    fold := spec.fold
    clte := spec.clte
    repeated := spec.repeated
    empties := spec.empties }

private theorem empty_head (head : d.state = .Head) (empty : seg.val = []) :
    Returns (d.step seg) := by
  obtain ⟨rest, tail, bytes⟩ := Http1Bridge.tail_spec seg 0#usize
  have none : core.slice.Slice.is_empty rest = ok true := by
    simp [core.slice.Slice.is_empty, bytes, empty]
  rw [Decoder.step, Decoder.step_loop.eq_1]
  simp only [Decoder.advance, head, Http1DecoderBody.head_eq, tail, bind_ok, none,
    ↓reduceIte, uncurry_apply_pair]
  rw [Decoder.step_loop.eq_1]
  exact ⟨_, rfl⟩

theorem size_request (valid : DecoderBounds d) :
    let lim := serverLim d.config.limits
    (∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < H.val) ∧
    lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296 := by
  have fits := valid.fits.1
  have narrow := (And.right valid.fits).2.2.1
  constructor
  · intro w n within quiet
    have limit := unsettled_le _ w n within quiet
    dsimp [serverLim] at limit
    omega
  · dsimp [serverLim]
    omega


/-- With no input consumed, a head may wait for data or reject it. -/
def HeadZero (st : Step) : Prop :=
  st.consumed.val = 0 →
    (st.event = none ∧ st.stop = none) ∨
    (st.stop ≠ none ∧ ((∃ err, st.event = some (.RejectedHead err)) ∨
      ∃ err, st.event = some (.RejectedResponse err)))

structure HeadResult (seg : Slice U8) (d : Decoder H L) (st : Step) : Prop where
  ready : HeadReady d
  zero : HeadZero st
  quiet : st.event = none → st.stop = none
  eats : Eats seg st

private theorem later {B : LB} {q : Bytes} (still : NoDec B q q.length) (ne : seg.val ≠ []) :
    q.length < settledAt B (q ++ Http1Bridge.sb seg) := by
  cases result : first B (q ++ Http1Bridge.sb seg) with
  | none =>
    rw [settledAt_none result, List.length_append, Http1Rfc.sb_length]
    have := List.length_pos_of_ne_nil ne
    omega
  | some pair =>
    obtain ⟨k, v⟩ := pair
    rw [settledAt_some result]
    exact settled_after _ _ _ still ⟨_, rfl⟩ result

private theorem request_turn (valid : DecoderBounds d) (server : d.server = true)
    (prefixAt : PrefixAt d (srvLB (serverLim d.config.limits))) (ne : seg.val ≠ []) :
    Returns (d.step seg) ∧
      ∀ {st next}, d.step seg = ok (st, next) → HeadResult seg next st := by
  cases prefixAt with
  | scan scan head tracked stop =>
    rename_i bd q
    obtain ⟨room, bound⟩ := size_request valid
    constructor
    · obtain ⟨_, _, read⟩ := step_head_total _ _ (request_strict d.config) rfl rfl scan room bound d q head
        server rfl rfl rfl seg ne
      exact ⟨_, read⟩
    · intro st next run
      have post := step_head _ _ (request_strict d.config) rfl rfl scan room bound d q head server rfl rfl rfl seg ne run
      refine {
        ready := ?_, zero := ?_, eats := ?_
        quiet := request_quiet head.state server run }
      rotate_right
      · intro silent moving
        refine (post.1 (Classical.byContradiction fun done => ?_)).2.2.1
        exact (post.2 done).1 silent moving
      · intro still
        have quiet := head_quiet head.state run still
        have more := Classical.byContradiction fun done => (post.2 done).1 quiet.1 quiet.2
        have info := decoder_step_meta _ _ run
        simp only [headProfile, info.server, info.config, server, ↓reduceIte]
        have incomplete := (post.1 more).2.2.2
        exact .scan scan incomplete.1 tracked stop
      intro zero
      have kinds := decoder_step_head_enter d seg head.state run
      cases kinds.server_event server with
      | none ev => exact .inl ⟨ev, request_quiet head.state server run ev⟩
      | rejectedHead err ev =>
        have reject : ∃ e, st.event = some (.RejectedHead e) := ⟨err, ev⟩
        exact .inr ⟨kinds.rejected_head_stops err ev, .inl reject⟩
      | requestHead ev =>
        have done : (ref (srvLB (serverLim d.config.limits)) (q ++ Http1Bridge.sb seg)).out ≠ .more := by
          intro more
          have none := (post.1 more).1
          rw [ev] at none
          contradiction
        have atEnd := ((post.2 done).2.2 ev).1
        have past := later head.nodec ne
        omega

private theorem response_turn (valid : DecoderBounds d) (client : d.server = false)
    (prefixAt : PrefixAt d (cltB (serverLim d.config.limits))) (ne : seg.val ≠ []) :
    Returns (d.step seg) ∧
      ∀ {st next}, d.step seg = ok (st, next) → HeadResult seg next st := by
  cases prefixAt with
  | scan scan head tracked stop =>
    rename_i bd q
    obtain ⟨m, asked⟩ := method_witness d.asked
    have need := valid.fits.2.1
    simp only [Http1BridgeDecoder.respNeed, client, Bool.false_eq_true, ↓reduceIte] at need
    have room : respMax (serverLim d.config.limits) ≤ H.val := by
      dsimp [respMax, serverLim]
      omega
    have bound : respMax (serverLim d.config.limits) < 4294967296 := by
      have := (And.right valid.fits).2.2.1
      omega
    constructor
    · obtain ⟨_, _, read⟩ := step_client_ok _ _ clientChoices_strict rfl rfl scan room bound
        d q head client m asked seg
      exact ⟨_, read⟩
    · intro st next run
      have post := step_response_head _ _ clientChoices_strict rfl rfl scan room bound d q head
        client m asked seg ne run
      have wait (silent : st.event = none) :
          (ref (cltB (serverLim d.config.limits)) (q ++ Http1Bridge.sb seg)).out = .more :=
        Classical.byContradiction fun done => by simpa [silent] using (post.2 done).1
      refine {
        ready := ?_, zero := ?_
        quiet := fun silent => (post.1 (wait silent)).2.1
        eats := fun silent _ => (post.1 (wait silent)).2.2.1 }
      · intro still
        have quiet := head_quiet head.state run still
        have more := Classical.byContradiction fun done => by
          have ev := (post.2 done).1
          simp [quiet.1] at ev
        have info := decoder_step_meta _ _ run
        simp only [headProfile, info.server, info.config, client, Bool.false_eq_true, ↓reduceIte]
        have incomplete := (post.1 more).2.2.2
        exact .scan scan incomplete.1 tracked stop
      intro zero
      by_cases more : (ref (cltB (serverLim d.config.limits)) (q ++ Http1Bridge.sb seg)).out = .more
      · exact .inl ⟨(post.1 more).1, (post.1 more).2.1⟩
      rcases (post.2 more).1 with event | ⟨err, ev⟩
      · have atEnd := ((post.2 more).2.2 event).1
        have past := later head.nodec ne
        omega
      · have kinds := decoder_step_head_enter d seg head.state run
        have reject : ∃ e, st.event = some (.RejectedResponse e) := ⟨err, ev⟩
        exact .inr ⟨kinds.rejected_resp_stops err ev, .inr reject⟩

theorem head_turn (valid : DecoderBounds d) (ready : HeadReady d) (head : d.state = .Head)
    (seg : Slice U8) : Returns (d.step seg) ∧
      ∀ {st next}, d.step seg = ok (st, next) → HeadResult seg next st := by
  by_cases empty : seg.val = []
  · refine ⟨empty_head head empty, fun {st next} run => ?_⟩
    have same := decoder_step_empty_head _ _ head empty run
    exact {
      ready := same.decoder_eq.symm ▸ ready
      zero := fun _ => .inl ⟨same.event, same.stop⟩
      quiet := fun _ => same.stop
      eats := fun _ _ => by simp [same.consumed, empty] }
  have position := ready head
  unfold headProfile at position
  split at position
  · exact request_turn valid (by assumption) position empty
  · exact response_turn valid (by simp_all) position empty

theorem head_eof (valid : DecoderBounds d) (ready : HeadReady d) : Returns d.end := by
  apply decoder_end_returns
  intro head server buf _
  have position := ready head
  simp only [headProfile, server, ↓reduceIte] at position
  cases position with
  | scan _ prefixAt tracked _ =>
    exact buffered_request tracked (size_request valid).2 prefixAt buf

end Http1EngineReturns
