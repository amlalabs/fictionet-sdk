module
public import Http1Engine.Effect.Http1.Fits
public import Http1Engine.Effect.Rules.New
import all FictionetEngineHttp1.Groups.Http1_new
@[expose] public section

/-! # Effect lemma for `Http1.new` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Field-wise specification of the initial `Http1` created by `Http1.new`. -/
structure Http1NewFields (opened : fictionet_core.Time) (config : Config) (isServer : Bool) (clock : C)
    (d0 : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
    (r : connection.Rules PENDING)
    (t : fictionet_core.table.Table U64 (Exchange H) PENDING)
    (q : fictionet_core.queue.Queue (Wire B) WIRE)
    (q1 : fictionet_core.queue.Queue (Event B) USER)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  config_eq : s0.config = config
  clock_eq : s0.clock = clock
  server_eq : s0.server = isServer
  decoder_eq : s0.decoder = d0
  encoder_eq : s0.encoder = e
  read_eq : s0.read = .Head
  write_eq : s0.write = .Ready
  rules_eq : s0.rules = r
  exchanges_eq : s0.exchanges = t
  oldest_eq : s0.oldest = 0#usize
  handed_eq : s0.handed = false
  pending_handoff_eq : s0.pending_handoff = none
  now_eq : s0.now = opened
  last_activity_eq : s0.last_activity = opened
  wire_eq : s0.wire = q
  front_eq : s0.front = none
  wire_octets_eq : s0.wire_octets = 0#usize
  user_eq : s0.user = q1
  user_octets_eq : s0.user_octets = 0#usize
  parked_eq : s0.parked = 0#usize
  abandoned_eq : s0.abandoned = none
  segment_eq : s0.segment = none
  carry_eq : s0.carry = none
  head_at_eq : s0.head_at = 0#usize
  field_rows_eq : s0.field_rows = Array.repeat LINES 0#usize
  visible_fields_eq : s0.visible_fields = none
  below_eq : s0.below = .Open
  overrun_eq : s0.overrun = false
  live_eq : s0.connection.live = true
  peer_ended_eq : s0.connection.peer_ended = false
  peer11_eq : s0.connection.peer11 = false
  started_eq : s0.reading.started = false
  again_eq : s0.reading.again = false
  settled_eq : s0.reading.settled = false
  last_complete_closed_eq : s0.history.last_complete_closed = false
  pipelined_eq : s0.history.pipelined = false

/-- Exact run relation of `Http1.new`. -/
inductive Http1NewRun (opened : fictionet_core.Time) (config : Config) (isServer : Bool) (knowledge : K) (clock : C)
    (out : Option (Http1 B H K C HEAD LINES PENDING USER WIRE)) : Prop where
  | unfit (hfit : Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config isServer = ok false)
      (ho : out = none)
  | noDecoder (hfit : Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config isServer = ok true)
      (hdec : (if isServer then fictionet_proto_http1.http1.decoder.Decoder.impl.server HEAD LINES config.decoder
        else fictionet_proto_http1.http1.decoder.Decoder.client HEAD LINES config.decoder) = ok none)
      (ho : out = none)
  | created (hfit : Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config isServer = ok true)
      (d0 : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hdec : (if isServer then fictionet_proto_http1.http1.decoder.Decoder.impl.server HEAD LINES config.decoder
        else fictionet_proto_http1.http1.decoder.Decoder.client HEAD LINES config.decoder) = ok (some d0))
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (henc : fictionet_proto_http1.http1.encoder.Encoder.new LINES kK knowledge config.decoder.limits = ok e)
      (r : connection.Rules PENDING)
      (hr : connection.Rules.new PENDING config.failed_pipeline = ok r)
      (t : fictionet_core.table.Table U64 (Exchange H) PENDING)
      (ht : fictionet_core.table.Table.new U64 (Exchange H) PENDING = ok t)
      (q : fictionet_core.queue.Queue (Wire B) WIRE)
      (hq : fictionet_core.queue.Queue.new (Wire B) WIRE = ok q)
      (q1 : fictionet_core.queue.Queue (Event B) USER)
      (hq1 : fictionet_core.queue.Queue.new (Event B) USER = ok q1)
      (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (ho : out = some s0)
      (hfields : Http1NewFields opened config isServer clock d0 e r t q q1 s0)

/-- Two-way effect lemma for `Http1.new`. -/
theorem http1_new_iff (opened : fictionet_core.Time) (config : Config) (isServer : Bool) (knowledge : K) (clock : C)
    (out : Option (Http1 B H K C HEAD LINES PENDING USER WIRE)) :
    Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config isServer knowledge clock = ok out ↔
      Http1NewRun aR aM cB hH kK cC opened config isServer knowledge clock out := by
  unfold Http1.new
  constructor
  · intro h
    ok_simp h
    obtain ⟨fit, hfit, h⟩ := h
    cases fit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .unfit hfit h.symm
    | true =>
      simp only [↓reduceIte] at h
      ok_simp h
      obtain ⟨odec, hdec, h⟩ := h
      cases odec with
      | none => exact .noDecoder hfit hdec (ok_eq_ok.mp h).symm
      | some d0 =>
        ok_simp h
        obtain ⟨e, henc, h⟩ := h
        obtain ⟨r, hr, h⟩ := h
        obtain ⟨t, ht, h⟩ := h
        obtain ⟨q, hq, h⟩ := h
        obtain ⟨q1, hq1, ho⟩ := h
        exact .created hfit d0 hdec e henc r hr t ht q hq q1 hq1 _ ho.symm
          { config_eq := rfl, clock_eq := rfl, server_eq := rfl, decoder_eq := rfl, encoder_eq := rfl
            read_eq := rfl, write_eq := rfl, rules_eq := rfl, exchanges_eq := rfl, oldest_eq := rfl
            handed_eq := rfl, pending_handoff_eq := rfl, now_eq := rfl, last_activity_eq := rfl
            wire_eq := rfl, front_eq := rfl, wire_octets_eq := rfl, user_eq := rfl, user_octets_eq := rfl
            parked_eq := rfl, abandoned_eq := rfl, segment_eq := rfl, carry_eq := rfl, head_at_eq := rfl
            field_rows_eq := rfl, visible_fields_eq := rfl, below_eq := rfl, overrun_eq := rfl
            live_eq := rfl, peer_ended_eq := rfl, peer11_eq := rfl, started_eq := rfl, again_eq := rfl
            settled_eq := rfl, last_complete_closed_eq := rfl, pipelined_eq := rfl }
  · intro h
    cases h with
    | unfit hfit ho => simp [hfit, ho]
    | noDecoder hfit hdec ho => simp [hfit, hdec, ho]
    | created hfit d0 hdec e henc r hr t ht q hq q1 hq1 s0 ho hfields =>
      cases s0; cases ‹ConnectionStatus›; cases ‹ReadActivity›; cases ‹RecoveryHistory›
      cases hfields; simp_all

/-- Postcondition of `Http1.new` returning `ok (some s0)`. -/
structure Http1NewPost (config : Config) (isServer : Bool)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (d0 : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (r : connection.Rules PENDING)
    (t : fictionet_core.table.Table U64 (Exchange H) PENDING) : Prop where
  pending_pos : 0 < PENDING.val
  config_fits : configFits LINES config isServer = true
  decoder_new : (if isServer = true
    then fictionet_proto_http1.http1.decoder.Decoder.impl.server HEAD LINES config.decoder
    else fictionet_proto_http1.http1.decoder.Decoder.client HEAD LINES config.decoder) =
    ok (some d0)
  rules_new : connection.Rules.new PENDING config.failed_pipeline = ok r
  table_new : fictionet_core.table.Table.new U64 (Exchange H) PENDING = ok t
  server_eq : s0.server = isServer
  config_eq : s0.config = config
  decoder_eq : s0.decoder = d0
  rules_eq : s0.rules = r
  exchanges_eq : s0.exchanges = t
  oldest_eq : s0.oldest = 0#usize
  handoff_eq : s0.pending_handoff = none
  segment_eq : s0.segment = none
  carry_eq : s0.carry = none
  live_eq : s0.connection.live = true
  write_eq : s0.write = .Ready
  read_eq : s0.read = .Head
  started_eq : s0.reading.started = false
  again_eq : s0.reading.again = false

theorem http1_new_effect {opened : fictionet_core.Time} (config : Config) (isServer : Bool) (knowledge : K) (clock : C)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config isServer knowledge clock =
      ok (some s0)) :
    ∃ d0 r t, Http1NewPost config isServer s0 d0 r t := by
  cases (http1_new_iff aR aM cB hH kK cC opened config isServer knowledge clock (some s0)).mp hnew with
  | unfit _ ho | noDecoder _ _ ho => cases ho
  | created hfit d0 hdec _ _ r hr t ht _ _ _ _ s0' ho hf =>
    have hs0 := Option.some.inj ho; subst hs0
    exact ⟨d0, r, t, {
      pending_pos := http1_fits_pending_pos aR aM cB hH kK cC hfit
      config_fits := http1_fits_config aR aM cB hH kK cC hfit
      decoder_new := hdec, rules_new := hr, table_new := ht
      server_eq := hf.server_eq, config_eq := hf.config_eq, decoder_eq := hf.decoder_eq
      rules_eq := hf.rules_eq, exchanges_eq := hf.exchanges_eq, oldest_eq := hf.oldest_eq
      handoff_eq := hf.pending_handoff_eq, segment_eq := hf.segment_eq
      carry_eq := hf.carry_eq, live_eq := hf.live_eq, write_eq := hf.write_eq, read_eq := hf.read_eq
      started_eq := hf.started_eq, again_eq := hf.again_eq
    }⟩

end Http1EngineRuns
