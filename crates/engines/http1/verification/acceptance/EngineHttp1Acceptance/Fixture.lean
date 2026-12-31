import FictionetEngineHttp1
import Http1BridgeDecoder

/-! Shared configuration, clocks, buffers, and fresh resources for the HTTP/1 runs. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineAcceptance

/-! ## Shared inputs for the engine scenarios -/

def aRU : core.convert.AsRef Unit (Slice U8) := ⟨fun _ => ok (Slice.new U8)⟩
def aMU : core.convert.AsMut Unit (Slice U8) := ⟨fun _ => ok (Slice.new U8, fun _ => ())⟩
def cBU : core.clone.Clone Unit := { clone := ok }
def hHU : fields.Head Unit := ⟨fun _ => ok (Slice.new U8), fun _ => ok 0#usize, fun _ _ => ok none⟩
def kKU : fictionet_proto_http1.http1.send.Knowledge Unit :=
  ⟨fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false,
    fun _ _ _ => ok false, fun _ _ => ok none, fun _ _ _ => ok false, fun _ _ _ => ok false,
    fun _ _ => ok false⟩

/-- The configuration of the engine's own tests (`crates/engines/http1/src/tests.rs`). -/
def cfg : Config where
  decoder :=
    { limits := { max_target := 256#usize, max_header := 512#usize, max_method := 16#usize,
                  max_trailer := 256#usize, max_field_line := 256#usize,
                  max_status_line := 282#usize },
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

theorem fits_with_buffers {B : Type}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (clone : core.clone.Clone B) (head : fields.Head Unit) (isServer : Bool) :
    Http1.fits (B := B) (H := Unit) (K := Unit) (C := NoClock) 1024#usize 270#usize 1#usize 6#usize 6#usize
      aR aM clone head kKU NoClock.Insts.Fictionet_engine_http1Clock cfg isServer = ok true := by
  cases isServer <;> simp [Http1.fits, cfg, rules.RULE_WRITES, rules.READ_WRITES, rules.ERROR_LINE, rules.ERROR_FIELDS,
    usize_add_eq 4#usize 2#usize 6#usize (by simp), usize_sub_eq 6#usize 5#usize 1#usize (by simp) (by simp)]

theorem fits_ok (isServer : Bool) :
    Http1.fits (B := Unit) (H := Unit) (K := Unit) (C := NoClock) 1024#usize 270#usize 1#usize 6#usize 6#usize
      aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock cfg isServer = ok true :=
  fits_with_buffers aRU aMU cBU hHU isServer

def sliceRef : core.convert.AsRef (Slice U8) (Slice U8) := ⟨ok⟩

def sliceMut : core.convert.AsMut (Slice U8) (Slice U8) :=
  ⟨fun bytes => ok (bytes, id)⟩

def sliceClone : core.clone.Clone (Slice U8) := { clone := ok }

abbrev fixtureClock := NoClock.Insts.Fictionet_engine_http1Clock

theorem server_ok :
    ∃ d, fictionet_proto_http1.http1.decoder.Decoder.impl.server 1024#usize 270#usize cfg.decoder
      = ok (some d) := by
  unfold fictionet_proto_http1.http1.decoder.Decoder.impl.server
    fictionet_proto_http1.http1.decoder.Decoder.new
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits cfg.decoder.limits true 1024 270 := by
    simp [Http1BridgeDecoder.Fits, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respNeed, cfg]
    scalar_tac
  simp [this, fictionet_proto_http1.http1.lines.Scanner.new,
    fictionet_proto_http1.http1.chunk_line.ChunkLine.new,
    fictionet_proto_http1.http1.numeral.Numeral.new, fictionet_proto_http1.http1.decoder.bounds,
    fictionet_proto_http1.http1.lines.Rows.new]

end Http1EngineAcceptance

namespace Http1OverPipeAcceptance

open Http1EngineAcceptance

theorem client_ok :
    ∃ d, fictionet_proto_http1.http1.decoder.Decoder.client 1024#usize 270#usize cfg.decoder
      = ok (some d) := by
  unfold fictionet_proto_http1.http1.decoder.Decoder.client
    fictionet_proto_http1.http1.decoder.Decoder.new
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits cfg.decoder.limits false 1024 270 := by
    simp [Http1BridgeDecoder.Fits, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respLimit,
      Http1BridgeDecoder.respNeed, cfg]
    scalar_tac
  obtain ⟨r, hr, -⟩ := Http1BridgeDecoder.max_response_spec cfg.decoder.limits
  simp [this, hr, fictionet_proto_http1.http1.lines.Scanner.new,
    fictionet_proto_http1.http1.chunk_line.ChunkLine.new,
    fictionet_proto_http1.http1.numeral.Numeral.new, fictionet_proto_http1.http1.decoder.bounds,
    fictionet_proto_http1.http1.lines.Rows.new]

end Http1OverPipeAcceptance
