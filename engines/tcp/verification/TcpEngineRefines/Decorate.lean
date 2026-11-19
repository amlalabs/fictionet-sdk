import TcpEngineRefines.Batch
import TcpEngineSpec.Decorate

/-! # `decorate`'s first step: the acknowledgment, window and timestamp

Step 5 of the TCP completion plan (the trunk), `finish_segment`'s first
part. `TcpSpec.decorate` is three steps (`TcpSpec.decorate_split`); this
file proves the first against the translated `rules::decorate_ack`:

- `has_rst`, `has_ack`: the flag tests read bits 2 and 4 (RFC 9293
  section 3.1), as `has_syn` reads bit 1;
- `segment_ack`, `segment_rst`, `segment_syn`, `segment_timestamps`: what
  the spec reads of a segment's view;
- `decorate_ack_spec`: from the TCB relation, `decorate_ack` with the
  timestamp state `stamps` and `recent` is `TcpSpec.decorateAck` of the
  spec TCB with that timestamp state (`wireTcb`, `finishEffects`'s
  `wireState`), for a segment that carries no SACK option yet (`Raw`).

`Raw` is what the engine's segments are before `decorate`: SACK-permitted
and SACK blocks are only ever written by `decorate_sack`. The spec appends
the timestamp option after the options a segment has; the view lists
options in one fixed order (MSS, window scale, timestamps, SACK-permitted,
SACK), so the two agree while no SACK option precedes it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Flag tests -/

theorem rst_bit : ∀ x : Fin 256, ((x.val &&& 4) != 0) = x.val.testBit 2 := by decide +kernel
theorem ack_bit : ∀ x : Fin 256, ((x.val &&& 16) != 0) = x.val.testBit 4 := by decide +kernel

/-- `has(flags, bit)` is whether the two share a set bit. -/
theorem has_and (f g : U8) : rules.has f g = ok ((f.val &&& g.val) != 0) := by
  unfold rules.has
  simp only [lift, bind_ok]
  congr 1

/-- `has(flags, RST)` reads the RST bit (bit 2). -/
theorem has_rst (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.RST = ok (f.val.testBit 2) := by
  have e : fictionet_proto_tcp.tcp.flags.RST = 4#u8 := by
    unfold fictionet_proto_tcp.tcp.flags.RST; rfl
  rw [e, has_and]
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := rst_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  rfl

/-- `has(flags, ACK)` reads the ACK bit (bit 4). -/
theorem has_ack (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.ACK = ok (f.val.testBit 4) := by
  have e : fictionet_proto_tcp.tcp.flags.ACK = 16#u8 := by
    unfold fictionet_proto_tcp.tcp.flags.ACK; rfl
  rw [e, has_and]
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := ack_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  rfl

/-! ## What the spec reads of a segment -/

theorem segment_ack (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).ack.isSome = p.flags.val.testBit 4 := by
  simp only [TcpSpec.Segment.ack, segment, flags]
  by_cases h : p.flags.val.testBit 4 = true <;> simp [h]

theorem segment_rst (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).rst = p.flags.val.testBit 2 := rfl

theorem segment_syn (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).syn = p.flags.val.testBit 1 := rfl

/-- The timestamp option of a segment's view is its `timestamps` field. -/
theorem segment_timestamps (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).timestamps.isSome = p.options.timestamps.isSome := by
  rcases p with ⟨sq, ak, fl, wn, ur, ⟨mss, ws, ts, sp, sack, len⟩, pl⟩
  unfold TcpSpec.Segment.timestamps segment options
  cases mss <;> cases ws <;> cases ts <;> cases sp <;>
    by_cases h : len.val = 0 <;> simp [h]

theorem segment_options (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).options = options p.options := rfl

/-- The view of a segment with a new acknowledgment, window and options. -/
theorem segment_with (view : B → Slice U8) (p : types.Segment B) (a : U32) (w : U16)
    (o : types.Options) :
    segment view { p with ack := a, window := w, options := o } =
      { segment view p with
        header := { (segment view p).header with ack := seq a, window := half w },
        options := options o } := rfl

/-- A segment before `decorate`: no SACK option yet. -/
def Raw (p : types.Segment B) : Prop :=
  p.options.sack_permitted = false ∧ p.options.sack_len.val = 0

/-- The view of a raw segment's options with its timestamp field set: the
others, then the timestamp option. -/
theorem options_stamp (o : types.Options) (raw : o.sack_permitted = false ∧ o.sack_len.val = 0)
    (x : types.Timestamps) :
    options { o with timestamps := some x } =
      (options o).filter (fun o => match o with | .timestamps _ _ => false | _ => true) ++
        [.timestamps (seq x.value) (seq x.echo)] := by
  rcases o with ⟨mss, ws, ts, sp, sack, len⟩
  simp only at raw
  obtain ⟨rfl, hl⟩ := raw
  unfold options
  cases mss <;> cases ws <;> cases ts <;> simp [hl]

/-- `finishEffects`'s `wireState`: the spec TCB with the timestamp state the
engine passes to `decorate`. -/
def wireTcb (t : TcpSpec.Tcb) (stamps : Bool) (recent : Option (U32 × U64)) : TcpSpec.Tcb :=
  { t with timestampsActive := stamps, tsRecent := recent.map (fun x => (seq x.1, x.2.val)) }

section WireTcb
variable (t : TcpSpec.Tcb) (st : Bool) (rc : Option (U32 × U64))
theorem wireTcb_active : (wireTcb t st rc).timestampsActive = st := rfl
theorem wireTcb_recent : (wireTcb t st rc).tsRecent = rc.map (fun x => (seq x.1, x.2.val)) := rfl
theorem wireTcb_enabled : (wireTcb t st rc).timestampsEnabled = t.timestampsEnabled := rfl
theorem wireTcb_rcvNext : (wireTcb t st rc).rcvNext = t.rcvNext := rfl
theorem wireTcb_rcvWindow : (wireTcb t st rc).rcvWindow = t.rcvWindow := rfl
end WireTcb

/-! What the spec reads of a segment literal (`simp` leaves segments in
this form). -/
theorem mk_rst (h : TcpSpec.Header) (o : List TcpSpec.TcpOption) (d : List UInt8) :
    TcpSpec.Segment.rst ⟨h, o, d⟩ = h.flags.rst := rfl
theorem mk_syn (h : TcpSpec.Header) (o : List TcpSpec.TcpOption) (d : List UInt8) :
    TcpSpec.Segment.syn ⟨h, o, d⟩ = h.flags.syn := rfl
theorem mk_ack (h : TcpSpec.Header) (o : List TcpSpec.TcpOption) (d : List UInt8) :
    (TcpSpec.Segment.ack ⟨h, o, d⟩).isSome = h.flags.ack := by
  simp only [TcpSpec.Segment.ack]
  cases h.flags.ack <;> rfl
theorem mk_timestamps (view : B → Slice U8) (p : types.Segment B) (h : TcpSpec.Header)
    (d : List UInt8) :
    TcpSpec.Segment.timestamps ⟨h, options p.options, d⟩ = (segment view p).timestamps := rfl

theorem cast16 (v : U64) (hv : v.val ≤ 65535) : half (UScalar.cast .U16 v) = UInt16.ofNat v.val := by
  unfold half
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- RFC 9293 section 3.10.7.4 and RFC 7323 sections 3.2 and 4.3: the
translated `decorate_ack` is `TcpSpec.decorateAck` of the spec TCB with the
timestamp state the engine passes, on a raw segment. The sequence number,
flags, urgent pointer, text and SACK fields stay. -/
theorem decorate_ack_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14) (clock : t.now < TcpSpec.horizon)
    (stamps : Bool) (recent : Option (U32 × U64)) (p : types.Segment B) (raw : Raw p) :
    ∃ p', rules.Tcp.decorate_ack W.asRef W.asMut W.clone W.services s stamps recent p = ok p' ∧
      segment W.view p' = TcpSpec.decorateAck (wireTcb t stamps recent) (segment W.view p) ∧
      p'.seq = p.seq ∧ p'.flags = p.flags ∧ p'.urgent = p.urgent ∧ p'.payload = p.payload ∧
      p'.options.sack_permitted = p.options.sack_permitted ∧
      p'.options.sack_len = p.options.sack_len ∧ p'.options.sack = p.options.sack := by
  obtain ⟨w, hw, hwv⟩ := wire_rpos s.tcb.rcv_next t.rcvNext r.rcvNext
  obtain ⟨sw, hsw, hswv⟩ := TableProofs.ok_of_spec (min64_spec 65535#u64 s.tcb.rcv_window)
  obtain ⟨av, hav, havv⟩ := advertised_spec r scale
  obtain ⟨ts, hts, htsv⟩ := timestamp_spec r clock
  have hsw2 : sw.val = min 65535 t.rcvWindow := by rw [hswv, r.rcvWindow]; rfl
  have hsw' : sw.val ≤ 65535 := by rw [hsw2]; exact Nat.min_le_left _ _
  have hav' : av.val ≤ 65535 := by rw [havv]; exact Nat.min_le_left _ _
  have en : s.tcb.timestamps_enabled = t.timestampsEnabled := r.timestampsEnabled
  have hstamp : TcpSpec.timestamp (wireTcb t stamps recent) = seq ts := htsv.symm
  have hadv : TcpSpec.advertised (wireTcb t stamps recent) = av.val := havv.symm
  have hopt := options_stamp p.options raw
  have z : seq 0#u32 = 0 := rfl
  unfold rules.Tcp.decorate_ack
  simp only [has_syn, has_rst, has_ack, bind_ok, hw, hsw, hav]
  unfold TcpSpec.decorateAck TcpSpec.decorateStamp TcpSpec.decorateHeader
  have sa := segment_ack W.view p
  have sr := segment_rst W.view p
  have ss := segment_syn W.view p
  have st := segment_timestamps W.view p
  have fa : (segment W.view p).header.flags.ack = p.flags.val.testBit 4 := rfl
  have fr : (segment W.view p).header.flags.rst = p.flags.val.testBit 2 := rfl
  have fy : (segment W.view p).header.flags.syn = p.flags.val.testBit 1 := rfl
  have hhead : { (segment W.view p).header with ack := seq p.ack, window := half p.window } =
      (segment W.view p).header := rfl
  generalize hA : p.flags.val.testBit 4 = A at sa fa
  generalize hR : p.flags.val.testBit 2 = R at sr fr
  generalize hY : p.flags.val.testBit 1 = Y at ss fy
  generalize hT : p.options.timestamps = T at st
  cases A <;> cases R <;> cases Y <;> cases stamps <;> cases T <;>
    cases hE : s.tcb.timestamps_enabled <;> rcases recent with _ | ⟨rv, ra⟩ <;>
    simp [sa, sr, ss, st, fa, fr, fy, hE, hts, ← en, wireTcb_active, wireTcb_recent,
      wireTcb_enabled, wireTcb_rcvNext, wireTcb_rcvWindow, segment_with,
      hhead, segment_options, mk_rst, mk_syn, mk_ack, mk_timestamps W.view p, hopt, hstamp,
      hadv, hwv, z, cast16 sw hsw', cast16 av hav', hsw2]
  -- What is left: the spec's and the view lemma's "not a timestamp" filters,
  -- two matchers of the same function.
  all_goals
    apply List.filter_congr
    intro o _
    cases o <;> rfl

#print axioms decorate_ack_spec

end TcpEngineRefines
