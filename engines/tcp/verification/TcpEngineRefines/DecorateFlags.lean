import TcpEngineRefines.Decorate
import TcpEngineRefines.Send.Lookup
import TcpEngineRefines.Lift
import TcpEngineRefines.SignedLift

/-! # `decorate`'s last step: the ECE, CWR and URG flags

Step 5 of the TCP completion plan (the trunk). `TcpSpec.decorateFlags`
(RFC 3168 section 6.1, RFC 9293 section 3.8.5) sets ECE, CWR and URG and
the urgent pointer; the translated `rules::decorate_flags` does it with
three bit writes. Its reads:

- `payload_empty_spec`: `Payload::is_empty` is the view's emptiness, for a
  payload whose lengths count exactly the octets its view shows
  (`PayloadExact`);
- `new_data_spec`: `new_data` is `TcpSpec.newData` (RFC 3168 section
  6.1.5), through `BeforeRel`, `probe_at_spec` and `at_or_after_spec`;
- `urgent_field_spec`: `Tcb::urgent_field` is `TcpSpec.urgentField`, and
  `urgent_at_spec`: `Tcb::urgent_at` is it at the signed lift;
- `flags_set`: the three bit writes are the spec's record update.

`decorate_flags_spec` puts them together. The lifts go through core's
serial displacement (`SignedLift.lean`), exact for every SND.NXT, so no
position premise is left (Astra 19:07 must-fix 2: an ACK sent before the
first SYN has SND.NXT 0). `PayloadExact` is a fact of the segments the
engine stages; the step theorems discharge it (HANDOFF.md, step 5).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The reads -/

/-- A payload whose length fields count exactly the octets its view shows:
true of every segment the engine builds (a range inside its buffer, or a
short copy). -/
def PayloadExact (view : B → Slice U8) (p : types.Payload B) : Prop :=
  (OctetsProofs.length p.first).val = (octets view p.first).length ∧
  (OctetsProofs.length p.second).val = (octets view p.second).length ∧
  (payload view p).length ≤ Usize.max

/-- `Payload::is_empty` is whether the payload's view is empty. -/
theorem payload_empty_spec (W : World B S) (p : types.Payload B)
    (exact : PayloadExact W.view p) :
    types.Payload.is_empty W.asRef p = ok (payload W.view p).isEmpty := by
  obtain ⟨h1, h2, hm⟩ := exact
  unfold types.Payload.is_empty types.Payload.len
  simp only [OctetsProofs.len_spec, bind_ok]
  have hsum : (OctetsProofs.length p.first).val + (OctetsProofs.length p.second).val ≤
      Usize.max := by
    rw [h1, h2]
    simpa [payload] using hm
  obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := OctetsProofs.length p.first) (y := OctetsProofs.length p.second) hsum)
  simp only [hn, bind_ok]
  have key : n = 0#usize ↔ (payload W.view p).isEmpty = true := by
    have hl : (payload W.view p).length =
        (octets W.view p.first).length + (octets W.view p.second).length := by
      simp [payload]
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hl]
    constructor
    · intro e
      have : n.val = 0 := by rw [e]; rfl
      omega
    · intro e
      apply UScalar.eq_of_val_eq
      rw [hnv]
      show _ = 0
      omega
  congr 1
  cases hb : (payload W.view p).isEmpty
  · simp only [decide_eq_false_iff_not]
    intro e
    rw [key.mp e] at hb
    cases hb
  · simp only [decide_eq_true_eq]
    exact key.mpr hb

/-- RFC 3168 section 6.1.5: `new_data` is `TcpSpec.newData`, from the
before-event fields (`BeforeRel`), the queue after the event (`SentView`,
starts rising) and a segment whose payload is exact, for every SND.NXT. -/
theorem new_data_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {base0 base : Int} {text0 text : List UInt8} {b : rules.Before} {before t : TcpSpec.Tcb}
    (br : BeforeRel base0 text0 b before) {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView s.sent base text t.outstanding live)
    (rise : t.outstanding.Pairwise (fun a b => a.start < b.start))
    (p : types.Segment B) (exact : PayloadExact W.view p.payload) :
    rules.Tcp.new_data W.asRef W.asMut W.clone W.services s b p =
      ok (TcpSpec.newData before t (segment W.view p)) := by
  unfold rules.Tcp.new_data
  simp only [has_syn, has_rst, payload_empty_spec W p.payload exact, at_or_after_spec,
    probe_at_spec v rise p.seq, bind_ok]
  congr 1
  unfold TcpSpec.newData
  have sw : b.snd_window.val = before.sndWindow := br.sndWindow
  have sn : (b.snd_next.val : Int) = before.sndNext := br.sndNext
  rw [segment_syn, segment_rst]
  have e1 : (b.snd_window > 0#u64) = (before.sndWindow > 0) := by
    apply propext
    rw [← sw]
    constructor <;> intro h <;> scalar_tac
  have hd : (segment W.view p).data = payload W.view p.payload := rfl
  have hq : (segment W.view p).seq = seq p.seq := rfl
  simp only [e1, hd, hq, sn]
  apply Bool.eq_iff_iff.mpr
  simp [List.isEmpty_iff]

/-- RFC 9293 section 3.8.5: `Tcb::urgent_field` is `TcpSpec.urgentField`. -/
theorem urgent_field_spec (tc : control.Tcb) {t : TcpSpec.Tcb} (r : TcbRel tc t) (start : U64) :
    ∃ o, control.Tcb.urgent_field tc start = ok o ∧
      o.map (·.val) = TcpSpec.urgentField t start.val := by
  unfold control.Tcb.urgent_field TcpSpec.urgentField
  cases hu : tc.snd_up with
  | none =>
    have : t.sndUp = none := by
      cases h : t.sndUp with
      | none => rfl
      | some x =>
        obtain ⟨y, hy, -⟩ := (r.sndUp x).mp h
        rw [hu] at hy
        cases hy
    refine ⟨none, rfl, ?_⟩
    rw [this]
    rfl
  | some up =>
    have : t.sndUp = some (up.val : Int) := (r.sndUp _).mpr ⟨up, hu, rfl⟩
    rw [this]
    simp only [Option.bind_some]
    by_cases lt : start < up
    · have lt' : start.val < up.val := lt
      simp only [lt, ↓reduceIte]
      obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := up) (y := start) (by omega))
      obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (min64_spec 65535#u64 d)
      simp only [hd, hm, bind_ok]
      refine ⟨some m, rfl, ?_⟩
      have c : ((start.val : Int) < (up.val : Int)) := by omega
      simp only [c, ↓reduceIte, Option.map_some, hmv, hdv.1]
      congr 1
      have : ((up.val : Int) - (start.val : Int)).toNat = up.val - start.val := by omega
      rw [this]
      rfl
    · have ge : ¬ start.val < up.val := lt
      simp only [lt, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      have c : ¬ ((start.val : Int) < (up.val : Int)) := by omega
      simp only [c, ↓reduceIte, Option.map_none]

/-- RFC 9293 section 3.8.5: `Tcb::urgent_at` is `TcpSpec.urgentField` at
the spec's lift of the segment's wire position, for every SND.NXT, and the
field fits sixteen bits. -/
theorem urgent_at_spec (tc : control.Tcb) {t : TcpSpec.Tcb} (r : TcbRel tc t) (s : U32) :
    ∃ o, control.Tcb.urgent_at tc s = ok o ∧
      o.map (·.val) = TcpSpec.urgentField t (TcpSpec.liftSeq t.sndNext (seq s)) ∧
      ∀ x, o = some x → x.val ≤ 65535 := by
  have sn : (tc.snd_next.val : Int) = t.sndNext := r.sndNext
  unfold control.Tcb.urgent_at TcpSpec.urgentField
  cases hu : tc.snd_up with
  | none =>
    have : t.sndUp = none := by
      cases h : t.sndUp with
      | none => rfl
      | some x =>
        obtain ⟨y, hy, -⟩ := (r.sndUp x).mp h
        rw [hu] at hy
        cases hy
    refine ⟨none, rfl, ?_, fun x h => by cases h⟩
    rw [this]
    rfl
  | some up =>
    have hup : t.sndUp = some (up.val : Int) := (r.sndUp _).mpr ⟨up, hu, rfl⟩
    obtain ⟨st, hst, hstv, hlo⟩ := TableProofs.ok_of_spec (lift_signed_spec tc.snd_next s)
    rw [sn] at hstv
    rw [hup]
    simp only [Option.bind_some, hst, lift, bind_ok]
    have hu1 := hcast128 up
    have hb : up.val < 2 ^ 64 := by scalar_tac
    have hnn : 0 ≤ (tc.snd_next.val : Int) := by omega
    by_cases lt : st.val < up.val
    · have lt' : st < UScalar.hcast .I128 up := by
        show st.val < (UScalar.hcast .I128 up : I128).val
        rw [hu1]; exact lt
      obtain ⟨g, hg, hgv⟩ := TableProofs.ok_of_spec
        (I128.sub_spec (x := UScalar.hcast .I128 up) (y := st) (by rw [hu1]; scalar_tac)
          (by rw [hu1]; scalar_tac))
      rw [hu1] at hgv
      have c : TcpSpec.liftSeq t.sndNext (seq s) < (up.val : Int) := by rw [← hstv]; exact lt
      simp only [lt', ↓reduceIte, hg, bind_ok, c]
      by_cases small : g.val < 65535
      · have small' : g < 65535#i128 := small
        simp only [small', ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_⟩
        · simp only [Option.map_some, Option.some.injEq, IScalar.hcast_val_eq]
          rw [hgv, ← hstv]
          simp only [UScalarTy.numBits]
          omega
        · intro x hx
          simp only [Option.some.injEq] at hx
          rw [← hx, IScalar.hcast_val_eq]
          simp only [UScalarTy.numBits]
          omega
      · have small' : ¬ g < 65535#i128 := small
        simp only [small', ↓reduceIte]
        refine ⟨_, rfl, ?_, fun x hx => by simp only [Option.some.injEq] at hx; rw [← hx]; rfl⟩
        simp only [Option.map_some, Option.some.injEq]
        rw [← hstv]
        show (65535 : Nat) = _
        omega
    · have lt' : ¬ st < UScalar.hcast .I128 up := by
        show ¬ st.val < (UScalar.hcast .I128 up : I128).val
        rw [hu1]; exact lt
      have c : ¬ TcpSpec.liftSeq t.sndNext (seq s) < (up.val : Int) := by rw [← hstv]; exact lt
      simp only [lt', ↓reduceIte, c]
      exact ⟨none, rfl, rfl, fun x h => by cases h⟩

/-! ## The bit writes -/

/-- The control bits of an octet (`flags` on a number). -/
def flagsN (n : Nat) : TcpSpec.Flags :=
  { fin := n.testBit 0, syn := n.testBit 1, rst := n.testBit 2, psh := n.testBit 3,
    ack := n.testBit 4, urg := n.testBit 5, ece := n.testBit 6, cwr := n.testBit 7 }

/-- `decorate_flags`'s writes on the octet's value: clear ECE, CWR and URG
(`& !(ECE | CWR | URG)`, 31), then set each that is on. -/
def writeFlags (n : Nat) (e c u : Bool) : Nat :=
  let m := n &&& 31
  let x := if e then m ||| 64 else m
  let y := if c then x ||| 128 else x
  if u then y ||| 32 else y

theorem writeFlags_bits : ∀ x : Fin 256, ∀ e c u : Bool,
    flagsN (writeFlags x.val e c u) = { flagsN x.val with ece := e, cwr := c, urg := u } := by
  decide +kernel

/-- RFC 3168 section 6.1 and RFC 9293 section 3.8.5: the three writes
change ECE, CWR and URG and keep every other control bit. -/
theorem flags_write (f : U8) (e c u : Bool) (z : U8) (hz : z.val = writeFlags f.val e c u) :
    flags z = { flags f with ece := e, cwr := c, urg := u } := by
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  show flagsN z.val = { flagsN f.val with ece := e, cwr := c, urg := u }
  rw [hz]
  exact writeFlags_bits ⟨f.val, hf⟩ e c u

/-! ## `decorate_flags` -/

theorem flag_consts : fictionet_proto_tcp.tcp.flags.ECE = 64#u8 ∧
    fictionet_proto_tcp.tcp.flags.CWR = 128#u8 ∧ fictionet_proto_tcp.tcp.flags.URG = 32#u8 := by
  unfold fictionet_proto_tcp.tcp.flags.ECE fictionet_proto_tcp.tcp.flags.CWR
    fictionet_proto_tcp.tcp.flags.URG
  exact ⟨rfl, rfl, rfl⟩


/-- RFC 3168 section 6.1: `Tcb::ece_bit` is `decorateFlags`'s ECE. -/
theorem ece_bit_spec (tc : control.Tcb) {t : TcpSpec.Tcb} (r : TcbRel tc t) (y rs a : Bool) :
    control.Tcb.ece_bit tc y rs a =
      ok (if y then (if a then t.ecnActive else t.ecnEnabled)
        else !rs && t.ecnActive && t.echoCe) := by
  unfold control.Tcb.ece_bit
  rw [r.ecnActive, r.ecnEnabled, r.echoCe]
  cases y <;> cases a <;> cases rs <;> simp

/-- The flag octet `decorate_flags` writes before URG. -/
def flagsEC (f : U8) (e c : Bool) : U8 :=
  let i3 := f &&& ~~~ ((fictionet_proto_tcp.tcp.flags.ECE ||| fictionet_proto_tcp.tcp.flags.CWR) |||
    fictionet_proto_tcp.tcp.flags.URG)
  let i4 := if e then i3 ||| fictionet_proto_tcp.tcp.flags.ECE else i3
  if c then i4 ||| fictionet_proto_tcp.tcp.flags.CWR else i4

/-- The segment `decorate_flags` returns, from its ECE, CWR and urgent
values. -/
def writeSeg (p : types.Segment B) (e c : Bool) (u : Option U64) : types.Segment B :=
  match u with
  | none => { p with flags := flagsEC p.flags e c, urgent := 0#u16 }
  | some x =>
    let f := flagsEC p.flags e c ||| fictionet_proto_tcp.tcp.flags.URG
    { p with flags := f, urgent := UScalar.cast .U16 x }

/-- The bit writes at the end of `decorate_flags`. -/
theorem flags_tail (p : types.Segment B) (e c : Bool) (u : Option U64) :
    (do
      let i ← lift (fictionet_proto_tcp.tcp.flags.ECE ||| fictionet_proto_tcp.tcp.flags.CWR)
      let i1 ← lift (i ||| fictionet_proto_tcp.tcp.flags.URG)
      let i2 ← lift (~~~ i1)
      let i3 ← lift (p.flags &&& i2)
      let i4 ← if e then ok (i3 ||| fictionet_proto_tcp.tcp.flags.ECE) else ok i3
      let i5 ← if c then ok (i4 ||| fictionet_proto_tcp.tcp.flags.CWR) else ok i4
      match u with
      | none => ok { p with flags := i5, urgent := 0#u16 }
      | some x =>
        let i6 ← lift (i5 ||| fictionet_proto_tcp.tcp.flags.URG)
        let i7 ← lift (UScalar.cast .U16 x)
        ok { p with flags := i6, urgent := i7 } : Result (types.Segment B)) =
      ok (writeSeg p e c u) := by
  cases e <;> cases c <;> cases u <;> simp [lift, bind_ok, writeSeg, flagsEC]

theorem flagsEC_val (f : U8) (e c : Bool) :
    (flagsEC f e c).val = (let m := f.val &&& 31
      let x := if e then m ||| 64 else m
      if c then x ||| 128 else x) := by
  obtain ⟨hE, hC, hU⟩ := flag_consts
  have mask : (~~~ ((fictionet_proto_tcp.tcp.flags.ECE ||| fictionet_proto_tcp.tcp.flags.CWR) |||
      fictionet_proto_tcp.tcp.flags.URG) : U8).val = 31 := by
    rw [hE, hC, hU]; rfl
  have vE : fictionet_proto_tcp.tcp.flags.ECE.val = 64 := by rw [hE]; rfl
  have vC : fictionet_proto_tcp.tcp.flags.CWR.val = 128 := by rw [hC]; rfl
  unfold flagsEC
  cases e <;> cases c <;> simp [UScalar.val_and, UScalar.val_or, mask, vE, vC]

/-- The view of the segment `decorate_flags` returns: the spec's ECE, CWR,
URG and urgent pointer written, everything else kept. -/
theorem writeSeg_keep (p : types.Segment B) (e c : Bool) (u : Option U64) :
    (writeSeg p e c u).seq = p.seq ∧ (writeSeg p e c u).ack = p.ack ∧
      (writeSeg p e c u).window = p.window ∧ (writeSeg p e c u).options = p.options ∧
      (writeSeg p e c u).payload = p.payload := by
  cases u <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem writeSeg_view (view : B → Slice U8) (p : types.Segment B) (e c : Bool) (u : Option U64)
    (hu : ∀ x, u = some x → x.val ≤ 65535) :
    segment view (writeSeg p e c u) =
      { segment view p with header := { (segment view p).header with
        urgent := UInt16.ofNat ((u.map (·.val)).getD 0),
        flags := { (segment view p).header.flags with ece := e, cwr := c, urg := u.isSome } } } := by
  obtain ⟨-, -, hU⟩ := flag_consts
  have vU : fictionet_proto_tcp.tcp.flags.URG.val = 32 := by rw [hU]; rfl
  cases u with
  | none =>
    have fl := flags_write p.flags e c false (flagsEC p.flags e c) (by
      rw [flagsEC_val]; simp [writeFlags])
    simp only [writeSeg, segment, fl, Option.map_none, Option.getD_none, Option.isSome_none]
    rfl
  | some x =>
    have fl := flags_write p.flags e c true (flagsEC p.flags e c ||| fictionet_proto_tcp.tcp.flags.URG)
      (by rw [UScalar.val_or, flagsEC_val, vU]; simp [writeFlags])
    simp only [writeSeg, segment, fl, Option.map_some, Option.getD_some, Option.isSome_some,
      cast16 x (hu x rfl)]

/-- RFC 3168 section 6.1 and RFC 9293 section 3.8.5: the translated
`decorate_flags` is `TcpSpec.decorateFlags` of the before-event TCB and the
TCB so far. It reads the TCB (`TcbRel`), the before-event fields
(`BeforeRel`) and the queue (`SentView`, starts rising). It changes only
the flags and the urgent pointer. -/
theorem decorate_flags_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {base0 base : Int} {text0 text : List UInt8} {b : rules.Before} {before t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (br : BeforeRel base0 text0 b before)
    {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView s.sent base text t.outstanding live)
    (rise : t.outstanding.Pairwise (fun a b => a.start < b.start))
    (p : types.Segment B) (exact : PayloadExact W.view p.payload) :
    ∃ p', rules.Tcp.decorate_flags W.asRef W.asMut W.clone W.services s b p = ok p' ∧
      segment W.view p' = TcpSpec.decorateFlags before t (segment W.view p) ∧
      p'.seq = p.seq ∧ p'.ack = p.ack ∧ p'.window = p.window ∧ p'.options = p.options ∧
      p'.payload = p.payload := by
  have nd := new_data_spec W s br v rise p exact
  have sa := segment_ack W.view p
  have fa : (segment W.view p).header.flags.ack = p.flags.val.testBit 4 := rfl
  have fy : (segment W.view p).header.flags.syn = p.flags.val.testBit 1 := rfl
  have fr : (segment W.view p).header.flags.rst = p.flags.val.testBit 2 := rfl
  have hq : (segment W.view p).seq = seq p.seq := rfl
  unfold rules.Tcp.decorate_flags
  simp only [has_syn, has_rst, has_ack, bind_ok, ece_bit_spec s.tcb r]
  unfold TcpSpec.decorateFlags
  rw [segment_syn, segment_rst, hq, sa]
  cases hy : p.flags.val.testBit 1 <;> cases hr : p.flags.val.testBit 2
  · -- Neither SYN nor RST.
    obtain ⟨o, ho, hov, hob⟩ := urgent_at_spec s.tcb r p.seq
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, bind_ok, nd, ho, r.ecnActive,
      r.cwrPending]
    refine ⟨_, flags_tail p _ _ _, ?_, writeSeg_keep p _ _ o⟩
    have hs : o.isSome = (TcpSpec.urgentField t (TcpSpec.liftSeq t.sndNext (seq p.seq))).isSome := by
      rw [← hov]; simp
    rw [writeSeg_view W.view p _ _ o hob, hov, hs]
  · -- RST.
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_true, bind_ok, nd, r.ecnActive,
      r.cwrPending]
    refine ⟨_, flags_tail p _ _ none, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [writeSeg_view W.view p _ _ none (fun x h => by cases h)]
    rfl
  · -- SYN.
    simp only [↓reduceIte, Bool.true_or, bind_ok, r.ecnEnabled]
    refine ⟨_, flags_tail p _ _ none, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [writeSeg_view W.view p _ _ none (fun x h => by cases h)]
    cases hA : p.flags.val.testBit 4 <;> rfl
  · -- SYN and RST.
    simp only [↓reduceIte, Bool.true_or, bind_ok, r.ecnEnabled]
    refine ⟨_, flags_tail p _ _ none, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [writeSeg_view W.view p _ _ none (fun x h => by cases h)]
    cases hA : p.flags.val.testBit 4 <;> rfl

#print axioms new_data_spec
#print axioms urgent_field_spec
#print axioms urgent_at_spec
#print axioms decorate_flags_spec

end TcpEngineRefines
