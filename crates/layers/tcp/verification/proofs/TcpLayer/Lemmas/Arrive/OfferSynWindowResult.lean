import TcpLayer.Effect.Arrive.ListenAgain
import TcpSegment
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Lt32
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.DialStays
import TcpLayer.Effect.Conn.EnterTimeWait
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Arrive.CrossingSynAck
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Arrive.RecordWindow

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

/-! # An arriving segment in the synchronized states and SYN-RECEIVED, against rfc/tcp

`Tcp::take` decodes a segment's octets with the proved codec
(`fictionet_proto_tcp::segment::decode`), takes its fields (`seg_of`) and,
for a row in SYN-RECEIVED or a synchronized state, runs `Conn::arrive_open`:
RFC 9293 section 3.10.7.4's checks. `arrive_rfc` states what that path does
for octets `rfc/tcp` decodes to a segment, each part against `rfc/tcp`'s own
definitions: RFC 7323 section 5.3's PAWS (`paws`, `PawsTsInput`), Table 6
(`acceptable`), RFC 5961 section 3.2's reset rules (`rstInCurrentWindow`),
section 4's challenge ACK for a SYN, the ACK check with RFC 5961 section
5.2's mitigation (`ackAction`), and the in-order text moving RCV.NXT. -/

deriving instance DecidableEq for congestion.Recovery

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-! ## Completed steps -/

theorem ok_ne_vis {α : Type} (y : α) (e) (k) : (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_ne_div {α : Type} (y : α) : (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_inj {α : Type} {x y : α} (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

/-- A `do` block that completes ran its first step to completion. -/
theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = Result.ok y) : ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok y := h
    rw [bind_vis] at h'; exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok y := h
    rw [bind_div] at h'; exact absurd h'.symm (ok_ne_div _)

theorem mul_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x * y = Result.ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  have hm : x * y = UScalar.mul x y := rfl
  rw [← hm, h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem add_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x + y = Result.ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem sub_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x - y = Result.ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

/-! ## Control bits -/

theorem has_spec (f b : U8) : arrive.has f b ⦃ r => r = decide (f.val &&& b.val ≠ 0) ⦄ := by
  rw [TcpLayerHas.has_eq]
  simp only [WP.spec_ok]
  by_cases h : f &&& b = 0#u8
  · have : (f &&& b).val = 0 := by rw [h]; rfl
    rw [UScalar.val_and] at this; simp [h, this]
  · have : (f &&& b).val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    rw [UScalar.val_and] at this; simp [h, this]


theorem has_rst (f : U8) : arrive.has f arrive.RST = ok (TcpProtoSpec.Flags.ofNat f.val).rst :=
  TcpLayerHas.has_bit f _ 2 (by simp [arrive.RST_eq])
theorem has_syn (f : U8) : arrive.has f arrive.SYN = ok (TcpProtoSpec.Flags.ofNat f.val).syn :=
  TcpLayerHas.has_bit f _ 1 (by simp [arrive.SYN_eq])
theorem has_fin (f : U8) : arrive.has f arrive.FIN = ok (TcpProtoSpec.Flags.ofNat f.val).fin :=
  TcpLayerHas.has_bit f _ 0 (by simp [arrive.FIN_eq])
theorem has_ack (f : U8) : arrive.has f arrive.ACK = ok (TcpProtoSpec.Flags.ofNat f.val).ack :=
  TcpLayerHas.has_bit f _ 4 (by simp [arrive.ACK_eq])
theorem has_cwr (f : U8) : arrive.has f arrive.CWR = ok (TcpProtoSpec.Flags.ofNat f.val).cwr :=
  TcpLayerHas.has_bit f _ 7 (by simp [arrive.CWR_eq])

theorem has_urg (f : U8) : arrive.has f arrive.URG = ok (TcpProtoSpec.Flags.ofNat f.val).urg :=
  TcpLayerHas.has_bit f _ 5 (by simp [arrive.URG_eq])

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-! ## The decoded segment -/

theorem decode_ok_len (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) (seg : TcpProtoSpec.Segment)
    (h : TcpProtoSpec.decode net bs = .ok seg) :
    4 * seg.header.dataOffset ≤ bs.length ∧ bs.length ≤ 65535 := by
  have hmax : TcpProtoSpec.maxSegmentLen net ≤ 65535 := by
    cases net <;> simp [TcpProtoSpec.maxSegmentLen]
  unfold TcpProtoSpec.decode at h
  by_cases a1 : bs.length < TcpProtoSpec.fixedHeaderLen
  · simp [a1] at h
  by_cases a2 : TcpProtoSpec.maxSegmentLen net < bs.length
  · simp [a1, a2] at h
  by_cases a3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
  · simp [a1, a2, a3] at h
  by_cases a4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
  · simp [a1, a2, a3, a4] at h
  by_cases a5 : TcpProtoSpec.checksumOk net bs = true
  · cases ho : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
    | error e => simp [a1, a2, a3, a4, a5, ho] at h
    | ok os =>
      simp [a1, a2, a3, a4, a5, ho] at h
      subst h
      exact ⟨by simp only []; omega, by omega⟩
  · simp [a1, a2, a3, a4, a5] at h

/-! ## The rules' small steps -/

theorem segment_length_spec (sg : arrive.Seg) (h : sg.text.val < 4294967296) :
    arrive.segment_length sg ⦃ L =>
      L.val = sg.text.val + (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then 1 else 0) +
        (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin then 1 else 0) ⦄ := by
  unfold arrive.segment_length
  rw [has_syn, bind_ok, has_fin]
  simp only [lift, bind_ok]
  have hc : (UScalar.cast UScalarTy.U64 sg.text).val = sg.text.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt; omega
  split <;> split <;> step* <;> simp_all

theorem lt32_spec (s t : U32) :
    seq.lt32 s t ⦃ b => b = TcpProtoSpec.lt32 (UInt32.ofNat s.val) (UInt32.ofNat t.val) ⦄ := by
  simp only [TcpEffect.lt32_eq, WP.spec_ok]
  set d := core.num.U32.wrapping_sub t s
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  have hs := s.hBounds
  have ht := t.hBounds
  have hsv : (UInt32.ofNat s.val).toNat = s.val := UInt32.toNat_ofNat_of_lt' (by simpa using hs)
  have htv : (UInt32.ofNat t.val).toNat = t.val := UInt32.toNat_ofNat_of_lt' (by simpa using ht)
  have hd := UInt32.toNat_sub (UInt32.ofNat t.val) (UInt32.ofNat s.val)
  rw [hsv, htv] at hd
  have hdv : d.val = (2 ^ 32 - s.val + t.val) % 2 ^ 32 := by
    dsimp only [d]
    rw [core.num.U32.wrapping_sub_val_eq, UScalar.size_def, UScalarTy.U32_numBits_eq, Nat.add_comm]
  simp only [TcpProtoSpec.Before.lt32, hd, ← hdv]
  have h1 : (0#u32 < d) ↔ 0 < d.val := by constructor <;> intro h <;> scalar_tac
  have h2 : (d < 2147483648#u32) ↔ d.val < 2 ^ 31 := by constructor <;> intro h <;> scalar_tac
  rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2]

/-! ## Serial order on words -/

theorem lt32_nat (s t : UInt32) : TcpProtoSpec.lt32 s t =
    decide (0 < (t.toNat + 4294967296 - s.toNat) % 4294967296 ∧
      (t.toNat + 4294967296 - s.toNat) % 4294967296 < 2147483648) := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  have hs := s.toNat_lt
  have ht := t.toNat_lt
  have hd := UInt32.toNat_sub t s
  simp only [TcpProtoSpec.Before.lt32, hd]
  have e : (2 ^ 32 - s.toNat + t.toNat) % 2 ^ 32 = (t.toNat + 4294967296 - s.toNat) % 4294967296 := by
    congr 1; omega
  rw [e]
  simp

theorem le32_nat (s t : UInt32) : TcpProtoSpec.le32 s t =
    decide ((t.toNat + 4294967296 - s.toNat) % 4294967296 < 2147483648) := by
  unfold TcpProtoSpec.le32
  rw [lt32_nat]
  have hs := s.toNat_lt
  have ht := t.toNat_lt
  by_cases h : s = t
  · subst h; simp
  · have hne : s.toNat ≠ t.toNat := fun e => h (UInt32.toNat_inj.mp e)
    have : (s == t) = false := by simp [h]
    rw [this, Bool.false_or, decide_eq_decide]
    constructor
    · intro h; exact h.2
    · intro h'; exact ⟨by omega, h'⟩

/-! ## PAWS -/

/-- RFC 7323 section 5.3 as `rfc/tcp` states it, for any `tsRecentValid`:
the verdict accepts exactly a segment in the window that R1 does not
reject. -/
theorem paws_accept_gen (st : TcpProtoSpec.TsState)
    (s : TcpProtoSpec.Segment) (tsVal : Option UInt32) (inW : Bool) :
    (TcpProtoSpec.paws st s tsVal inW).1 = .accept ↔
      (inW = true ∧ ¬ (s.header.flags.rst = false ∧ st.tsRecentValid = true ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v st.tsRecent = true)) := by
  unfold TcpProtoSpec.paws
  cases hr : s.header.flags.rst
  · cases tsVal with
    | none => cases inW <;> simp
    | some v =>
      cases hv : st.tsRecentValid
      · cases inW <;> simp
        split <;> simp
      · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hl : TcpProtoSpec.lt32 v st.tsRecent
        · cases inW
          · simp
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
            split <;> simp [hl]
        · simp [hl]
  · cases inW <;> simp

theorem paws_outside (st : TcpProtoSpec.TsState)
    (s : TcpProtoSpec.Segment) (tsVal : Option UInt32) (inW : Bool) :
    (TcpProtoSpec.paws st s tsVal inW).1 = .outsideWindow ↔
      (inW = false ∧ ¬ (s.header.flags.rst = false ∧ st.tsRecentValid = true ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v st.tsRecent = true)) := by
  unfold TcpProtoSpec.paws
  cases hr : s.header.flags.rst
  · cases tsVal with
    | none => cases inW <;> simp
    | some v =>
      cases hv : st.tsRecentValid <;> cases hl : TcpProtoSpec.lt32 v st.tsRecent <;>
        cases inW <;> simp [hv, hl] <;> split <;> simp
  · cases inW <;> simp

theorem receive_window_eq {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (x : conn.Conn B E) :
    ∃ W, conn.Conn.receive_window iR iM eR eM x = ok W ∧ W.val = x.incarnation.recv.edge.val - x.incarnation.recv.next.val := by
  rewrite [conn.Conn.receive_window_eq]
  exact ok_of_spec (sub0_spec _ _)

section frames

/-! ## What the ACK check's steps leave of the receiving side -/

/-- The fields of the zero-window probe clock and its answer. On the ACK path only
`zwp_acked` writes them. -/
abbrev ackProbe {B E : Type} (row : conn.Conn B E) : Bool × U64 × conn.Probe × conn.Answered :=
  (row.incarnation.retrans.probe_seen, row.incarnation.retrans.probe_ms,
    row.incarnation.retrans.probe_owed, row.incarnation.probe_answered)

/-- What the ACK check keeps of `row`, with `p` in place of its probe fields. -/
abbrev ackReceiveStorageAt {B E : Type} (full : Bool) (row : conn.Conn B E)
    (p : Bool × U64 × conn.Probe × conn.Answered) :=
  (row.incarnation.recv_cold.early_fin, row.recv_buffer, row.early,
    (row.incarnation.retrans.first_handoff, row.incarnation.send_cold.first_syn_ack,
      row.incarnation.agreed.stamps, row.incarnation.send_cold.ts_bytes_at, row.now,
      TcpEffect.numbering row),
    row.incarnation.send_cold.timer_resent,
    row.incarnation.send.fin, row.incarnation.send.max,
    bif full then 0#u64 else row.incarnation.send_cold.largest_flight_segment, p)

abbrev ackReceiveStorage {B E : Type} (full : Bool) (row : conn.Conn B E) :=
  ackReceiveStorageAt full row (ackProbe row)

/-- A step keeps everything `ackReceiveStorage` reads except the probe fields. -/
abbrev AckKeptButProbe {B E : Type} (full : Bool) (before after : conn.Conn B E) : Prop :=
  ackReceiveStorage full after = ackReceiveStorageAt full before (ackProbe after)

theorem ackKeptButProbe_of_eq {B E : Type} {full : Bool} {x d : conn.Conn B E}
    (h : ackReceiveStorage full d = ackReceiveStorage full x) : AckKeptButProbe full x d := by
  simp only [AckKeptButProbe, ackReceiveStorage, ackReceiveStorageAt, Prod.mk.injEq] at h ⊢
  obtain ⟨e1, e2, e3, e4, e6, e7, e8, e9, -⟩ := h
  exact ⟨e1, e2, e3, e4, e6, e7, e8, e9, trivial⟩

theorem AckKeptButProbe.trans {B E : Type} {full : Bool} {x y d : conn.Conn B E}
    (first : AckKeptButProbe full x y) (second : AckKeptButProbe full y d) :
    AckKeptButProbe full x d := by
  simp only [AckKeptButProbe, ackReceiveStorage, ackReceiveStorageAt, Prod.mk.injEq] at first second ⊢
  obtain ⟨e1, e2, e3, ⟨e4, e5, e10, e11, e12, e13, e14, e15, e16, e17⟩, e6, e7, e8, e9, -⟩ := first
  obtain ⟨f1, f2, f3, ⟨f4, f5, f10, f11, f12, f13, f14, f15, f16, f17⟩, f6, f7, f8, f9, -⟩ := second
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3,
    ⟨f4.trans e4, f5.trans e5, f10.trans e10, f11.trans e11, f12.trans e12, f13.trans e13, f14.trans e14, f15.trans e15,
      f16.trans e16, f17.trans e17⟩, f6.trans e6,
    f7.trans e7, f8.trans e8, f9.trans e9, trivial⟩

theorem AckKeptButProbe.trans_eq {B E : Type} {full : Bool} {x y d : conn.Conn B E}
    (first : AckKeptButProbe full x y) (second : ackReceiveStorage full d = ackReceiveStorage full y) :
    AckKeptButProbe full x d :=
  first.trans (ackKeptButProbe_of_eq second)
/-- Storage and cursor fields read before and after ACK accounting. -/
structure AckStorageReadback (B E : Type) where
  recv : conn.Receiving
  state : conn.State
  send : conn.Sending
  receiveStorage : U64 × ring.Ring B × assemble.Runs E ×
    (conn.FirstHandoff × conn.FirstSynAck × conn.Stamps × U64 × U64 × TcpEffect.Numbering) × assemble.Run × conn.Fin × U64 × U64 ×
    (Bool × U64 × conn.Probe × conn.Answered)
  sendBuffer : ring.Ring B
  flight : flight.Flight E
  owes : Bool
  waiter : Nat × U128 × Bool
  unaSince : U64
  persist : U64

abbrev ackStorageReadback {B E : Type} (full : Bool) (row : conn.Conn B E) : AckStorageReadback B E where
  recv := row.incarnation.recv
  state := row.incarnation.state
  send := row.incarnation.send
  receiveStorage := ackReceiveStorage full row
  sendBuffer := row.send_buffer
  flight := row.flight
  owes := row.owes
  waiter := (row.generation.val, row.incarnation.wait_v6, row.orphaned)
  unaSince := row.incarnation.retrans.una_since
  persist := row.incarnation.timers.persist

abbrev AckStorageFrame {B E : Type} (full : Bool) (before after : conn.Conn B E) : Prop :=
  ackStorageReadback full after = ackStorageReadback full before

namespace AckStorageFrame

variable {B E : Type} {full : Bool} {a b c : conn.Conn B E}

theorem refl (row : conn.Conn B E) : AckStorageFrame full row row := rfl

theorem trans (first : AckStorageFrame full a b) (second : AckStorageFrame full b c) :
    AckStorageFrame full a c := Eq.trans second first

theorem recv (frame : AckStorageFrame full a b) :
    b.incarnation.recv = a.incarnation.recv :=
  congrArg AckStorageReadback.recv frame

theorem state (frame : AckStorageFrame full a b) :
    b.incarnation.state = a.incarnation.state :=
  congrArg AckStorageReadback.state frame

theorem send (frame : AckStorageFrame full a b) :
    b.incarnation.send = a.incarnation.send :=
  congrArg AckStorageReadback.send frame

theorem receiveStorage (frame : AckStorageFrame full a b) :
    ackReceiveStorage full b = ackReceiveStorage full a :=
  congrArg AckStorageReadback.receiveStorage frame

theorem sendBuffer (frame : AckStorageFrame full a b) :
    b.send_buffer = a.send_buffer :=
  congrArg AckStorageReadback.sendBuffer frame

theorem flight (frame : AckStorageFrame full a b) :
    b.flight = a.flight :=
  congrArg AckStorageReadback.flight frame

theorem owes (frame : AckStorageFrame full a b) :
    b.owes = a.owes :=
  congrArg AckStorageReadback.owes frame

theorem waiter (frame : AckStorageFrame full a b) :
    (b.generation.val, b.incarnation.wait_v6, b.orphaned) =
      (a.generation.val, a.incarnation.wait_v6, a.orphaned) :=
  congrArg AckStorageReadback.waiter frame

theorem unaSince (frame : AckStorageFrame full a b) :
    b.incarnation.retrans.una_since = a.incarnation.retrans.una_since :=
  congrArg AckStorageReadback.unaSince frame

theorem persist (frame : AckStorageFrame full a b) :
    b.incarnation.timers.persist = a.incarnation.timers.persist :=
  congrArg AckStorageReadback.persist frame

end AckStorageFrame

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem set_retransmit_storage_frame (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) :
    AckStorageFrame full x d := by
  rewrite [conn.Conn.set_retransmit_eq] at h
  rw [← ok_inj h]

theorem set_retransmit_frame (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  have frame := set_retransmit_storage_frame iR iM eR eM true x d t h
  exact ⟨frame.recv, frame.state, frame.send⟩

theorem advance_una_cubic_storage_frame (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    AckStorageFrame full x d := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

theorem advance_una_cubic_frame (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  have frame := advance_una_cubic_storage_frame iR iM eR eM true x d ack acked next h
  exact ⟨frame.recv, frame.state, frame.send⟩

/-- Reading feedback for the recovery round only changes its send count. -/
theorem ep_round_check_result (x d : conn.Conn B E) (covered : Bool)
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) :
    ∃ count, d = { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := count } } := by
  unfold arrive.Conn.ep_round_check at h
  cases hrp : x.incarnation.congestion.repair <;> simp only [hrp, bind_ok, uncurry_apply_pair] at h <;>
    split at h <;> rw [← ok_inj h] <;> rw [← hrp]
  · exact ⟨0#u64, rfl⟩
  · exact ⟨x.incarnation.send_cold.ep_seg_sent, rfl⟩
  · exact ⟨0#u64, rfl⟩
  · exact ⟨x.incarnation.send_cold.ep_seg_sent, rfl⟩

theorem ep_round_ack_result (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) :
    ∃ count, d = { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := count } } := by
  unfold arrive.Conn.ep_round_ack at h
  exact ep_round_check_result iR iM eR eM x d _ h

theorem clear_limited_storage_frame (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    AckStorageFrame full x d := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at h
  rw [← ok_inj h]

theorem clear_limited_receive_frame (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send ∧
      ackReceiveStorage full d = ackReceiveStorage full x := by
  have frame := clear_limited_storage_frame iR iM eR eM full x d h
  exact ⟨frame.recv, frame.state, frame.send, frame.receiveStorage⟩

theorem arm_idle_frame (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  rw [TcpEffect.arm_idle_eq] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem init_recovery_budget_frame (x d : conn.Conn B E) (flight una next : U64)
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x flight una next = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem record_window_frame (x d : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.record_window iR iM eR eM x p a w = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una ∧
      d.recv_buffer = x.recv_buffer := by
  rw [TcpEffect.record_window_eq] at h
  rw [← ok_inj h, TcpEffect.recordWindow_frame x p a w]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! The ACK check leaves receive storage and the held FIN in place. -/

theorem set_retransmit_ack_storage (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x :=
  (set_retransmit_storage_frame iR iM eR eM full x d t h).receiveStorage

theorem advance_una_cubic_ack_storage (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x :=
  (advance_una_cubic_storage_frame iR iM eR eM full x d ack acked next h).receiveStorage

theorem arm_idle_ack_storage (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  rw [TcpEffect.arm_idle_eq] at h
  rw [← ok_inj h]

end frames

/-! ## The ACK check in sequence space -/

theorem ofNat32 (n : Nat) : (UInt32.ofNat n).toNat = n % 4294967296 := by simp

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem enter_time_wait_ack_storage (x d : conn.Conn B E) (now : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM x now = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  rewrite [conn.Conn.enter_time_wait_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

end ackcheck

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem usize_lt (i : Usize) : i.val < 2 ^ 64 := by
  have h := i.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    apply Nat.pow_le_pow_right (by norm_num)
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e
    · rw [e]; norm_num
    · rw [e]
  exact lt_of_lt_of_le h this

theorem index_range_len (bytes s : Slice U8) (a b : Usize)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      { start := a, «end» := b } = ok s) :
    s.length = b.val - a.val ∧ a.val ≤ b.val ∧ b.val ≤ bytes.length := by
  have h' := h
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
  split at h'
  · rename_i hc
    obtain ⟨hab, hb⟩ := hc
    have hab' : a.val ≤ b.val := by scalar_tac
    have hb' : b.val ≤ bytes.length := by scalar_tac
    obtain ⟨s1, hs1, _, hl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } bytes
        hab hb)
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice] at h
    rw [h] at hs1
    rw [ok_inj hs1, hl]
    exact ⟨rfl, hab', hb'⟩
  · simp at h'

theorem bind_ok_inv_pair {α β γ : Type} {m : Result (α × β)} {f : α → β → Result γ} {z : γ}
    (h : (do let (a, b) ← m; f a b) = ok z) :
    ∃ a b, m = ok (a, b) ∧ f a b = ok z := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_ok_inv h
  exact ⟨a, b, hm, hf⟩

theorem enter_time_wait_recv (y d : conn.Conn B E) (now : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM y now = ok d) : d.incarnation.recv = y.incarnation.recv ∧ d.incarnation.state = .TimeWait := by
  rewrite [conn.Conn.enter_time_wait_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem enter_time_wait_ack_owed (y d : conn.Conn B E) (now : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM y now = ok d) : d.incarnation.ack_owed = y.incarnation.ack_owed := by
  rewrite [conn.Conn.enter_time_wait_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

theorem arm_idle_ack_owed (x d : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM x = ok d) : d.incarnation.ack_owed = x.incarnation.ack_owed := by
  rw [TcpEffect.arm_idle_eq] at h
  rw [← ok_inj h]

theorem cast_u64_usize (x : U64) (h : x.val < 4294967296) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  omega

theorem cast_usize_u64 (x : Usize) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (usize_lt x)

/-- The octets `take_text` takes from RCV.NXT out of `offered` past it: as
many as RCV.WND and the buffer's `room` hold and, while early text is held,
no further than a FIN kept ahead of RCV.NXT (RFC 9293 section 3.10.7.4:
text after the FIN cannot extend the stream). -/
def takenCount (x : conn.Conn B E) (offered room : Nat) : Nat :=
  min (min (min offered (x.incarnation.recv.edge.val - x.incarnation.recv.next.val)) room)
    (if x.early.len ≠ 0#usize ∧ x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
     then x.incarnation.recv_cold.early_fin.val - x.incarnation.recv.next.val else offered)

theorem fin_room_val (x : conn.Conn B E) (v : U64)
    (h : arrive.Conn.fin_room iR iM eR eM x = ok v) :
    v.val = if x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
      then x.incarnation.recv_cold.early_fin.val - x.incarnation.recv.next.val else 18446744073709551615 := by
  unfold arrive.Conn.fin_room at h
  split at h
  · rename_i hge
    have hle : x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hge
    rw [ite_eq_left hle]
    exact (sub_ok _ _ _ h).2
  · rename_i hlt
    have hnle : ¬ x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hlt
    rw [ite_eq_right hnle, ← ok_inj h]
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]

theorem takenCount_congr (x y : conn.Conn B E) (a b : Nat)
    (h1 : x.incarnation.recv.edge = y.incarnation.recv.edge) (h2 : x.incarnation.recv.next = y.incarnation.recv.next)
    (h3 : x.early.len = y.early.len) (h4 : x.incarnation.recv_cold.early_fin = y.incarnation.recv_cold.early_fin) :
    takenCount x a b = takenCount y a b := by
  unfold takenCount; rw [h1, h2, h3, h4]

end text

section resets
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem listen_again_state (y d : conn.Conn B E) (h : arrive.Conn.listen_again iR iM eR eM y = ok d) :
    d.incarnation.state = .Listen := by
  rw [TcpEffect.listen_again_eq] at h
  rw [← ok_inj h]

theorem passive_back_to_listen_state (y d : conn.Conn B E)
    (h : arrive.Conn.passive_back_to_listen iR iM eR eM y = ok d) :
    d.incarnation.state = .Listen := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM y d).mp h with
  | @mk l listen =>
    obtain ⟨_, heq⟩ := TcpLayerPassiveBackToListen.abandon_frame l (UScalar.cast .U64 y.send_buffer.len)
    rw [heq]
    exact listen_again_state iR iM eR eM y l listen

theorem time_wait_again_of_syn (row : conn.Conn B E) (flags : U8)
    (sequence : U32) (text : Usize) (syn : (TcpProtoSpec.Flags.ofNat flags.val).syn = true) :
    arrive.Conn.time_wait_again iR iM eR eM row flags sequence text = ok row := by
  unfold arrive.Conn.time_wait_again
  cases state : row.incarnation.state <;>
    (simp only [has_fin, has_syn, syn, bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [← state])

end resets

theorem ofNat32_eq (a b : Nat) : UInt32.ofNat a = UInt32.ofNat b ↔ a % 4294967296 = b % 4294967296 := by
  rw [← UInt32.toNat_inj, ofNat32, ofNat32]

theorem ofNat_mod (n : Nat) : UInt32.ofNat (n % 4294967296) = UInt32.ofNat n := by
  rw [ofNat32_eq, Nat.mod_mod]

theorem ofNat_sub_one {s : Nat} (hs : 1 ≤ s) : UInt32.ofNat s - 1 = UInt32.ofNat (s - 1) := by
  apply UInt32.toNat_inj.mp
  have h1 : (1 : UInt32).toNat = 1 := rfl
  simp only [UInt32.toNat_sub, ofNat32, h1, Nat.reducePow]
  omega

/-- The FIN of a segment at SEG.SEQ with SEG.LEN - 1 octets of text lies
just before RCV.NXT: in the row's positions and in sequence numbers alike. -/
theorem fin_again_iff (N q L : Nat) (hN : 4294967296 ≤ N) (hq : q < 4294967296) (hL : L < 65536) :
    lifted N q + L + 1 = N ↔ UInt32.ofNat q + UInt32.ofNat L + 1 = UInt32.ofNat N := by
  rw [← UInt32.toNat_inj]
  simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
  unfold lifted dist
  split <;> omega

theorem inorder_lift (N q : Nat) (hN : 4294967296 ≤ N) (hq : q < 4294967296)
    (hle : (N % 4294967296 + 4294967296 - q) % 4294967296 < 2147483648) :
    lifted N q ≤ N ∧ N - lifted N q = (4294967296 - q + N % 4294967296) % 4294967296 := by
  unfold lifted dist
  split <;> omega

theorem bool_logic (P inW r : Bool) (Q V : Prop) (hpv : P = true ↔ (r = false ∧ Q))
    (e : V ↔ (inW = true ∧ ¬ (r = false ∧ Q))) : V ↔ (P = false ∧ inW = true) := by
  rw [e]
  cases P <;> cases inW <;> cases r <;> simp_all

theorem wire_val (x : U64) : ∃ w, seq.wire x = ok w ∧ w.val = x.val % 4294967296 :=
  TcpEffect.wire_exists x

theorem uscalar_lt_iff {ty : UScalarTy} (a b : UScalar ty) : (a < b) ↔ a.val < b.val := by
  constructor <;> intro h <;> scalar_tac

theorem uscalar_le_iff {ty : UScalarTy} (a b : UScalar ty) : (a ≤ b) ↔ a.val ≤ b.val := by
  constructor <;> intro h <;> scalar_tac

theorem predicted_flags_bits (fl : U8)
    (h : fl &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = arrive.ACK) :
    (TcpProtoSpec.Flags.ofNat fl.val).fin = false ∧
    (TcpProtoSpec.Flags.ofNat fl.val).syn = false ∧
    (TcpProtoSpec.Flags.ofNat fl.val).rst = false ∧
    (TcpProtoSpec.Flags.ofNat fl.val).ack = true := by
  have hm : ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = 247#u8 := by
    apply UScalar.eq_of_val_eq
    simp [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq,
      UScalar.val_or]
  rw [hm] at h
  have hv : fl.val &&& 247 = 16 := by
    have := congrArg (fun x : U8 => x.val) h
    simpa [UScalar.val_and, arrive.ACK_eq] using this
  have hbit : ∀ k, (fl.val &&& 247).testBit k = (16 : Nat).testBit k := fun k => by rw [hv]
  have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h4 := hbit 4
  simp only [Nat.testBit_and] at h0 h1 h2 h4
  have hm0 : (247 : Nat).testBit 0 = true := by decide
  have hm1 : (247 : Nat).testBit 1 = true := by decide
  have hm2 : (247 : Nat).testBit 2 = true := by decide
  have hm4 : (247 : Nat).testBit 4 = true := by decide
  have ha0 : (16 : Nat).testBit 0 = false := by decide
  have ha1 : (16 : Nat).testBit 1 = false := by decide
  have ha2 : (16 : Nat).testBit 2 = false := by decide
  have ha4 : (16 : Nat).testBit 4 = true := by decide
  simp only [hm0, hm1, hm2, hm4, ha0, ha1, ha2, ha4, Bool.and_true] at h0 h1 h2 h4
  exact ⟨h0, h1, h2, h4⟩

/-- The crossing mark leaves rows outside an awaited crossing unchanged. -/
theorem crossing_arrived_inactive {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (inactive : c.incarnation.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok c := by
  unfold arrive.Conn.crossing_syn_ack_arrived
  rcases inactive with state | pending
  · cases hs : c.incarnation.state
    case SynReceived => exact False.elim (state hs)
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [← hs]
  · cases hs : c.incarnation.state <;> cases hc : c.incarnation.send_cold.crossing
    all_goals first
      | exact absurd hc pending
      | (simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; rw [← hs, ← hc])
      | (simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; rw [← hs])

/-- The first crossed SYN,ACK is marked `Arrived`, nothing else changed. -/
theorem crossing_arrived_result {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (ack : U64) (state : c.incarnation.state = .SynReceived)
    (pending : c.incarnation.send_cold.crossing = .Awaited) (peer : seq.wire c.incarnation.recv.irs = ok sg.seq)
    (liftedAck : seq.lift_seq c.incarnation.send.iss sg.ack = ok ack)
    (cover : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max) :
    arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok {
      c with incarnation.send_cold := { c.incarnation.send_cold with crossing := .Arrived } } := by
  have low : ¬ ack ≤ c.incarnation.send.iss := not_le_of_gt cover.1
  have high : ¬ c.incarnation.send.max < ack := not_lt_of_ge cover.2
  unfold arrive.Conn.crossing_syn_ack_arrived
  simp only [state, pending, peer, liftedAck, low, high, bind_ok,
    uncurry_apply_pair, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]

/-- Without the `Arrived` mark, taking the crossed SYN,ACK's options changes
nothing. -/
theorem crossing_syn_ack_inactive {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (unmarked : c.incarnation.send_cold.crossing ≠ .Arrived) :
    arrive.Conn.crossing_syn_ack iR iM eR eM c sg = ok c :=
  (TcpEffect.crossing_syn_ack_effect iR iM eR eM c sg c).mpr (.kept unmarked)

#print axioms crossing_arrived_inactive
#print axioms crossing_arrived_result
#print axioms crossing_syn_ack_inactive
/-- The SYN,ACK's unscaled window moves only RCV.WND's right edge. -/
theorem offer_syn_window_result {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_syn_window iR iM eR eM c = ok c') :
    ∃ e, c' = { c with incarnation.recv := { c.incarnation.recv with edge := e } } := by
  unfold arrive.Conn.offer_syn_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨e, _, h⟩ := bind_ok_inv h
  exact ⟨e, (ok_inj h).symm⟩

#print axioms offer_syn_window_result

section keptfin

/-! ## The FIN kept ahead of RCV.NXT -/

/-- A FIN kept ahead of RCV.NXT (`recv_cold.early_fin`) inside the window:
`join_early_held` takes it once RCV.NXT ends at it, and held and joined text
stop at it (RFC 9293 section 3.10.7.4). -/
def KeptFin {B E : Type} (c : conn.Conn B E) : Prop :=
  c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧ c.incarnation.recv_cold.early_fin.val < c.incarnation.recv.edge.val

/-- `join_early_held`'s test for the kept FIN, read on the row before the join. -/
theorem join_kept_cond {B E : Type} (c x : conn.Conn B E) (end_ : U64) {α : Type} (t u : Result α)
    (h1 : x.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin) (h2 : x.incarnation.recv.edge = c.incarnation.recv.edge)
    (h3 : x.incarnation.recv.next = end_) :
    (if (decide (end_ = x.incarnation.recv_cold.early_fin) && decide (end_ < x.incarnation.recv.edge)) = true then t else u) =
      (if x.incarnation.recv.next = c.incarnation.recv_cold.early_fin ∧ x.incarnation.recv.next < c.incarnation.recv.edge then t else u) := by
  rw [h1, h2, h3]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- With no FIN kept ahead of RCV.NXT inside the window, the join's test
for the kept FIN fails at any RCV.NXT at or past the row's. -/
theorem join_nokept_ite {B E : Type} (c x : conn.Conn B E) {α : Type} (t u : Result α)
    (hge : c.incarnation.recv.next.val ≤ x.incarnation.recv.next.val) (hnk : ¬ KeptFin c) :
    (if x.incarnation.recv.next = c.incarnation.recv_cold.early_fin ∧ x.incarnation.recv.next < c.incarnation.recv.edge then t else u) = u := by
  have hnc : ¬ (x.incarnation.recv.next = c.incarnation.recv_cold.early_fin ∧ x.incarnation.recv.next < c.incarnation.recv.edge) := by
    rintro ⟨h1, h2⟩
    apply hnk
    have h1v : x.incarnation.recv.next.val = c.incarnation.recv_cold.early_fin.val := by rw [h1]
    have h2v : x.incarnation.recv.next.val < c.incarnation.recv.edge.val := h2
    exact ⟨by omega, by omega⟩
  exact ite_eq_right_of_eq_false _ _ (eq_false hnc)

/-- `fin_room`: the octets from RCV.NXT up to a FIN kept ahead of it, or
`FAR` when the kept position is behind RCV.NXT. -/
theorem fin_room_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) :
    ∃ v, arrive.Conn.fin_room iR iM eR eM x = ok v ∧
      v.val = if x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val
        then x.incarnation.recv_cold.early_fin.val - x.incarnation.recv.next.val else 18446744073709551615 := by
  unfold arrive.Conn.fin_room
  split
  · rename_i hge
    have hle : x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hge
    obtain ⟨v, hv, hvv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := x.incarnation.recv_cold.early_fin) (y := x.incarnation.recv.next) hle)
    exact ⟨v, hv, by rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]; exact hvv⟩
  · rename_i hlt
    have hnle : ¬ x.incarnation.recv.next.val ≤ x.incarnation.recv_cold.early_fin.val := hlt
    refine ⟨seq.FAR, rfl, ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnle)]
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]

end keptfin
end TcpLayerArrive
