module

public import FictionetEngineQuicShape
public import Serial

@[expose] public section

/-! # First proofs over the translated QUIC packet paths

Theorems over the Aeneas translation of `engines/quic-shape/src/lib.rs`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape

namespace QuicShapeProofs

/-! ## Packet numbers: the composition with core's serial spec -/

/-- RFC 9000 section 17.1 and Appendix A.3: the receive path decodes packet
numbers exactly as the shared spec `SerialArithmetic.Quic.decode` does, through
core's translated `serial::quic_decode`. -/
theorem decode_number_spec (largest : Option U64) (octets : Usize) (truncated : U64) :
    ∃ r, decode_number largest octets truncated = ok r ∧
      r.map (·.val) =
        SerialArithmetic.Quic.decode (largest.map (·.val)) octets.val truncated.val := by
  unfold decode_number
  obtain ⟨r, hr, hv⟩ :=
    SerialProofs.quic_decode_spec largest (UScalar.cast .U64 octets) truncated
  refine ⟨r, by simp [lift, hr], ?_⟩
  rw [hv]
  congr 1
  have := octets.hBounds
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.numBits, h] at this ⊢ <;> omega

/-- RFC 9000 section 17.1: `octets` packet number octets represent `number`
for a receiver whose acknowledgment state is `acked` and `largestAcked`. -/
def Fits (acked : Bool) (largestAcked number octets : Nat) : Prop :=
  if acked then largestAcked < number ∧ 2 * (number - largestAcked) < 2 ^ (8 * octets)
  else number < 2 ^ (8 * octets)

theorem fits_window_spec (acked : Bool) (la number : U64) (octets : Nat) (window : U64)
    (hn : number.val < 2 ^ 62) (hw : window.val = 2 ^ (8 * octets)) :
    fits_window acked la number window ⦃ b => b = true ↔ Fits acked la.val number.val octets ⦄ := by
  unfold fits_window Fits
  cases acked
  · simp [hw]
  · simp only [↓reduceIte]
    split
    · step*
    · simp only [WP.spec_ok]
      constructor
      · intro h; cases h
      · intro h; scalar_tac

attribute [step] fits_window_spec

theorem packet_number_octets_loop_spec (acked : Bool) (la number : U64) (octets : Usize)
    (hn : number.val < 2 ^ 62) (h1 : 1 ≤ octets.val) (h5 : octets.val ≤ 5) :
    packet_number_octets_loop acked la number octets ⦃ r =>
      (r.val = 0 ∧ ∀ o, octets.val ≤ o → o ≤ 4 → ¬ Fits acked la.val number.val o) ∨
      (octets.val ≤ r.val ∧ r.val ≤ 4 ∧ Fits acked la.val number.val r.val ∧
        ∀ o, octets.val ≤ o → o < r.val → ¬ Fits acked la.val number.val o) ⦄ := by
  generalize hk : 5 - octets.val = k
  induction k using Nat.strong_induction_on generalizing octets with
  | _ k ih =>
    unfold packet_number_octets_loop
    split
    · rename_i hle
      have hle' : octets.val ≤ 4 := by scalar_tac
      step as ⟨i, hi⟩
      have hshift : (1 : Nat) <<< i.val % 2 ^ 64 = 2 ^ (8 * octets.val) := by
        rw [Nat.shiftLeft_eq, one_mul, hi]
        apply Nat.mod_eq_of_lt
        have : 8 * octets.val ≤ 32 := by omega
        calc 2 ^ (8 * octets.val) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) this
          _ < 2 ^ 64 := by decide
      step as ⟨window, hwin⟩
      step with fits_window_spec acked la number octets.val window hn
        (by simp_all [U64.size, U64.numBits]) as ⟨b, hb⟩
      split
      · rename_i htrue
        simp only [WP.spec_ok]
        right
        refine ⟨le_refl _, hle', hb.mp htrue, fun o h1o h2o => by omega⟩
      · rename_i hfalse
        step as ⟨o1, ho1⟩
        apply WP.spec_mono (ih (5 - o1.val) (by omega) o1 (by omega) (by omega) rfl)
        intro r hr
        rcases hr with ⟨hz, hall⟩ | ⟨hlo, hhi, hfit, hmin⟩
        · left
          refine ⟨hz, fun o ho hho => ?_⟩
          by_cases heq : o = octets.val
          · subst heq; intro hf; exact hfalse (hb.mpr hf)
          · exact hall o (by omega) hho
        · right
          refine ⟨by omega, hhi, hfit, fun o ho hor => ?_⟩
          by_cases heq : o = octets.val
          · subst heq; intro hf; exact hfalse (hb.mpr hf)
          · exact hmin o (by omega) hor
    · rename_i hgt
      have : octets.val = 5 := by scalar_tac
      simp only [WP.spec_ok]
      left
      exact ⟨rfl, fun o ho hho => by omega⟩

/-- RFC 9000 section 17.1 and Appendix A.2: the length the sender chooses is
an encoding the shared spec allows (`SerialArithmetic.Quic.EncodingAllowed`),
and no shorter one is. Zero means even four octets do not suffice. -/
theorem packet_number_octets_spec (acked : Bool) (la number : U64)
    (hn : number.val < 2 ^ 62) :
    packet_number_octets acked la number ⦃ r =>
      (r.val = 0 ∧ ∀ o, 1 ≤ o → o ≤ 4 →
        ¬ SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val o) ∨
      (1 ≤ r.val ∧ r.val ≤ 4 ∧
        SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val r.val ∧
        ∀ o, 1 ≤ o → o < r.val →
          ¬ SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val o) ⦄ := by
  unfold packet_number_octets
  have equiv : ∀ o, 1 ≤ o → o ≤ 4 →
      (SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val o ↔
        Fits acked la.val number.val o) := by
    intro o h1 h4
    unfold SerialArithmetic.Quic.EncodingAllowed Fits SerialArithmetic.Quic.window
      SerialArithmetic.Quic.FieldLength SerialArithmetic.Quic.quicLimit
    cases acked <;> simp <;> omega
  apply WP.spec_mono (packet_number_octets_loop_spec acked la number 1#usize hn (by simp) (by simp))
  intro r hr
  rcases hr with ⟨hz, hall⟩ | ⟨hlo, hhi, hfit, hmin⟩
  · left
    exact ⟨hz, fun o h1 h4 he => hall o (by simpa using h1) h4 ((equiv o h1 h4).mp he)⟩
  · right
    have hlo' : 1 ≤ r.val := by simpa using hlo
    refine ⟨hlo', hhi, (equiv _ hlo' hhi).mpr hfit, fun o h1 hor he =>
      hmin o (by simpa using h1) hor ((equiv o h1 (by omega)).mp he)⟩

/-! ## Sent-packet tracking -/

/-- The sent ring: at most `SENT_SLOTS` tracked packets, numbered
`base .. base + len`, the next number to send right after them, below 2^62. -/
def Ring (s : PacketSpace) : Prop :=
  s.len.val ≤ 128 ∧ s.head.val < 128 ∧ s.base.val + s.len.val = s.next.val ∧
    s.next.val < 2 ^ 62

/-- Sending is possible exactly while the ring has a free row and a packet
number is left (RFC 9000 section 12.3). -/
theorem can_send_spec (s : PacketSpace) (hr : Ring s) :
    s.can_send ⦃ b => b = true ↔ s.len.val < 128 ∧ s.next.val + 1 < 2 ^ 62 ⦄ := by
  obtain ⟨_, _, _, hn⟩ := hr
  unfold PacketSpace.can_send
  simp only [SENT_SLOTS, PN_LIMIT]
  split
  · simp only [WP.spec_ok]
    constructor
    · intro h; cases h
    · intro h; scalar_tac
  · step*

/-- RFC 9000 section 12.3: recording a send takes the next packet number,
tracks the packet in the ring, and keeps the ring's shape. -/
theorem record_sent_spec (s : PacketSpace) (hr : Ring s) (room : s.len.val < 128)
    (fresh : s.next.val + 1 < 2 ^ 62) (time bytes stream offset : U64)
    (hb : s.in_flight.val + bytes.val ≤ U64.max) :
    s.record_sent time bytes stream offset ⦃ r =>
      r.1 = s.next ∧ Ring r.2 ∧ r.2.len.val = s.len.val + 1 ∧
      r.2.next.val = s.next.val + 1 ∧ r.2.base = s.base ∧ r.2.head = s.head ∧
      r.2.in_flight.val = s.in_flight.val + bytes.val ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold PacketSpace.record_sent
  simp only [SENT_SLOTS]
  step*
  simp_all [Ring]
  omega

attribute [step] can_send_spec record_sent_spec

/-! ## ACK ranges against the ring: the work bound -/

/-- The ring's numbers, packets and next number are unchanged. -/
def SameShape (r s : PacketSpace) : Prop :=
  r.len = s.len ∧ r.head = s.head ∧ r.base = s.base ∧ r.next = s.next

theorem SameShape.ring {r s : PacketSpace} (h : SameShape r s) (hs : Ring s) : Ring r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Ring at *
  rw [h1, h2, h3, h4]
  exact hs

theorem SameShape.trans {a b c : PacketSpace} (h1 : SameShape a b) (h2 : SameShape b c) :
    SameShape a c := by
  obtain ⟨_, _, _, _⟩ := h1
  obtain ⟨_, _, _, _⟩ := h2
  unfold SameShape
  simp_all

/-- How many tracked packet numbers lie below `x`. -/
def below (s : PacketSpace) (x : Nat) : Nat :=
  min (max x s.base.val) (s.base.val + s.len.val) - s.base.val

theorem below_le (s : PacketSpace) (x : Nat) : below s x ≤ s.len.val := by
  unfold below; omega

/-- Only the counters an acknowledgment walk moves have moved. -/
def Walked (r s : Summary) (count : Nat) : Prop :=
  r.visited.val = s.visited.val + count ∧ r.acked.val ≤ s.acked.val + count ∧
    r.eliciting = s.eliciting ∧ r.stream_bytes = s.stream_bytes ∧ r.lost = s.lost ∧
    r.ranges = s.ranges

theorem slot_spec (s : PacketSpace) (hr : Ring s) (number : U64)
    (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val) :
    s.slot number ⦃ row => row.val < 128 ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold PacketSpace.slot
  simp only [SENT_SLOTS]
  step as ⟨i, hi⟩
  have hsmall : i.val < 128 := by omega
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .Usize i).val = i.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp only [h] <;> omega
  step*

attribute [step] slot_spec

theorem release_spec (s : PacketSpace) (bytes : U64) :
    s.release bytes ⦃ r => SameShape r s ∧ r.in_flight.val ≤ s.in_flight.val ⦄ := by
  unfold PacketSpace.release
  split
  · step*
    simp_all [SameShape]
  · simp [SameShape]

attribute [step] release_spec

/-- RFC 9000 section 13.1: acknowledging one tracked number visits one row
and newly acknowledges at most one packet. -/
theorem acknowledge_spec (s : PacketSpace) (hr : Ring s) (number : U64) (summary : Summary)
    (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val)
    (hv : summary.visited.val < U64.max) (ha : summary.acked.val < U64.max) :
    s.acknowledge number summary ⦃ r => SameShape r.1 s ∧ Walked r.2 summary 1 ⦄ := by
  unfold PacketSpace.acknowledge
  step as ⟨row, hrow⟩
  step as ⟨b, hb⟩
  split
  · step*
    simp_all [SameShape, Walked]
  · step*
    simp_all [SameShape, Walked]

attribute [step] acknowledge_spec

theorem mark_range_loop_spec (s : PacketSpace) (hr : Ring s) (summary : Summary)
    (number top : U64) (lo : s.base.val ≤ number.val) (hi : top.val < s.base.val + s.len.val)
    (hv : summary.visited.val + (top.val + 1 - number.val) ≤ U64.max)
    (ha : summary.acked.val + (top.val + 1 - number.val) ≤ U64.max) :
    s.mark_range_loop summary number top ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary (top.val + 1 - number.val) ⦄ := by
  generalize hk : top.val + 1 - number.val = k
  induction k using Nat.strong_induction_on generalizing s summary number with
  | _ k ih =>
    unfold PacketSpace.mark_range_loop
    split
    · rename_i hle
      have hle' : number.val ≤ top.val := by scalar_tac
      have hring := hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      step with acknowledge_spec s hring number summary lo (by omega)
        (by omega) (by omega) as ⟨s1, sum1, hshape, hwalk⟩
      step as ⟨n1, hn1⟩
      have hring1 : Ring s1 := hshape.ring hring
      obtain ⟨e1, e2, e3, e4⟩ := hshape
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hwalk
      have step1 := ih (top.val + 1 - n1.val) (by omega) s1 hring1 sum1 n1
        (by rw [e3]; omega) (by rw [e1, e3]; omega) (by omega) (by omega) rfl
      apply WP.spec_mono step1
      intro r ⟨hs, x1, x2, x3, x4, x5, x6⟩
      refine ⟨hs.trans ⟨e1, e2, e3, e4⟩, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> simp_all
    · rename_i hgt
      have : top.val + 1 - number.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, by omega, by omega, rfl, rfl, rfl, rfl⟩

attribute [step] mark_range_loop_spec

theorem mark_range_finish (s : PacketSpace) (hr : Ring s) (summary : Summary)
    (number top : U64) (count : Nat) (lo : s.base.val ≤ number.val)
    (hi : top.val < s.base.val + s.len.val)
    (hv : summary.visited.val + 128 ≤ U64.max) (ha : summary.acked.val + 128 ≤ U64.max)
    (hcount : top.val + 1 - number.val = count) :
    s.mark_range_loop summary number top ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary count ⦄ := by
  have hs := hr
  obtain ⟨h1, _, _, _⟩ := hs
  rw [← hcount]
  exact mark_range_loop_spec s hr summary number top lo hi (by omega) (by omega)

/-- RFC 9000 sections 13.1 and 21.9: marking one ACK range visits exactly
the tracked packet numbers in it, `below s (high + 1) - below s low`, and
newly acknowledges at most that many. The ring keeps its shape. -/
theorem mark_range_spec (s : PacketSpace) (hr : Ring s) (low high : U64) (summary : Summary)
    (hv : summary.visited.val + 128 ≤ U64.max) (ha : summary.acked.val + 128 ≤ U64.max) :
    s.mark_range low high summary ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary (below s (high.val + 1) - below s low.val) ⦄ := by
  have hring := hr
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold PacketSpace.mark_range
  split
  · rename_i hz
    have : s.len.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> simp only [below, this] <;> omega
  · rename_i hnz
    have hlen : 0 < s.len.val := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = s.len.val := by
      rw [hi]
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      apply Nat.mod_eq_of_lt
      omega
    step as ⟨i1, hi1⟩
    step as ⟨last, hlast⟩
    have hlastv : last.val = s.base.val + s.len.val - 1 := by omega
    split
    · simp only [WP.spec_ok]
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> simp only [below] <;> scalar_tac
    · split
      · simp only [WP.spec_ok]
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> simp only [below] <;>
          scalar_tac
      · rename_i hlow hhigh
        have hl : low.val ≤ last.val := by scalar_tac
        have hh : s.base.val ≤ high.val := by scalar_tac
        split <;> split <;> simp only [bind_ok] <;>
          apply mark_range_finish s hring summary _ _ _ (by scalar_tac) (by scalar_tac) hv ha <;>
          simp only [below] <;> scalar_tac

attribute [step] mark_range_spec

/-! ## Variable-length integers -/

theorem read_varint_loop_spec (buf : Slice U8) (start length : Usize) (value : U64) (i : Usize)
    (hi1 : 1 ≤ i.val) (hil : i.val ≤ length.val) (hl : length.val ≤ 8)
    (hb : start.val + length.val ≤ buf.length) (hv : value.val < 2 ^ (8 * i.val - 2)) :
    read_varint_loop buf start length value i ⦃ v => v.val < 2 ^ (8 * length.val - 2) ⦄ := by
  generalize hk : length.val - i.val = k
  induction k using Nat.strong_induction_on generalizing value i with
  | _ k ih =>
    unfold read_varint_loop
    split
    · rename_i hlt
      have hlt' : i.val < length.val := by scalar_tac
      have hsmall : value.val < 2 ^ 54 :=
        lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
      step as ⟨i1, hi1v, _⟩
      have hshift : i1.val = value.val * 256 := by
        rw [hi1v]
        have e8 : value.val <<< 8 = value.val * 256 := by
          simp [Nat.shiftLeft_eq]
        rw [e8]
        apply Nat.mod_eq_of_lt
        simp only [U64.size, U64.numBits, UScalarTy.numBits]
        omega
      step as ⟨i2, hi2⟩
      step as ⟨byte, hbyte⟩
      simp only [lift, bind_ok]
      have hbound : (i1 ||| UScalar.cast .U64 byte).val < 2 ^ (8 * (i.val + 1) - 2) := by
        simp only [UScalar.val_or]
        apply Nat.or_lt_two_pow
        · rw [hshift]
          have h1 : 8 * (i.val + 1) - 2 = (8 * i.val - 2) + 8 := by omega
          rw [h1, Nat.pow_add]
          have := hv
          omega
        · simp only [UScalar.cast_val_eq, UScalarTy.numBits]
          have hb8 : byte.val < 256 := by scalar_tac
          have : byte.val % 2 ^ 64 = byte.val := Nat.mod_eq_of_lt (by omega)
          rw [this]
          calc byte.val < 2 ^ 8 := by simpa using hb8
            _ ≤ 2 ^ (8 * (i.val + 1) - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      step as ⟨i5, hi5⟩
      exact ih (length.val - i5.val) (by omega) _ i5 (by omega) (by omega) (by rw [hi5]; exact hbound)
        rfl
    · rename_i hge
      have : i.val = length.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← this]
      exact hv

/-- RFC 9000 section 16: a variable-length integer that is read ends after
its start, inside the buffer, and is below 2^62. -/
theorem read_varint_spec (buf : Slice U8) (start : Usize) :
    read_varint buf start ⦃ o => ∀ v e, o = some (v, e) →
      start.val < e.val ∧ e.val ≤ buf.length ∧ e.val ≤ start.val + 8 ∧ v.val < 2 ^ 62 ⦄ := by
  unfold read_varint
  dsimp only
  split
  · simp
  · rename_i hlt
    have hlt' : start.val < buf.length := by scalar_tac
    step as ⟨first, hfirst⟩
    step as ⟨i1, hi1v⟩
    have hi1 : i1.val ≤ 3 := by
      have : first.val < 256 := by scalar_tac
      have h6 : i1.val = first.val / 64 := by
        rw [hi1v]
        simp [Nat.shiftRight_eq_div_pow]
      omega
    step as ⟨length, hlen, _⟩
    · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    have hlenv : length.val = 2 ^ i1.val := by
      rw [hlen]
      simp only [Nat.shiftLeft_eq, one_mul]
      apply Nat.mod_eq_of_lt
      have : 2 ^ i1.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hi1
      have : 2 ^ 3 < Usize.size := by scalar_tac
      omega
    have hl8 : length.val ≤ 8 := by
      rw [hlenv]
      calc 2 ^ i1.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hi1
        _ = 8 := by decide
    have hl1 : 1 ≤ length.val := by rw [hlenv]; exact Nat.one_le_two_pow
    step as ⟨i3, hi3⟩
    split
    · simp
    · rename_i hfits
      have hfits' : length.val ≤ buf.length - start.val := by scalar_tac
      simp only [lift, bind_ok]
      have hv0 : (UScalar.cast .U64 (first &&& 63#u8)).val < 2 ^ (8 * (1#usize).val - 2) := by
        simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_and]
        have : first.val &&& (63#u8).val < 2 ^ 6 := Nat.and_lt_two_pow _ (by simp)
        have h64 : first.val &&& (63#u8).val < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h64]
        simpa using this
      step with read_varint_loop_spec buf start length _ 1#usize (by simp) (by simpa using hl1) hl8
        (by omega) hv0 as ⟨value, hvalue⟩
      step as ⟨e, he⟩
      simp only [Option.some.injEq, Prod.mk.injEq]
      intro v e' ⟨hv', he'⟩
      subst hv' he'
      refine ⟨by omega, by omega, by omega, ?_⟩
      calc value.val < 2 ^ (8 * length.val - 2) := hvalue
        _ ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)

attribute [step] read_varint_spec

/-! ## The ACK frame's ranges: the work bound -/

theorem below_mono (s : PacketSpace) {x y : Nat} (h : x ≤ y) : below s x ≤ below s y := by
  unfold below; omega

theorem SameShape.below {r s : PacketSpace} (h : SameShape r s) (x : Nat) :
    QuicShapeProofs.below r x = QuicShapeProofs.below s x := by
  obtain ⟨h1, _, h3, _⟩ := h
  unfold QuicShapeProofs.below
  rw [h1, h3]

/-- RFC 9000 section 19.3.1 and section 21.9: after the first range, the
ranges an ACK frame lists lie below `low`, each below the previous one, so
however many there are they visit at most the tracked numbers below `low`
in all; each costs at least two octets of the frame, so their count is at
most half the octets left. An underflow or a short frame stops the walk. -/
theorem read_ranges_loop_spec (s : PacketSpace) (hr : Ring s) (payload : Slice U8)
    (b : Bool) (sb ac lo vi rg low : U64) (start : Usize) (remaining : U64)
    (hat : start.val ≤ payload.length)
    (hv : vi.val + below s low.val + 128 ≤ U64.max)
    (ha : ac.val + below s low.val + 128 ≤ U64.max)
    (hrg : rg.val + (payload.length - start.val) ≤ U64.max) :
    s.read_ranges_loop payload b sb ac lo vi rg low start remaining ⦃ r =>
      SameShape r.2.1 s ∧ r.2.2.1 = b ∧ r.2.2.2.1 = sb ∧ r.2.2.2.2.2.1 = lo ∧
      r.2.2.2.2.2.2.1.val ≤ vi.val + below s low.val ∧
      r.2.2.2.2.1.val ≤ ac.val + below s low.val ∧
      r.2.2.2.2.2.2.2.val ≤ rg.val + (payload.length - start.val) / 2 ∧
      (∀ e, r.1 = .Ok e → start.val ≤ e.val ∧ e.val ≤ payload.length) ⦄ := by
  generalize hk : remaining.val = k
  induction k using Nat.strong_induction_on generalizing s ac vi rg low start remaining with
  | _ k ih =>
    unfold PacketSpace.read_ranges_loop
    split
    · rename_i hpos
      step as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega, ?_⟩
        intro e he; cases he
      | some v =>
        obtain ⟨gap, afterGap⟩ := v
        obtain ⟨hg1, hg2, _, hg4⟩ := ho gap afterGap rfl
        simp only []
        step as ⟨o1, ho1⟩
        cases o1 with
        | none =>
          simp only [WP.spec_ok]
          refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega, ?_⟩
          intro e he; cases he
        | some v1 =>
          obtain ⟨length, afterLength⟩ := v1
          obtain ⟨hl1, hl2, _, hl4⟩ := ho1 length afterLength rfl
          simp only []
          step as ⟨i5, hi5⟩
          split
          · simp only [WP.spec_ok]
            refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega, ?_⟩
            intro e he; cases he
          · rename_i hgap
            have hgap' : gap.val + 2 ≤ low.val := by scalar_tac
            step as ⟨i6, hi6⟩
            step as ⟨top, htop⟩
            split
            · simp only [WP.spec_ok]
              refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega, ?_⟩
              intro e he; cases he
            · rename_i hlen
              have hlen' : length.val ≤ top.val := by scalar_tac
              step as ⟨low1, hlow1⟩
              have hb1 : below s low1.val ≤ below s (top.val + 1) := below_mono s (by omega)
              have hb2 : below s (top.val + 1) ≤ below s low.val := below_mono s (by omega)
              step with mark_range_spec s hr low1 top ⟨b, sb, ac, lo, vi, rg⟩ (by simp; omega)
                (by simp; omega) as ⟨s1, sum1, hshape, hwalk⟩
              obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hwalk
              simp only at w1 w2 w3 w4 w5 w6
              have w6v : sum1.ranges.val = rg.val := by rw [w6]
              step as ⟨i7, hi7⟩
              step as ⟨rem1, hrem1⟩
              have hring1 : Ring s1 := hshape.ring hr
              have hbs := hshape.below
              have hrec := ih rem1.val (by omega) s1 hring1 sum1.acked sum1.visited i7 low1
                afterLength rem1 (by omega) (by rw [hbs]; omega) (by rw [hbs]; omega)
                (by omega) rfl
              rw [w3, w4, w5]
              apply WP.spec_mono hrec
              intro r ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩
              rw [hbs] at x5 x6
              refine ⟨x1.trans hshape, x2, x3, x4, by omega, by omega, by omega, ?_⟩
              intro e he
              have := x8 e he
              omega
    · simp only [WP.spec_ok]
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega, ?_⟩
      intro e he
      simp only [core.result.Result.Ok.injEq] at he
      subst he
      omega

attribute [step] read_ranges_loop_spec

/-- RFC 9000 sections 19.3.1 and 21.9: the ranges of one ACK frame, whatever
the frame says, visit at most the tracked packets at or below its largest
acknowledged number (so at most `SENT_SLOTS` rows), and count at most one
range plus one per two octets of the frame left. The ring keeps its shape. -/
theorem read_ranges_spec (s : PacketSpace) (hr : Ring s) (payload : Slice U8) (start : Usize)
    (low high count : U64) (summary : Summary)
    (hat : start.val ≤ payload.length) (order : low.val ≤ high.val + 1)
    (hv : summary.visited.val + 256 ≤ U64.max) (ha : summary.acked.val + 256 ≤ U64.max)
    (hrg : summary.ranges.val + 1 + (payload.length - start.val) ≤ U64.max) :
    s.read_ranges payload start low high count summary ⦃ r =>
      SameShape r.2.1 s ∧
      r.2.2.visited.val ≤ summary.visited.val + below s (high.val + 1) ∧
      r.2.2.acked.val ≤ summary.acked.val + below s (high.val + 1) ∧
      r.2.2.ranges.val ≤ summary.ranges.val + 1 + (payload.length - start.val) / 2 ∧
      r.2.2.eliciting = summary.eliciting ∧ r.2.2.stream_bytes = summary.stream_bytes ∧
      r.2.2.lost = summary.lost ⦄ := by
  have hlen := below_le s low.val
  have hlen2 := below_le s (high.val + 1)
  have hmono := below_mono s order
  have h128 : s.len.val ≤ 128 := hr.1
  unfold PacketSpace.read_ranges
  step with mark_range_spec s hr low high summary (by omega) (by omega)
    as ⟨s1, sum1, hshape, hwalk⟩
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hwalk
  have w6v : sum1.ranges.val = summary.ranges.val := by rw [w6]
  step as ⟨i, hi⟩
  have hbs := hshape.below
  step with read_ranges_loop_spec s1 (hshape.ring hr) payload sum1.eliciting sum1.stream_bytes
    sum1.acked sum1.lost sum1.visited i low start count hat (by rw [hbs]; omega)
    (by rw [hbs]; omega) (by omega) as ⟨res, sp, b1, sb1, ac1, lo1, vi1, rg1, y1, y2, y3, y4, y5, y6, y7, y8⟩
  rw [hbs] at y5 y6
  refine ⟨y1.trans hshape, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> simp_all

/-! ## Stream flow control -/

/-- RFC 9000 section 4.1: a stream row whose received data is within its
advertised limit, in a connection whose received total is within the
advertised MAX_DATA. -/
def FlowOk (st : Streams) (row : Nat) : Prop :=
  st.data_received.val ≤ st.max_data_local.val ∧
    st.recv_high.val[row]!.val ≤ st.recv_max.val[row]!.val

theorem final_size_ok_spec (st : Streams) (row : Usize) (e : U64) (fin : Bool)
    (hrow : row.val < 16) : st.final_size_ok row e fin ⦃ _ => True ⦄ := by
  unfold Streams.final_size_ok
  step*

/-- RFC 9000 sections 4.1 and 4.5: receiving stream data never takes a
stream past its advertised MAX_STREAM_DATA nor the connection past its
advertised MAX_DATA; a refusal changes nothing. -/
theorem receive_at_spec (st : Streams) (row : Usize) (offset length : U64) (fin : Bool)
    (hrow : row.val < 16) (hend : offset.val + length.val < 2 ^ 62)
    (ok_ : FlowOk st row.val) :
    st.receive_at row offset length fin ⦃ r =>
      FlowOk r.2 row.val ∧ r.2.recv_max = st.recv_max ∧
      r.2.max_data_local = st.max_data_local ∧
      (∀ e, r.1 = .Err e → r.2 = st) ∧
      (∀ fresh, r.1 = .Ok fresh →
        r.2.data_received.val = st.data_received.val + fresh.val) ⦄ := by
  obtain ⟨hd, hh⟩ := ok_
  unfold Streams.receive_at
  step as ⟨e, he⟩
  step as ⟨m, hm⟩
  split
  · simp_all [FlowOk]
  · rename_i hle
    step with final_size_ok_spec st row e fin hrow as ⟨b⟩
    split
    · step as ⟨high, hhigh⟩
      by_cases hgt : e > high
      · simp only [hgt, ↓reduceIte]
        step*
        all_goals simp_all [FlowOk]
        all_goals omega
      · simp only [hgt, ↓reduceIte, bind_ok]
        step*
        all_goals simp_all [FlowOk]
    · simp_all [FlowOk]

end QuicShapeProofs
