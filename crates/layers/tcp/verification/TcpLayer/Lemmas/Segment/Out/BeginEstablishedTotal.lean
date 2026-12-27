import CodecMeaning.Copy
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Ring.RunAt
import TcpLayer.Effect.Output.SendableCounted
import TcpLayer.Effect.Output.CopyText
import TcpLayer.Effect.Output.Outgoing
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The counted planner keeps the ordinary byte bound and caps text at the
previous send maximum when the initial segment count is exhausted outside Fast. -/
theorem sendable_counted_bounds (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    ∃ t, output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok t ∧ v.val ≤ t.val ∧
      (c.incarnation.congestion.recovery ≠ .Fast → c.incarnation.send.una.val = c.incarnation.send.iss.val + 1 →
        (if c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
            c.incarnation.congestion.recovery ≠ .Timeout
          then 1 else TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val) ≤
            c.incarnation.send_cold.iw_sent.val →
        v.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) := by
  match (TcpEffect.sendable_counted_effect iR iM eR eM c unsent mss v).mp h with
  | .capped (text := t) (text_ok := ht) (rem_ok := hroom) (min_ok := hmin) .. =>
    have hv := TcpEffect.min64_val hmin
    obtain ⟨actual, actualRun, roomVal⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.next)
    rw [hroom] at actualRun
    obtain rfl := ok_inj actualRun
    exact ⟨t, ht, by omega, fun _ _ _ => by omega⟩
  | .uncapped (text := t) (segments := limit) (iss1 := edge)
      (text_ok := ht) (seg_ok := hlimit) (iss1_ok := hedge) (no_cap := uncapped) =>
    have edgeVal := add_ok _ _ _ hedge
    have singleIff : TcpEffect.sendableSingleIwSeg c = true ↔
        c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
        c.incarnation.congestion.recovery ≠ .Timeout := by
      unfold TcpEffect.sendableSingleIwSeg
      cases c.incarnation.congestion.recovery <;> simp [UScalar.le_equiv]
    have limitVal : limit.val =
        if c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
            c.incarnation.congestion.recovery ≠ .Timeout
        then 1 else TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val := by
      by_cases hs : TcpEffect.sendableSingleIwSeg c = true
      · simp only [hs, ↓reduceIte] at hlimit
        obtain rfl := ok_inj hlimit
        rw [ite_eq_left (singleIff.mp hs)]
        rfl
      · simp only [hs, ↓reduceIte] at hlimit
        rw [ite_eq_right (fun hcond => hs (singleIff.mpr hcond))]
        exact initial_window_segments_val _ _ hlimit
    refine ⟨t, ht, Nat.le_refl _, fun outside edgeEq exhausted => ?_⟩
    have sameEdge : c.incarnation.send.una = edge := UScalar.eq_of_val_eq (by
      rw [edgeVal]; exact edgeEq)
    have nativeCount : c.incarnation.send_cold.iw_sent >= limit := by
      change limit.val ≤ c.incarnation.send_cold.iw_sent.val
      rw [limitVal]; exact exhausted
    have hcapTrue : TcpEffect.sendableIwCapGuard c edge limit = true := by
      unfold TcpEffect.sendableIwCapGuard
      cases hrec : c.incarnation.congestion.recovery with
      | Fast => exact (outside hrec).elim
      | None => simp [sameEdge, nativeCount]
      | Timeout => simp [sameEdge, nativeCount]
    rw [hcapTrue] at uncapped
    cases uncapped

/-- The text `sendable_counted` allows is at most the ordinary byte planner's text. -/
theorem sendable_counted_le (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    ∃ t, output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok t ∧ v.val ≤ t.val := by
  obtain ⟨t, run, bound, _⟩ := sendable_counted_bounds iR iM eR eM c unsent mss v h
  exact ⟨t, run, bound⟩

#print axioms sendable_counted_bounds
/-- The text `sendable_counted` allows: as `sendable_unsent_val`. -/
theorem sendable_counted_val (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val) := by
  obtain ⟨t, ht, hle⟩ := sendable_counted_le iR iM eR eM c unsent mss v h
  rcases sendable_unsent_val iR iM eR eM c unsent mss t ht with h0 | ⟨h1, h2⟩
  · left; omega
  · by_cases hv0 : v.val = 0
    · exact Or.inl hv0
    · exact Or.inr ⟨by omega, by omega⟩

/-- The text the `COLD_TX` planner asks for, counted or not, is at most what is unsent. -/
theorem sendable_pick_le (c : conn.Conn B E) (counted : Bool) (unsent mss v : U64)
    (h : (if counted then output.Conn.sendable_counted iR iM eR eM c unsent mss
      else output.Conn.sendable_unsent iR iM eR eM c unsent mss) = ok v) : v.val ≤ unsent.val := by
  split at h
  · obtain ⟨t, run, le⟩ := sendable_counted_le iR iM eR eM c unsent mss v h
    exact le.trans (sendable_unsent_bounds iR iM eR eM c unsent mss t run).2
  · exact (sendable_unsent_bounds iR iM eR eM c unsent mss v h).2

/-- The text the `COLD_TX` planner asks for, counted or not: as
`sendable_unsent_val`. -/
theorem sendable_pick_val (c : conn.Conn B E) (counted : Bool) (unsent mss v : U64)
    (h : (if counted then output.Conn.sendable_counted iR iM eR eM c unsent mss
      else output.Conn.sendable_unsent iR iM eR eM c unsent mss) = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val) := by
  split at h
  · exact sendable_counted_val iR iM eR eM c unsent mss v h
  · exact sendable_unsent_val iR iM eR eM c unsent mss v h

theorem run_at_facts (r : ring.Ring B) (offset count : Usize) (a b : Slice U8)
    (h : ring.Ring.run_at iR iM r offset count = ok (a, b)) :
    ∃ st, iR.as_ref r.storage = ok st ∧ a.length + b.length = count.val ∧
      a.val ++ b.val = ((st.val ++ st.val).drop
        (if r.start.val + offset.val < st.length then r.start.val + offset.val
          else r.start.val + offset.val - st.length)).take count.val := by
  cases (TcpEffect.run_at_effect iR iM r offset count _).mp h with
  | @empty st hst h0 =>
    refine ⟨st, hst, ?_⟩
    have hc0 : count.val = 0 := by rw [h0]; rfl
    simp [hc0, TcpEffect.emptyRun, Array.to_slice, Std.Array.empty]
  | @whole st i at' e s1 hst hn0 hi hat he hle hs1 =>
    refine ⟨st, hst, ?_⟩
    have hsl : st.length = st.val.length := rfl
    have hiv := add_ok _ _ _ hi
    have hatv : at'.val = (if i.val < st.length then i.val else i.val - st.length) := by
      cases (TcpEffect.wrap_effect _ _ _).mp hat with
      | inside hlt =>
        have : i.val < st.length := by simpa using hlt
        simp only [this, ↓reduceIte]
      | past hlt hsub =>
        have : ¬ i.val < st.length := by simpa using hlt
        simp only [this, ↓reduceIte]; rw [(sub_ok _ _ _ hsub).2]; simp
    have hc0 : count.val ≠ 0 := by
      intro e; apply hn0; apply UScalar.eq_of_val_eq; rw [e]; rfl
    have hev := add_ok _ _ _ he
    rw [← hiv, ← hatv]
    have hle' : e.val ≤ st.length := by simpa using hle
    have hatl : at'.val ≤ st.length := by omega
    obtain ⟨hs1l, -, -⟩ := TcpLayerArrive.index_range_len _ _ _ _ hs1
    have hs1v : a.val = (st.val.drop at'.val).take count.val := by
      have h' := hs1
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
      split at h'
      · rw [← ok_inj h']; simp [List.slice, hev]
      · simp at h'
    refine ⟨by simp [TcpEffect.emptyRun, Array.to_slice, Std.Array.empty, Slice.length] at hs1l ⊢; omega, ?_⟩
    rw [ringRead_split _ _ _ hatl (by omega)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    simp [TcpEffect.emptyRun, Array.to_slice, Std.Array.empty, hs1v]
  | @split st i at' e i1 s1 s2 hst hn0 hi hat he hle hs1 hi1 hs2 =>
    refine ⟨st, hst, ?_⟩
    have hsl : st.length = st.val.length := rfl
    have hiv := add_ok _ _ _ hi
    have hatv : at'.val = (if i.val < st.length then i.val else i.val - st.length) := by
      cases (TcpEffect.wrap_effect _ _ _).mp hat with
      | inside hlt =>
        have : i.val < st.length := by simpa using hlt
        simp only [this, ↓reduceIte]
      | past hlt hsub =>
        have : ¬ i.val < st.length := by simpa using hlt
        simp only [this, ↓reduceIte]; rw [(sub_ok _ _ _ hsub).2]; simp
    have hc0 : count.val ≠ 0 := by
      intro e; apply hn0; apply UScalar.eq_of_val_eq; rw [e]; rfl
    have hev := add_ok _ _ _ he
    rw [← hiv, ← hatv]
    have hle' : ¬ e.val ≤ st.length := by simpa using hle
    have hatl : at'.val ≤ st.length := by
      have h' := hs1
      simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h'
      split at h'
      · rename_i hc; simpa using hc
      · simp at h'
    obtain ⟨s1', hs1', hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := at' } st
        (by show at'.val ≤ st.length; omega))
    rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs1'] at hs1
    have e1 := ok_inj hs1
    subst e1
    obtain ⟨-, hi1v⟩ := sub_ok _ _ _ hi1
    simp only [Slice.len_val] at hi1v
    have h' := hs2
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
      core.slice.index.SliceIndexRangeToUsizeSlice.index] at h'
    split at h'
    · rename_i hcap2
      have hcap2' : i1.val ≤ st.length := by simpa using hcap2
      obtain ⟨s2', hs2', hs2v, hs2l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i1 } st hcap2')
      rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs2'] at hs2
      have e2 := ok_inj hs2
      subst e2
      simp only at hs1v hs1l hs2v hs2l
      refine ⟨by rw [hs1l, hs2l]; omega, ?_⟩
      rw [ringRead_split _ _ _ hatl (by omega)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hs1v, hs2v]
      simp [List.slice, hev]
      rw [hi1v, hev, hsl]
    · simp at h'

theorem copy_text_facts (c : conn.Conn B E) (sum : fictionet_codec.checksum.Internet) (offset : Usize)
    (out : Slice U8) (sum' : fictionet_codec.checksum.Internet) (out' : Slice U8)
    (hsz : out.length + 8 ≤ Usize.max)
    (h : output.Conn.copy_text iR iM eR eM c sum offset out = ok (sum', out')) :
    ∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
      out'.val = ((st.val ++ st.val).drop
        (if c.send_buffer.start.val + offset.val < st.length then c.send_buffer.start.val + offset.val
          else c.send_buffer.start.val + offset.val - st.length)).take out.length ∧
      out'.val.length = out.length ∧
      sum' = out'.val.foldl CodecMeaning.ibyte sum := by
  generalize hres : (sum', out') = res at h
  match (TcpEffect.copy_text_effect iR iM eR eM c sum offset out res).mp h with
  | .single (first := first) (second := second) (s := sm) (s1 := s1) (sum1 := sum1) (back1 := back)
      (run_at := hra) (slice1 := hsm) (copy1 := hc1) (empty := hb) .. =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
    obtain ⟨st, hst, hlen, hval⟩ := run_at_facts iR iM _ _ _ _ _ hra
    refine ⟨st, hst, ?_⟩
    simp only [Slice.len_val] at hlen hval
    have hol : out.length = out.val.length := rfl
    have hfl : first.length = first.val.length := rfl
    have hsl : second.length = second.val.length := rfl
    obtain ⟨⟨sm', back'⟩, hsm', hsmv, hsml, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := Slice.len first } out
        (by simp only [Slice.len_val]; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hsm'] at hsm
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsm); subst e1 e2
    simp only [Slice.len_val] at hsmv hsml hback
    obtain ⟨r1, hr1, hcopied1⟩ := ok_of_spec (CodecMeaning.copy_spec sum first sm' (by
      rw [← hfl]; exact hsml.symm) (by simp only [Slice.length] at hsz; omega))
    have hsum1 := hcopied1.sum
    have hs1v := hcopied1.copied
    rw [hc1] at hr1; have e3 := ok_inj hr1; subst e3
    simp only at hsum1 hs1v
    have hbv : decide (second.length = 0) = true := by
      unfold core.slice.Slice.is_empty at hb; exact ok_inj hb
    have h0 : second.val.length = 0 := by simpa [hsl] using hbv
    have hback' : ∀ s', (back' s').val = out.val.setSlice! 0 s'.val := hback
    have hfo : first.val.length = out.val.length := by omega
    have hsec : second.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [hsec, List.append_nil] at hval
    have hv : (back' s1).val = first.val := by
      rw [hback', hs1v, setSlice_eq' _ _ (by omega)]
    exact ⟨by rw [hv, ← hval], by rw [hv, hfo], by rw [hsum1, hv]⟩
  | .wrapped (first := first) (second := second) (s := sm) (s1 := s1) (s2 := sm2) (s3 := s3)
      (sum1 := sum1) (sum2 := sum2) (back1 := back) (back2 := back2)
      (run_at := hra) (slice1 := hsm) (copy1 := hc1) (slice2 := hsm2) (copy2 := hc2) .. =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
    obtain ⟨st, hst, hlen, hval⟩ := run_at_facts iR iM _ _ _ _ _ hra
    refine ⟨st, hst, ?_⟩
    simp only [Slice.len_val] at hlen hval
    have hol : out.length = out.val.length := rfl
    have hfl : first.length = first.val.length := rfl
    have hsl : second.length = second.val.length := rfl
    obtain ⟨⟨sm', back'⟩, hsm', hsmv, hsml, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := Slice.len first } out
        (by simp only [Slice.len_val]; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hsm'] at hsm
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsm); subst e1 e2
    simp only [Slice.len_val] at hsmv hsml hback
    obtain ⟨r1, hr1, hcopied1⟩ := ok_of_spec (CodecMeaning.copy_spec sum first sm' (by
      rw [← hfl]; exact hsml.symm) (by simp only [Slice.length] at hsz; omega))
    have hsum1 := hcopied1.sum
    have hs1v := hcopied1.copied
    rw [hc1] at hr1; have e3 := ok_inj hr1; subst e3
    simp only at hsum1 hs1v
    have hback' : ∀ s', (back' s').val = out.val.setSlice! 0 s'.val := hback
    have hout1 : (back' s1).val = first.val ++ out.val.drop first.val.length := by
      rw [hback', hs1v]
      unfold List.setSlice!
      simp only [List.take_zero, List.nil_append, Nat.zero_add]
      rw [List.take_of_length_le (by omega), show min first.val.length (out.val.length - 0) =
        first.val.length by omega]
    obtain ⟨⟨sm2', back2'⟩, hsm2', hsm2v, hsm2l, hback2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := Slice.len first } (back' s1) (by simp only [Slice.len_val, Slice.length]; rw [hout1]; simp))
    rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hsm2'] at hsm2
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsm2); subst e1 e2
    simp only [Slice.len_val] at hsm2v hsm2l hback2
    obtain ⟨r2, hr2, hcopied2⟩ := ok_of_spec (CodecMeaning.copy_spec sum1 second sm2' (by
      have : sm2'.val.length = sm2'.length := rfl
      rw [← hsl, this, hsm2l]; simp only [Slice.length]; rw [hout1]; simp; omega)
      (by simp only [Slice.length] at hsz; omega))
    have hsum2 := hcopied2.sum
    have hs3v := hcopied2.copied
    rw [hc2] at hr2; have e3 := ok_inj hr2; subst e3
    simp only at hsum2 hs3v
    have hback2' : ∀ s', (back2' s').val = (back' s1).val.setSlice! first.val.length s'.val := hback2
    have hv : (back2' s3).val = first.val ++ second.val := by
      rw [hback2', hs3v, hout1, CodecMeaning.setSlice_eq _ _ _ (by simp; omega),
        List.take_left' rfl, List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
    refine ⟨by rw [hv, ← hval], by rw [hv, List.length_append]; omega, ?_⟩
    rw [hsum2, hsum1, hv, List.foldl_append]

theorem outgoing_facts (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.sequence.val = pl.seq.val % 4294967296 ∧
      (∀ k, k = 0 ∨ k = 1 ∨ k = 4 → o.flags.val.testBit k = pl.flags.val.testBit k) ∧
      (pl.flags.val.testBit 4 = true → o.acknowledgment.val = c.incarnation.recv.next.val % 4294967296) := by
  have hbits := fun k hk => outgoing_bit iR iM eR eM c pl win o k hk h
  have hrun := (TcpEffect.outgoing_effect iR iM eR eM c pl win o).mp h
  clear h
  cases hrun with
  | mk hack _ hsq _ =>
    refine ⟨wire_val _ _ hsq, hbits, fun hb => ?_⟩
    cases hack with
    | ack _ ha1 => exact wire_val _ _ ha1
    | no_ack hno =>
      have h0 : (pl.flags &&& arrive.ACK) ≠ 0#u8 := by
        intro e
        have := congrArg UScalar.val e
        rw [UScalar.val_and] at this
        have h16 : (arrive.ACK : U8).val = 2 ^ 4 := arrive.ACK_val
        rw [h16, Nat.and_two_pow, hb] at this
        simp at this
      exact absurd (bne_iff_ne.mpr h0) (by rw [hno]; decide)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

theorem est_ts_bytes (hl : List U8) (o : fictionet_proto_tcp.segment.Outgoing) (val echo : U32)
    (hopt : o.options = estSummary (some (val, echo))) (hlen : hl.length = 32)
    (w1 w2 : Nat)
    (hw1 : w1 = 2058 * 281474976710656 + val.val * 65536 + echo.val / 65536)
    (hw2 : w2 = echo.val % 65536 * 65536) :
    TcpSegmentRfc.wr (TcpSegmentRfc.wr (TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.fixedHeader o 32)) 20 (Wire.beBytes 8 w1))
      28 (Wire.beBytes 4 w2) = TcpSegmentRfc.hdrR o [] 32 := by
  have hval_lt : val.val < 4294967296 := by scalar_tac
  have hecho_lt : echo.val < 4294967296 := by scalar_tac
  have hbe_ts1 : Wire.beBytes 8 w1 =
      [8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536) := by
    have e1 : w1 = (2058 * 256 ^ 4 + val.val) * 256 ^ 2 + echo.val / 65536 := by rw [hw1]; omega
    rw [e1]
    conv_lhs =>
      rw [show (8 : Nat) = 6 + 2 from rfl, TcpSegmentRfc.be_split 6 2 _ _ (by omega),
        show (6 : Nat) = 2 + 4 from rfl, TcpSegmentRfc.be_split 2 4 _ _ (by omega), be2_2058]
  have hbe_ts2 : Wire.beBytes 4 w2 = Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8] := by
    have e1 : w2 = echo.val % 65536 * 256 ^ 2 + 0 := by rw [hw2]; omega
    rw [e1, show (4 : Nat) = 2 + 2 from rfl, TcpSegmentRfc.be_split 2 2 _ _ (by decide), be2_0]
  have hbe_echo : Wire.beBytes 2 (echo.val / 65536) ++ Wire.beBytes 2 (echo.val % 65536) =
      Wire.beBytes 4 echo.val := by
    have e1 : echo.val = echo.val / 65536 * 256 ^ 2 + echo.val % 65536 := by omega
    conv_rhs => rw [e1, show (4 : Nat) = 2 + 2 from rfl]
    exact (TcpSegmentRfc.be_split 2 2 _ _ (by omega)).symm
  rw [hbe_ts1, hbe_ts2]
  have hp1 := TcpSegmentRfc.wr_wr hl 0 (TcpSegmentRfc.fixedHeader o 32)
    ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))
    (by simp [Wire.beBytes]; omega)
  have hp1' : TcpSegmentRfc.wr (TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.fixedHeader o 32)) 20
      ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536)) =
      TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.fixedHeader o 32 ++
        ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))) := by
    simpa [TcpSegmentRfc.fixedHeader_length] using hp1
  rw [hp1']
  have hp2 := TcpSegmentRfc.wr_wr hl 0
    (TcpSegmentRfc.fixedHeader o 32 ++ ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536)))
    (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8])
    (by simp [Wire.beBytes]; omega)
  have hp2' : TcpSegmentRfc.wr
      (TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.fixedHeader o 32 ++
        ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))))
      28 (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8]) =
      TcpSegmentRfc.wr hl 0
        ((TcpSegmentRfc.fixedHeader o 32 ++ ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))) ++
          (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8])) := by
    simpa [Wire.beBytes] using hp2
  rw [hp2']
  simp only [TcpSegmentRfc.wr, List.take_zero, List.nil_append, Nat.zero_add]
  have hl32 : ((TcpSegmentRfc.fixedHeader o 32 ++ ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))) ++
      (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8])).length = 32 := by simp [Wire.beBytes]
  rw [hl32, List.drop_of_length_le (by omega), List.append_nil]
  simp only [TcpSegmentRfc.hdrR, hopt, estSummary_optBytesR_some, List.append_nil,
    List.length_append, List.length_cons, List.length_nil]
  have hbe4l : ∀ n, (Wire.beBytes 4 n).length = 4 := fun _ => by simp [Wire.beBytes]
  simp only [hbe4l, List.append_assoc, ← hbe_echo]
  rfl

/-- The compact header constructor succeeds at the cached path limit with
the exact header slice used by the native writer. -/
theorem begin_established_total
    (base : U64) (maximum : Usize) (src dst : U16) (position ack : U32)
    (flags : U8) (window : U16) (timestamps : Option (U32 × U32))
    (header : Slice U8) (payload : Usize)
    (baseBound : base.val < 137438953472)
    (maximumBound : maximum.val ≤ 65535)
    (headerSize : header.length = if timestamps.isSome then 32 else 20)
    (packetSize : header.length + payload.val ≤ maximum.val) :
    ∃ sum written,
      fictionet_proto_tcp.segment.begin_established base maximum src dst position ack flags window
        timestamps header payload = ok (some sum, written) ∧ written.length = header.length := by
  let expected : Usize := if timestamps.isSome then 32#usize else 20#usize
  have expectedSize : expected.val = header.length := by
    cases timestamps <;> simp [expected, headerSize]
  have expectedBounds : 20 ≤ expected.val ∧ expected.val ≤ 32 := by
    cases timestamps <;> simp [expected]
  have expectedFits : expected ≤ maximum := by
    change expected.val ≤ maximum.val
    omega
  have lengthEq : Slice.len header = expected := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, expectedSize]
  have guard : (if core.option.Option.is_some timestamps then ok 32#usize else ok 20#usize) = ok expected := by
    cases timestamps <;> rfl
  unfold fictionet_proto_tcp.segment.begin_established
  dsimp only
  rw [guard, bind_ok, lengthEq]
  have notSmall : ¬ maximum < expected := Nat.not_lt_of_ge expectedFits
  simp only [bne_self_eq_false, notSmall, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨remaining, subtract, remainingValue, _⟩ := ok_of_spec (UScalar.sub_spec
    (x := maximum) (y := expected) (show expected.val ≤ maximum.val from expectedFits))
  rw [subtract, bind_ok]
  have room : ¬ remaining < payload := by
    change ¬ remaining.val < payload.val
    omega
  simp only [room, ↓reduceIte, lift, bind_ok]
  have add64 (left right : U64) (fits : left.val + right.val < 18446744073709551616) :
      ∃ value, left + right = ok value ∧ value.val = left.val + right.val := by
    refine ok_of_spec (UScalar.add_spec (x := left) (y := right) ?_)
    have maxValue : UScalar.max .U64 = 18446744073709551615 := by
      rw [UScalar.max_def]
      simp [UScalarTy.numBits]
    rw [maxValue]
    omega
  have shift64 (value : U64) (byBits : I32) (bits : Nat)
      (amount : byBits.val = bits) (small : bits < 64) :
      ∃ shifted, value <<< byBits = ok shifted ∧ shifted.val ≤ value.val * 2 ^ bits := by
    obtain ⟨shifted, run, _, _⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec value byBits (UScalar.size .U64)
        (by omega) (by simp [UScalarTy.numBits]; omega) rfl)
    refine ⟨shifted, run, ?_⟩
    rw [shl64_ok value byBits bits amount small shifted run]
    exact Nat.mod_le _ _
  have write64 (buf : Slice U8) (at_ : Usize) (value : U64) (fits : at_.val + 8 ≤ buf.length) :
      ∃ written, fictionet_proto_tcp.segment.put64 buf at_ value = ok written ∧
        written.length = buf.length := by
    obtain ⟨written, run, contents⟩ := ok_of_spec (TcpSegmentRfc.put64_spec buf at_ value fits)
    refine ⟨written, run, ?_⟩
    change written.val.length = buf.val.length
    rw [contents]
    exact TcpSegmentRfc.wr_length _ _ _ (by simpa [Wire.beBytes] using fits)
  have write32 (buf : Slice U8) (at_ : Usize) (value : U32) (fits : at_.val + 4 ≤ buf.length) :
      ∃ written, fictionet_proto_tcp.segment.put32 buf at_ value = ok written ∧
        written.length = buf.length := by
    obtain ⟨written, run, contents⟩ := ok_of_spec (TcpSegmentRfc.put32_spec buf at_ value fits)
    refine ⟨written, run, ?_⟩
    change written.val.length = buf.val.length
    rw [contents]
    exact TcpSegmentRfc.wr_length _ _ _ (by simpa [Wire.beBytes] using fits)
  let source := core.convert.num.FromU64U16.from src
  let destination := core.convert.num.FromU64U16.from dst
  let seqValue := core.convert.num.FromU64U32.from position
  let ackValue := core.convert.num.FromU64U32.from ack
  let flagValue := core.convert.num.FromU64U8.from flags
  let windowValue := core.convert.num.FromU64U16.from window
  have sourceBound : source.val < 65536 := by
    change (core.convert.num.FromU64U16.from src).val < _
    rw [core.convert.num.FromU64U16.from_val_eq]
    simpa using src.hBounds
  have destinationBound : destination.val < 65536 := by
    change (core.convert.num.FromU64U16.from dst).val < _
    rw [core.convert.num.FromU64U16.from_val_eq]
    simpa using dst.hBounds
  have seqBound : seqValue.val < 4294967296 := by
    change (core.convert.num.FromU64U32.from position).val < _
    rw [core.convert.num.FromU64U32.from_val_eq]
    simpa using position.hBounds
  have ackBound : ackValue.val < 4294967296 := by
    change (core.convert.num.FromU64U32.from ack).val < _
    rw [core.convert.num.FromU64U32.from_val_eq]
    simpa using ack.hBounds
  have flagBound : flagValue.val < 256 := by
    change (core.convert.num.FromU64U8.from flags).val < _
    rw [core.convert.num.FromU64U8.from_val_eq]
    simpa using flags.hBounds
  have windowBound : windowValue.val < 65536 := by
    change (core.convert.num.FromU64U16.from window).val < _
    rw [core.convert.num.FromU64U16.from_val_eq]
    simpa using window.hBounds
  obtain ⟨sourcePart, sourceShift, sourcePartBound⟩ := shift64 source 48#i32 48 rfl (by decide)
  obtain ⟨destPart, destShift, destPartBound⟩ := shift64 destination 32#i32 32 rfl (by decide)
  norm_num at sourcePartBound destPartBound
  obtain ⟨ports, portsRun, portsValue⟩ := add64 sourcePart destPart (by omega)
  obtain ⟨firstWord, firstWordRun, _⟩ := add64 ports seqValue (by omega)
  obtain ⟨firstHeader, firstWrite, firstLen⟩ := write64 header 0#usize firstWord (by
    change 8 ≤ header.length
    omega)
  obtain ⟨ackPart, ackShift, ackPartBound⟩ := shift64 ackValue 32#i32 32 rfl (by decide)
  obtain ⟨words, divide, wordsValue⟩ := UScalar.div_spec (y := 4#usize) expected (by decide)
  change words.val = expected.val / 4 at wordsValue
  let words64 := UScalar.cast .U64 words
  have wordsBound : words64.val ≤ 8 := by
    change (UScalar.cast .U64 words).val ≤ 8
    rw [cast_usize_u64]
    omega
  obtain ⟨headerPart, headerShift, headerPartBound⟩ := shift64 words64 28#i32 28 rfl (by decide)
  obtain ⟨flagPart, flagShift, flagPartBound⟩ := shift64 flagValue 16#i32 16 rfl (by decide)
  norm_num at ackPartBound headerPartBound flagPartBound
  obtain ⟨ackAndHeader, ackHeaderRun, ackHeaderValue⟩ := add64 ackPart headerPart (by omega)
  obtain ⟨withFlags, flagsRun, flagsValue⟩ := add64 ackAndHeader flagPart (by omega)
  obtain ⟨secondWord, secondWordRun, _⟩ := add64 withFlags windowValue (by omega)
  obtain ⟨secondHeader, secondWrite, secondLen⟩ := write64 firstHeader 8#usize secondWord (by
    change 16 ≤ firstHeader.length
    omega)
  obtain ⟨fixedHeader, fixedWrite, fixedLen⟩ := write32 secondHeader 16#usize 0#u32 (by
    change 20 ≤ secondHeader.length
    omega)
  have maxUsize : 65535 ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with width | width <;>
      simp [UScalar.max, UScalarTy.numBits, width]
  obtain ⟨packetLen, addLength, packetLenValue⟩ := ok_of_spec
    (UScalar.add_spec (x := expected) (y := payload) (by omega))
  let packetLen64 := UScalar.cast .U64 packetLen
  have packetLenBound : packetLen64.val ≤ 65535 := by
    change (UScalar.cast .U64 packetLen).val ≤ 65535
    rw [cast_usize_u64]
    omega
  obtain ⟨withLength, lengthRun, checksumLength⟩ := add64 base packetLen64 (by omega)
  obtain ⟨withSeq, seqRun, checksumSeq⟩ := add64 withLength seqValue (by omega)
  obtain ⟨withAck, ackRun, checksumAck⟩ := add64 withSeq ackValue (by omega)
  obtain ⟨withOffset, offsetShift, offsetBound⟩ := shift64 words64 12#i32 12 rfl (by decide)
  norm_num at offsetBound
  obtain ⟨flagsOffset, flagsOffsetRun, flagsOffsetValue⟩ := add64 withOffset flagValue (by omega)
  obtain ⟨withFlagsSum, flagsSumRun, flagsSumValue⟩ := add64 withAck flagsOffset (by omega)
  obtain ⟨fixedSum, fixedSumRun, fixedSumValue⟩ := add64 withFlagsSum windowValue (by omega)
  have fixedSumBound : fixedSum.val < 274877906944 := by omega
  dsimp only [source] at sourceShift
  dsimp only [destination] at destShift
  dsimp only [ackValue] at ackShift ackRun
  dsimp only [seqValue] at firstWordRun seqRun
  dsimp only [words64] at headerShift offsetShift
  dsimp only [flagValue] at flagShift flagsOffsetRun
  dsimp only [windowValue] at secondWordRun fixedSumRun
  dsimp only [packetLen64] at lengthRun
  simp only [sourceShift, destShift, portsRun, firstWordRun, firstWrite, ackShift, divide, headerShift,
    flagShift, ackHeaderRun, flagsRun, secondWordRun, secondWrite, fixedWrite, addLength,
    lengthRun, seqRun, ackRun, offsetShift, flagsOffsetRun, flagsSumRun, fixedSumRun, bind_ok]
  cases timestamps with
  | none =>
    obtain ⟨sum, sumRun, _⟩ := ok_of_spec (CodecMeaning.of_total_spec fixedSum)
    refine ⟨sum, fixedHeader, ?_, fixedLen.trans (secondLen.trans firstLen)⟩
    simp only [bind_ok, uncurry_apply_pair, sumRun]
  | some values =>
    obtain ⟨value, echo⟩ := values
    have header32 : header.length = 32 := by simpa using headerSize
    have headValue : fictionet_proto_tcp.segment.TIMESTAMPS_HEAD.val = 2058 := by
      simp [fictionet_proto_tcp.segment.TIMESTAMPS_HEAD_eq]
    obtain ⟨kindPart, kindShift, kindBound⟩ :=
      shift64 fictionet_proto_tcp.segment.TIMESTAMPS_HEAD 48#i32 48 rfl (by decide)
    obtain ⟨valuePart, valueShift, valueBound⟩ :=
      shift64 (core.convert.num.FromU64U32.from value) 16#i32 16 rfl (by decide)
    have value32 : value.val < 4294967296 := by simpa using value.hBounds
    have echo32 : echo.val < 4294967296 := by simpa using echo.hBounds
    rw [headValue] at kindBound
    rw [core.convert.num.FromU64U32.from_val_eq] at valueBound
    norm_num at kindBound valueBound
    obtain ⟨kindAndValue, kindValueRun, kindValueBound⟩ := add64 kindPart valuePart (by omega)
    obtain ⟨echoHigh, echoHighRun, _, _⟩ :=
      ok_of_spec (UScalar.ShiftRight_IScalar_spec echo 16#i32 (by decide) (by decide))
    have echoHighBound : echoHigh.val < 65536 := by
      rw [shr32_ok echo 16#i32 16 rfl (by decide) echoHigh echoHighRun]
      omega
    obtain ⟨optionWord, optionWordRun, _⟩ := add64 kindAndValue
      (core.convert.num.FromU64U32.from echoHigh) (by
        rw [core.convert.num.FromU64U32.from_val_eq]
        omega)
    obtain ⟨withOption, optionWrite, optionLen⟩ := write64 fixedHeader 20#usize optionWord (by
      change 28 ≤ fixedHeader.length
      omega)
    let echoLow := echo &&& 65535#u32
    let remainder : U32 := ⟨echoLow.bv <<< 16⟩
    have echoLowShift : echoLow <<< 16#i32 = ok remainder := rfl
    obtain ⟨withTimestamp, timestampWrite, timestampLen⟩ := write32 withOption 28#usize remainder (by
      change 32 ≤ withOption.length
      omega)
    obtain ⟨kindValueSum, kindValSumRun, kindValSum⟩ := add64 fictionet_proto_tcp.segment.TIMESTAMPS_HEAD
      (core.convert.num.FromU64U32.from value) (by rw [headValue, core.convert.num.FromU64U32.from_val_eq]; omega)
    rw [headValue, core.convert.num.FromU64U32.from_val_eq] at kindValSum
    obtain ⟨timestampSum, timestampSumRun, tsValue⟩ := add64 kindValueSum
      (core.convert.num.FromU64U32.from echo) (by rw [core.convert.num.FromU64U32.from_val_eq]; omega)
    rw [core.convert.num.FromU64U32.from_val_eq] at tsValue
    obtain ⟨total, totalRun, _⟩ := add64 fixedSum timestampSum (by omega)
    obtain ⟨sum, sumRun, _⟩ := ok_of_spec (CodecMeaning.of_total_spec total)
    refine ⟨sum, withTimestamp, ?_, timestampLen.trans (optionLen.trans (fixedLen.trans (secondLen.trans firstLen)))⟩
    dsimp only [echoLow] at echoLowShift
    simp only [kindShift, valueShift, kindValueRun, echoHighRun, optionWordRun, optionWrite,
      echoLowShift, timestampWrite, kindValSumRun, timestampSumRun, totalRun, bind_ok,
      uncurry_apply_pair, sumRun]

#print axioms begin_established_total

end plan
end TcpLayerSegmentOut
