import TcpLayerArrive
import CodecMeaning.Copy

/-! # The segment a pull writes, against rfc/tcp

`segment_out_rfc`: the octets `Conn::write` writes for the segment
`Conn::plan` chooses and `Conn::build` builds are ones `rfc/tcp` decodes to a
segment carrying the planned position, RCV.NXT when ACK is set, and the
send buffer's text from that position, of one of the plan's kinds
(`PlanOk`): text from the point the row sends from within the send window,
cwnd and Eff.snd.MSS or the persist probe, an ACK alone at SND.NXT, a fast
retransmit from SND.UNA, or a keep-alive. The text is
copied and summed in one pass by `Internet::copy` (`CodecMeaning.copy_spec`),
and the header is the proved `segment::begin` and `seal` (`begin_seal_rfc`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok min64_val usize_lt cast_usize_u64
  cast_u64_usize)

section plan
variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- RFC 9293 section 3.8.6.2.1, RFC 5681 section 3.1: what `fits` allows
lies in the send window and cwnd from SND.UNA and within one segment. -/
theorem fits_val (c : conn.Conn B) (u v : U64) (h : output.Conn.fits iR iM c u = ok v) :
    c.send.next.val + v.val ≤ c.send.una.val + min c.send.window.val c.congestion.cwnd.val ∨
      v.val = 0 := by
  unfold output.Conn.fits at h
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  have hwv := min64_val _ _ _ hw
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := add_ok _ _ _ hi
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨room', hroom', hroomv⟩ := ok_of_spec (sub0_spec i c.send.next)
  rw [hroom] at hroom'
  have e := ok_inj hroom'
  subst e
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := min64_val _ _ _ hi1
  have hv := min64_val _ _ _ h
  by_cases h0 : v.val = 0
  · exact Or.inr h0
  · left; omega

theorem fits_mss (c : conn.Conn B) (u v : U64) (h : output.Conn.fits iR iM c u = ok v) :
    v.val ≤ c.agreed.send_mss.val := by
  unfold output.Conn.fits at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  have hv := min64_val _ _ _ h
  omega

/-- The text `sendable` allows: none, or what `fits` allows. -/
theorem sendable_val (c : conn.Conn B) (v : U64) (h : output.Conn.sendable iR iM c = ok v) :
    v.val = 0 ∨ (c.send.next.val + v.val ≤ c.send.una.val + min c.send.window.val c.congestion.cwnd.val ∧
      v.val ≤ c.agreed.send_mss.val) := by
  unfold output.Conn.sendable at h
  iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rcases fits_val iR iM _ _ _ h with h1 | h0
    · exact Or.inr ⟨h1, fits_mss iR iM _ _ _ h⟩
    · exact Or.inl h0
  · left; rw [← ok_inj h]; rfl

/-- What a planned segment carries, by kind:

* at SND.NXT as the row resends from (`send.next`: new text, the SYN or
  SYN,ACK, the FIN, a retransmission after a timeout), no text, or text the
  send window, cwnd and one segment allow, or the one-octet probe of an
  expired persist timer (RFC 9293 section 3.8.6.1);
* an acknowledgment alone, with no text, at the highest position sent
  (rfc/tcp's SND.NXT, `send.max`);
* a fast retransmit (RFC 5681 section 3.2), from SND.UNA, no more than is
  outstanding and one segment;
* a keep-alive (RFC 9293 section 3.8.4), no text, at SND.NXT - 1, with
  nothing outstanding. -/
def PlanOk (c : conn.Conn B) (pl : output.Plan) : Prop :=
  (pl.seq = c.send.next ∧
    (pl.text.val = 0 ∨
      (c.send.next.val + pl.text.val ≤ c.send.una.val + min c.send.window.val c.congestion.cwnd.val ∧
        pl.text.val ≤ c.agreed.send_mss.val) ∨
      (pl.text.val = 1 ∧ seq.reached c.timers.persist c.now = ok true))) ∨
  (pl.seq = c.send.max ∧ pl.text.val = 0) ∨
  (pl.seq = c.send.una ∧ pl.text.val ≤ c.send.max.val - c.send.una.val ∧
    pl.text.val ≤ c.agreed.send_mss.val) ∨
  (pl.seq.val + 1 = c.send.next.val ∧ pl.text.val = 0 ∧ c.send.max = c.send.una)

theorem plan_ack_ok (c : conn.Conn B) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM c = ok (some pl)) : PlanOk c pl := by
  unfold output.Conn.plan_ack at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · simp at h

theorem plan_resend_ok (c : conn.Conn B) (pl : output.Plan)
    (h : output.Conn.plan_resend iR iM c = ok pl) :
    pl.seq = c.send.una ∧ pl.text.val ≤ c.send.max.val - c.send.una.val ∧
      pl.text.val ≤ c.agreed.send_mss.val := by
  unfold output.Conn.plan_resend at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i', hi', hiv⟩ := ok_of_spec (sub0_spec c.send.max c.send.una)
  rw [hi] at hi'
  obtain rfl := ok_inj hi'
  obtain ⟨i1, -, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2v := min64_val _ _ _ hi2
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
  obtain ⟨fin, -, h⟩ := bind_ok_inv h
  obtain ⟨fl, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl1, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩
  · rw [← ok_inj h]
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩

theorem plan_ok (c : conn.Conn B) (pl : output.Plan)
    (h : output.Conn.plan iR iM c = ok (.Segment pl)) : PlanOk c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have syn : ∀ f, output.Conn.plan_syn iR iM c f = ok (some pl) → PlanOk c pl := by
    intro f hs
    unfold output.Conn.plan_syn at hs
    split at hs
    · rename_i he; obtain rfl := Option.some.inj (ok_inj hs); exact Or.inl ⟨he.symm, Or.inl rfl⟩
    · exact plan_ack_ok iR iM c pl hs
  have opn : output.Conn.plan_open iR iM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    unfold output.Conn.plan_open at hs
    split at hs
    · obtain ⟨i, -, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact syn _ ho
    obtain ⟨⟨r, b⟩, hrb, hs⟩ := bind_ok_inv hs
    have hr : r = c.resend := by
      cases hc : c.resend <;> rw [hc] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
    subst hr
    simp only [uncurry_apply_pair] at hs
    split at hs
    · obtain ⟨p, hp, hs⟩ := bind_ok_inv hs
      have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
      obtain ⟨a1, a2, a3⟩ := plan_resend_ok iR iM _ _ hp
      exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3⟩))
    obtain ⟨u, -, hs⟩ := bind_ok_inv hs
    obtain ⟨t, ht, hs⟩ := bind_ok_inv hs
    have htv : t.val = 0 ∨ (c.send.next.val + t.val ≤
        c.send.una.val + min c.send.window.val c.congestion.cwnd.val ∧
        t.val ≤ c.agreed.send_mss.val) := by
      split at ht
      · exact sendable_val iR iM _ t ht
      · left; rw [← ok_inj ht]; rfl
    obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
      split at hs
      · obtain ⟨fl1, -, hs⟩ := bind_ok_inv hs
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
    · obtain ⟨b, hb, hs⟩ := bind_ok_inv hs
      split at hs
      · rename_i hc
        obtain ⟨f, hf, hs⟩ := bind_ok_inv hs
        obtain ⟨i1, -, hs⟩ := bind_ok_inv hs
        have hbt : b = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
        split at hs
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          rcases fits_val iR iM _ _ _ hf with h1 | h0
          · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h1, fits_mss iR iM _ _ _ hf⟩)⟩
          · exact Or.inl ⟨rfl, Or.inl h0⟩
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨by simp, by rw [hb, hbt]⟩)⟩
      · obtain ⟨b2, -, hs⟩ := bind_ok_inv hs
        split at hs
        · rename_i hc2
          obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
          have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
          have one : (1#u64 : U64).val = 1 := rfl
          have hmu : c.send.max = c.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; exact hc2.2
          refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu⟩))
          simp only; omega
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            exact plan_ack_ok iR iM _ _ ho
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first | exact plan_ack_ok iR iM c pl ho | exact syn _ ho)
    | (obtain ⟨i, -, h⟩ := bind_ok_inv h
       obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       exact syn _ ho)

/-! ## The text, read from the send buffer -/

theorem rem_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x % y = ok z) :
    y.val ≠ 0 ∧ z.val = x.val % y.val := by
  by_cases hy : y.val = 0
  · exfalso
    have : x % y = UScalar.rem x y := rfl
    rw [this] at h
    simp [UScalar.rem, hy] at h
  · refine ⟨hy, ?_⟩
    obtain ⟨z', hz', hv⟩ := ok_of_spec (UScalar.rem_spec x hy)
    rw [h] at hz'
    rw [ok_inj hz']; exact hv

/-- The octets `count` long from `at` in the ring storage `st`, wrapping. -/
theorem ringRead_split (st : List U8) (a count : Nat) (ha : a ≤ st.length)
    (hc : a + count ≤ 2 * st.length) :
    ((st ++ st).drop a).take count =
      if a + count ≤ st.length then (st.drop a).take count
      else st.drop a ++ st.take (a + count - st.length) := by
  rw [List.drop_append_of_le_length (by omega)]
  split
  · rw [List.take_append_of_le_length (by simp; omega)]
  · rw [List.take_append, List.take_of_length_le (by simp; omega)]
    simp only [List.length_drop]
    congr 2
    omega

theorem run_at_facts (r : ring.Ring B) (offset count : Usize) (a b : Slice U8)
    (h : ring.Ring.run_at iR iM r offset count = ok (a, b)) :
    ∃ st, iR.as_ref r.storage = ok st ∧ a.length + b.length = count.val ∧
      a.val ++ b.val = ((st.val ++ st.val).drop
        (if r.start.val + offset.val < st.length then r.start.val + offset.val
          else r.start.val + offset.val - st.length)).take count.val := by
  unfold ring.Ring.run_at at h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  refine ⟨st, hst, ?_⟩
  have hsl : st.length = st.val.length := rfl
  dsimp only at h
  split at h
  · rename_i h0
    have hc0 : count.val = 0 := by rw [h0]; rfl
    simp only [lift, bind_ok] at h
    have e := ok_inj h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp [hc0, Array.to_slice, Std.Array.empty]
  · rename_i hn0
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := add_ok _ _ _ hi
    obtain ⟨at', hat, h⟩ := bind_ok_inv h
    have hatv : at'.val = (if i.val < st.length then i.val else i.val - st.length) := by
      unfold ring.wrap at hat
      split at hat
      · rename_i hlt
        have : i.val < st.length := by simpa using hlt
        rw [← ok_inj hat]; simp only [this, ↓reduceIte]
      · rename_i hlt
        have : ¬ i.val < st.length := by simpa using hlt
        simp only [this, ↓reduceIte]; rw [(sub_ok _ _ _ hat).2]; simp
    have hc0 : count.val ≠ 0 := by
      intro e; apply hn0; apply UScalar.eq_of_val_eq; rw [e]; rfl
    obtain ⟨e, he, h⟩ := bind_ok_inv h
    have hev := add_ok _ _ _ he
    rw [← hiv, ← hatv]
    split at h
    · rename_i hle
      have hle' : e.val ≤ st.length := by simpa using hle
      have hatl : at'.val ≤ st.length := by omega
      obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
      obtain ⟨hs1l, -, -⟩ := TcpLayerArrive.index_range_len _ _ _ _ hs1
      have hs1v : s1.val = (st.val.drop at'.val).take count.val := by
        have h' := hs1
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
        split at h'
        · rw [← ok_inj h']; simp [List.slice, hev]
        · simp at h'
      simp only [lift, bind_ok] at h
      have e2 := ok_inj h
      simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      refine ⟨by simp [Array.to_slice, Std.Array.empty, Slice.length] at hs1l ⊢; omega, ?_⟩
      rw [ringRead_split _ _ _ hatl (by omega)]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      simp [Array.to_slice, Std.Array.empty, hs1v]
    · rename_i hle
      have hle' : ¬ e.val ≤ st.length := by simpa using hle
      obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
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
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨-, hi1v⟩ := sub_ok _ _ _ hi1
      simp only [Slice.len_val] at hi1v
      obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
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
        have e3 := ok_inj h
        simp only [Prod.mk.injEq] at e3
        obtain ⟨rfl, rfl⟩ := e3
        simp only at hs1v hs1l hs2v hs2l
        refine ⟨by rw [hs1l, hs2l]; omega, ?_⟩
        rw [ringRead_split _ _ _ hatl (by omega)]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hs1v, hs2v]
        simp [List.slice, hev]
        rw [hi1v, hev, hsl]
      · simp at h'

theorem setSlice_eq' (l s : List U8) (h : s.length = l.length) : l.setSlice! 0 s = s := by
  unfold List.setSlice!
  simp [h]

theorem copy_text_facts (c : conn.Conn B) (sum : fictionet_codec.checksum.Internet) (offset : Usize)
    (out : Slice U8) (sum' : fictionet_codec.checksum.Internet) (out' : Slice U8)
    (hsz : out.length + 8 ≤ Usize.max)
    (h : output.Conn.copy_text iR iM c sum offset out = ok (sum', out')) :
    ∃ st, iR.as_ref c.send.buffer.storage = ok st ∧
      out'.val = ((st.val ++ st.val).drop
        (if c.send.buffer.start.val + offset.val < st.length then c.send.buffer.start.val + offset.val
          else c.send.buffer.start.val + offset.val - st.length)).take out.length ∧
      out'.val.length = out.length ∧
      sum' = out'.val.foldl CodecMeaning.ibyte sum := by
  unfold output.Conn.copy_text at h
  obtain ⟨⟨first, second⟩, hra, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, hlen, hval⟩ := run_at_facts iR iM _ _ _ _ _ hra
  refine ⟨st, hst, ?_⟩
  simp only [Slice.len_val] at hlen hval
  have hol : out.length = out.val.length := rfl
  have hfl : first.length = first.val.length := rfl
  have hsl : second.length = second.val.length := rfl
  obtain ⟨⟨sm, back⟩, hsm, h⟩ := bind_ok_inv h
  obtain ⟨⟨sm', back'⟩, hsm', hsmv, hsml, hback⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := Slice.len first } out
      (by simp only [Slice.len_val]; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hsm'] at hsm
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsm)
  subst e1 e2
  simp only [Slice.len_val] at hsmv hsml hback
  obtain ⟨⟨n1, sum1, s1⟩, hc1, h⟩ := bind_ok_inv h
  obtain ⟨r1, hr1, -, hsum1, hs1v⟩ := ok_of_spec (CodecMeaning.copy_spec sum first sm' (by
    rw [← hfl]; exact hsml.symm) (by simp only [Slice.length] at hsz; omega))
  rw [hc1] at hr1
  have e3 := ok_inj hr1
  subst e3
  simp only at hsum1 hs1v
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have hbv : b = decide (second.length = 0) := by
    unfold core.slice.Slice.is_empty at hb; exact (ok_inj hb).symm
  have hback' : ∀ s', (back' s').val = out.val.setSlice! 0 s'.val := hback
  split at h
  · rename_i hbt
    rw [hbv] at hbt
    have h0 : second.val.length = 0 := by simpa [hsl] using hbt
    have e4 := ok_inj h
    simp only [Prod.mk.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    have hfo : first.val.length = out.val.length := by omega
    have hsec : second.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [hsec, List.append_nil] at hval
    have hv : (back' s1).val = first.val := by
      rw [hback', hs1v, setSlice_eq' _ _ (by omega)]
    refine ⟨by rw [hv, ← hval], by rw [hv, hfo], by rw [hsum1, hv]⟩
  · have hout1 : (back' s1).val = first.val ++ out.val.drop first.val.length := by
      rw [hback', hs1v]
      unfold List.setSlice!
      simp only [List.take_zero, List.nil_append, Nat.zero_add]
      rw [List.take_of_length_le (by omega), show min first.val.length (out.val.length - 0) =
        first.val.length by omega]
    obtain ⟨⟨sm2, back2⟩, hsm2, h⟩ := bind_ok_inv h
    obtain ⟨⟨sm2', back2'⟩, hsm2', hsm2v, hsm2l, hback2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := Slice.len first } (back' s1) (by simp only [Slice.len_val, Slice.length]; rw [hout1]; simp))
    rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hsm2'] at hsm2
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsm2)
    subst e1 e2
    simp only [Slice.len_val] at hsm2v hsm2l hback2
    obtain ⟨⟨n2, sum2, s3⟩, hc2, h⟩ := bind_ok_inv h
    obtain ⟨r2, hr2, -, hsum2, hs3v⟩ := ok_of_spec (CodecMeaning.copy_spec sum1 second sm2' (by
      have : sm2'.val.length = sm2'.length := rfl
      rw [← hsl, this, hsm2l]; simp only [Slice.length]; rw [hout1]; simp; omega)
      (by simp only [Slice.length] at hsz; omega))
    rw [hc2] at hr2
    have e3 := ok_inj hr2
    subst e3
    simp only at hsum2 hs3v
    have e4 := ok_inj h
    simp only [Prod.mk.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    have hback2' : ∀ s', (back2' s').val = (back' s1).val.setSlice! first.val.length s'.val := hback2
    have hv : (back2' s3).val = first.val ++ second.val := by
      rw [hback2', hs3v, hout1, CodecMeaning.setSlice_eq _ _ _ (by simp; omega),
        List.take_left' rfl, List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
    refine ⟨by rw [hv, ← hval], by rw [hv, List.length_append]; omega, ?_⟩
    rw [hsum2, hsum1, hv, List.foldl_append]

/-! ## The header -/

theorem wire_val (p : U64) (w : U32) (h : seq.wire p = ok w) : w.val = p.val % 4294967296 := by
  unfold seq.wire at h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h, UScalar.cast_val_eq, TcpLayerAcceptable.and_low]
  simp only [UScalarTy.numBits]
  omega

theorem outgoing_facts (c : conn.Conn B) (pl : output.Plan) (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM c pl = ok o) :
    o.sequence.val = pl.seq.val % 4294967296 ∧ o.flags = pl.flags ∧
      (pl.flags.val.testBit 4 = true → o.acknowledgment.val = c.recv.next.val % 4294967296) := by
  unfold output.Conn.outgoing at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
  obtain ⟨sq, hsq, h⟩ := bind_ok_inv h
  obtain ⟨w, -, h⟩ := bind_ok_inv h
  obtain ⟨op, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  refine ⟨wire_val _ _ hsq, rfl, fun hb => ?_⟩
  have hiv : i = pl.flags &&& arrive.ACK := (ok_inj hi).symm
  have hne : i ≠ 0#u8 := by
    intro e
    have := congrArg UScalar.val e
    rw [hiv, UScalar.val_and] at this
    have h16 : (arrive.ACK : U8).val = 2 ^ 4 := by simp [arrive.ACK]
    rw [h16, Nat.and_two_pow, hb] at this
    simp at this
  have hc : (i != 0#u8) = true := by simpa using hne
  rw [hc] at hack
  simp only [↓reduceIte] at hack
  obtain ⟨a1, ha1, hack⟩ := bind_ok_inv hack
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hack)
  exact wire_val _ _ ha1

theorem build_facts (c : conn.Conn B) (pl : output.Plan) (b : output.Built)
    (h : output.Conn.build iR iM c pl = ok (some b)) :
    b.plan = pl ∧ output.Conn.outgoing iR iM c pl = ok b.outgoing := by
  unfold output.Conn.build at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  obtain ⟨t, -, h⟩ := bind_ok_inv h
  obtain ⟨hl, -, h⟩ := bind_ok_inv h
  split at h
  · simp at h
  · obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨rfl, ho⟩

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

theorem hdrR_length (o : fictionet_proto_tcp.segment.Outgoing) (extra : List U8) (n : Nat)
    (h : 20 + (TcpSegmentRfc.optBytesR o.options).length + extra.length ≤ n) :
    (TcpSegmentRfc.hdrR o extra n).length = n := by
  simp [TcpSegmentRfc.hdrR]; omega

theorem seal_length (hd : Slice U8) (sum : fictionet_codec.checksum.Internet) (r : Slice U8)
    (hl : 18 ≤ hd.length) (h : fictionet_proto_tcp.segment.seal hd sum = ok r) :
    r.length = hd.length := by
  unfold fictionet_proto_tcp.segment.seal at h
  obtain ⟨v, -, h⟩ := bind_ok_inv h
  obtain ⟨r', hr', hrv⟩ := ok_of_spec (TcpSegmentRfc.put16_spec hd 16#usize v (by simp; omega))
  rw [h] at hr'
  have e := ok_inj hr'
  subst e
  show r.val.length = hd.val.length
  rw [hrv, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes]; simp [Slice.length] at hl; omega)]

/-- What `write` writes: `rfc/tcp`'s encoding of the segment of the built
header and the text from its place in the send buffer. -/
theorem write_facts (c : conn.Conn B) (b : output.Built) (out out' : Slice U8)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (h : output.Conn.write iR iM c b out = ok (true, out')) :
    ∃ (st : Slice U8) (s : TcpProtoSpec.Segment),
      iR.as_ref c.send.buffer.storage = ok st ∧
      ⟪out'.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ s ∧
      TcpProtoSpec.Encodes net⟦c.ends.network⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s)
        ⟪out'.val⟫ ∧
      s.header.seq = UInt32.ofNat b.outgoing.sequence.val ∧
      s.header.ack = UInt32.ofNat b.outgoing.acknowledgment.val ∧
      s.header.flags = TcpProtoSpec.Flags.ofNat b.outgoing.flags.val ∧
      s.data.length = b.plan.text.val % 2 ^ System.Platform.numBits ∧
      s.data = ⟪((st.val ++ st.val).drop
          (if c.send.buffer.start.val + (b.plan.seq.val - c.send.una.val) % 2 ^ System.Platform.numBits <
              st.length
            then c.send.buffer.start.val + (b.plan.seq.val - c.send.una.val) % 2 ^ System.Platform.numBits
            else c.send.buffer.start.val + (b.plan.seq.val - c.send.una.val) % 2 ^ System.Platform.numBits -
              st.length)).take
          (b.plan.text.val % 2 ^ System.Platform.numBits)⟫ := by
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
      b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  generalize ht : UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _
    rw [this, hi1v]
  obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1', back'⟩, hs1', hs1v, hs1l, hback⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
      (by show b.header.val ≤ out.length; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
  subst e1 e2
  obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · simp at h
  rename_i sum
  -- The header `begin` wrote.
  have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
  obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network b.outgoing
    (Std.Array.empty U8).to_slice s1' text)
  rw [hbeg] at hr0
  obtain rfl := ok_inj hr0
  simp only at hp0
  obtain ⟨hhl, hs2v, -⟩ := hp0
  have hs1len : s1'.length = b.header.val := hs1l
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, hemp, hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1len
  have hback' : ∀ s', (back' s').val = out.val.setSlice! 0 s'.val := hback
  have hout1 : (back' s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback']; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i2', hi2', hi2v⟩ := ok_of_spec (sub0_spec b.plan.seq c.send.una)
  rw [hi2] at hi2'
  obtain rfl := ok_inj hi2'
  obtain ⟨⟨s3, back1⟩, hs3, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3', back1'⟩, hs3', hs3v, hs3l, hback1⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
      (back' s2) (by show b.header.val ≤ (back' s2).val.length; rw [hout1]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
  obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3)
  subst e3 e4
  obtain ⟨⟨sum1, s4⟩, hct, h⟩ := bind_ok_inv h
  have hs3len0 : s3'.length = text.val := by
    have hv3 : s3'.val = (back' s2).val.drop b.header.val := hs3v
    show s3'.val.length = _
    rw [hv3, hout1, List.drop_left' hs2l, List.length_drop]; simp only [Slice.length] at hol; omega
  obtain ⟨st, hst, hs4v, hs4l, hsum1⟩ := copy_text_facts iR iM _ _ _ _ _ _
    (by rw [hs3len0, htv]; exact hsz) hct
  have hs3val : s3'.val = out.val.drop b.header.val := by
    have : s3'.val = (back' s2).val.drop b.header.val := hs3v
    rw [this, hout1, List.drop_left' hs2l]
  have hs3len : s3'.length = text.val := by
    show s3'.val.length = _
    rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
  have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
  have hback1' : ∀ s', (back1' s').val = (back' s2).val.setSlice! b.header.val s'.val := hback1
  have hout2 : (back1' s4).val = s2.val ++ s4.val := by
    rw [hback1', hout1, CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
      List.take_left' hs2l, List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
      List.append_nil]
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, hs5l, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      (back1' s4) (by show b.header.val ≤ (back1' s4).val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5)
  subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = (back1' s4).val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]
    simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨e7, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = (back1' s4).val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  -- The encoding, by the codec's theorem.
  have hlen4 : Slice.len s4 = text := UScalar.eq_of_val_eq (by simp [hs4len])
  obtain ⟨r, hr, hm⟩ := TcpSegmentRfc.begin_seal_rfc c.ends.network b.outgoing
    (Std.Array.empty U8).to_slice s1' s4 [] (by simp [hemp, TcpProtoSpec.WireRoundTrip.optionBytes])
    (by simp)
  rw [hlen4, hbeg] at hr
  obtain rfl := ok_inj hr
  simp only at hm
  obtain ⟨t, hrun, sealed, hseal, henc, hencs⟩ := hm
  obtain ⟨t', hrun', -, ht'⟩ := ok_of_spec (CodecMeaning.run_spec sum s4)
  rw [hrun] at hrun'
  obtain rfl := ok_inj hrun'
  rw [ht', ← hsum1, hs6] at hseal
  obtain rfl := ok_inj hseal
  refine ⟨st, _, hst, by rw [hout3]; exact henc, by rw [hout3]; exact hencs, rfl, rfl, rfl,
    by simp [hs4len, htv], ?_⟩
  simp only
  have hoff : (UScalar.cast UScalarTy.Usize i2).val =
      (b.plan.seq.val - c.send.una.val) % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq, hi2v]; rfl
  rw [hs4v, hs3len, htv, hoff]

end plan

/-! ## The top theorem -/

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- RFC 9293 sections 3.1, 3.4, 3.8.4 and 3.8.6.2.1, RFC 5681 sections 3.1
and 3.2: the segment a pull writes. For the segment `plan` chooses, `build`
builds and `write` writes (the steps `Tcp::choose` and `Tcp::write_chosen`
take), the octets written are ones `rfc/tcp`'s decoder
(`TcpProtoSpec.decode`) decodes to a segment whose sequence number is the
planned position's wire value, whose acknowledgment number is RCV.NXT's wire
value when the ACK bit is set, and whose text is the send buffer's octets
from that position on (the ring's storage read from `start + (position -
SND.UNA)`, less the capacity once past it, and on round its end), as long as
planned; the plan is one of `PlanOk`'s kinds: at `send.next` (the point the
row sends from) with no text, text that fits the send window and cwnd from
SND.UNA and Eff.snd.MSS, or the one-octet probe of an expired persist timer
(RFC 9293 section 3.8.6.1); an acknowledgment alone at the highest position
sent (rfc/tcp's SND.NXT); a fast retransmit from SND.UNA of no more than is
outstanding and one segment; or a keep-alive at SND.NXT - 1.

Hypotheses, each a layer invariant of every reachable row: SND.UNA ≤
`send.next` ≤ `send.max` ≤ SND.UNA + 2^30 + 2 (the layer never
has more than a window plus SYN and FIN outstanding, and a window is at
most 2^30 octets, RFC 7323 section 2.3), and the send window at most 2^30
(it is a 16-bit field shifted by at most 14). The steps are ones that
complete (`= ok`); the theorem does not prove they never panic. -/
theorem segment_out_rfc {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.send.una.val ≤ c.send.next.val) (hX : c.send.next.val ≤ c.send.max.val)
    (hN2 : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hW : c.send.window.val ≤ 1073741824)
    (hplan : output.Conn.plan iR iM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM c pl = ok (some b))
    (hw : output.Conn.write iR iM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok s ∧
      s.header.seq = UInt32.ofNat pl.seq.val ∧
      (s.header.flags.ack = true → s.header.ack = UInt32.ofNat c.recv.next.val) ∧
      (∃ st, iR.as_ref c.send.buffer.storage = ok st ∧
        s.data = ⟪((st.val ++ st.val).drop
          (if c.send.buffer.start.val + (pl.seq.val - c.send.una.val) < st.length
            then c.send.buffer.start.val + (pl.seq.val - c.send.una.val)
            else c.send.buffer.start.val + (pl.seq.val - c.send.una.val) - st.length)).take
          s.data.length⟫) ∧
      s.data.length = pl.text.val ∧
      ((pl.seq = c.send.next ∧
        (pl.text.val = 0 ∨
          (c.send.next.val + pl.text.val ≤
              c.send.una.val + min c.send.window.val c.congestion.cwnd.val ∧
            pl.text.val ≤ c.agreed.send_mss.val) ∨
          (pl.text.val = 1 ∧ seq.reached c.timers.persist c.now = ok true))) ∨
      (pl.seq = c.send.max ∧ pl.text.val = 0) ∨
      (pl.seq = c.send.una ∧ pl.text.val ≤ c.send.max.val - c.send.una.val ∧
        pl.text.val ≤ c.agreed.send_mss.val) ∨
      (pl.seq.val + 1 = c.send.next.val ∧ pl.text.val = 0 ∧ c.send.max = c.send.una)) := by
  have hpo := plan_ok iR iM c pl hplan
  obtain ⟨hbp, hout⟩ := build_facts iR iM c pl b hbuild
  obtain ⟨osq, ofl, oack⟩ := outgoing_facts iR iM c pl _ hout
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have htlt : pl.text.val ≤ 1073741826 := by
    rcases hpo with ⟨-, h0 | ⟨h1', -⟩ | ⟨h1', -⟩⟩ | ⟨-, h0⟩ | ⟨-, h1', -⟩ | ⟨-, h0, -⟩ <;> omega
  have hsq : pl.seq.val ≤ c.send.max.val := by
    rcases hpo with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -, -⟩
    · rw [e]; exact hX
    · rw [e]
    · rw [e]; omega
    · omega
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨st, s0, hst, henc, hencs, h1, h2, h3, hdl, h4⟩ := write_facts iR iM c b out out'
    (by rw [hbp, Nat.mod_eq_of_lt (by omega)]; omega) hw
  rw [hbp] at h4
  rw [Nat.mod_eq_of_lt (by omega : pl.text.val < 2 ^ System.Platform.numBits),
    Nat.mod_eq_of_lt (by omega : pl.seq.val - c.send.una.val < 2 ^ System.Platform.numBits)] at h4
  rw [hbp, Nat.mod_eq_of_lt (by omega : pl.text.val < 2 ^ System.Platform.numBits)] at hdl
  refine ⟨TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s0, hencs.1, ?_, ?_, ?_, ?_, hpo⟩
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    rw [h1, TcpLayerArrive.ofNat32_eq, osq]
    simp
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    intro ha
    rw [h3, ofl, ← hbp] at ha
    rw [h2, TcpLayerArrive.ofNat32_eq, oack (by rw [← hbp]; exact ha)]
    simp
  · refine ⟨st, hst, ?_⟩
    simp only [TcpProtoSpec.WireRoundTrip.sent]
    rw [hdl, h4]
  · simp only [TcpProtoSpec.WireRoundTrip.sent]
    exact hdl

end TcpLayerSegmentOut

#print axioms TcpLayerSegmentOut.segment_out_rfc
